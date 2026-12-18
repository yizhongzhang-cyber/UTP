/// SMT backend: encodes UTP predicates as SMT-LIB2 scripts and
/// discharges them through a standalone z3 executable.

pub mod machine;
pub mod concurrent;
pub mod proof;

use anyhow::{anyhow, Result};
use std::collections::BTreeSet;
use std::io::Write;
use std::process::{Command, Stdio};

use crate::ir::{CmpOp, Design, EnumDef, Expr, Pred, Protocol, StructDef, Ty};

const POST: &str = "_post";

pub struct SmtChecker {
    pub z3: String,
}

impl SmtChecker {
    /// Locates the z3 executable: UTP_Z3 env var wins, else bare "z3".
    pub fn new() -> Self {
        let z3 = std::env::var("UTP_Z3").unwrap_or_else(|_| "z3".to_string());
        SmtChecker { z3 }
    }

    /// Check a design: assert pre and post (the relation the implementation
    /// guarantees), then look for a state where an invariant breaks.
    /// Unsat means every execution permitted by the precondition satisfies
    /// the invariants. If no invariants exist, check pre/post consistency.
    ///
    /// Also performs:
    ///   C5 — Vacuity check: if pre is unsatisfiable, returns CheckResult::VacuousPre.
    ///   A5 — Frame conditions: when d.frame is non-empty, synthesises equality
    ///        invariants for every primed param/return not in the frame list.
    pub fn check_design(&self, d: &Design) -> Result<CheckResult> {
        // ------------------------------------------------------------------ C5
        // Vacuity check: run a separate Z3 query asserting only declarations +
        // pre.  If UNSAT, no input can ever satisfy the precondition — the spec
        // is vacuously true and reports a failure.
        {
            let vars = design_closure_vars(d);
            let mut vac = String::new();
            vac.push_str(&enum_decls(&d.enums));
            declare_typed(&mut vac, &vars, &d.structs);
            vac.push_str(&format!("(assert {})\n(check-sat)\n", enc_pred(&d.pre)?));
            let vac_out = self.run(&vac)?;
            if first_status(&vac_out) == Some("unsat") {
                return Ok(CheckResult::VacuousPre);
            }
        }

        // ------------------------------------------------------------------ A5
        // Frame conditions: for every PrimedVar name that appears in post AND
        // names a declared param or return NOT listed in d.frame, synthesise an
        // equality invariant "primed == unprimed".  These are merged with the
        // design's own invariants before the main check; an empty frame list
        // leaves behaviour identical to the previous version.
        let frame_invs = build_frame_invariants(d);
        let all_invariants: Vec<Pred> =
            d.invariants.iter().cloned().chain(frame_invs).collect();

        // ------------------------------------------------------------------ main
        let vars = design_closure_vars(d);
        let names: Vec<String> = vars.iter().map(|(n, _)| n.clone()).collect();
        let mut script = String::new();
        script.push_str(&enum_decls(&d.enums));
        declare_typed(&mut script, &vars, &d.structs);
        script.push_str(&format!("(assert {})\n", enc_pred(&d.pre)?));
        script.push_str(&format!("(assert {})\n", enc_pred(&d.post)?));
        if all_invariants.is_empty() {
            // Consistency: pre ∧ post must be satisfiable, otherwise the
            // design is vacuous (unimplementable spec).
            script.push_str("(check-sat)\n");
            let out = self.run(&script)?;
            return match first_status(&out) {
                Some("sat") => Ok(CheckResult::Valid),
                Some("unsat") => Ok(CheckResult::Counterexample(vec![
                    "specification is infeasible: pre and post contradict each other".into(),
                ])),
                _ => Ok(CheckResult::Unknown("z3 returned unknown".into())),
            };
        }
        let viol: Result<Vec<String>> = all_invariants.iter()
            .map(|inv| Ok(format!("(not {})", enc_pred(inv)?)))
            .collect();
        let viol = viol?;
        script.push_str(&format!("(assert (or {}))\n", viol.join(" ")));
        script.push_str("(check-sat)\n");
        let out = self.run(&script)?;
        match first_status(&out) {
            Some("sat") => {
                let mut model_script = script.clone();
                model_script.push_str("(get-model)\n");
                let model_out = self.run(&model_script)?;
                parse_result(&model_out, &names)
            }
            _ => parse_result(&out, &names),
        }
    }

    /// Refinement check: imp refines spec iff
    ///   spec.pre => imp.pre   and   imp.post => spec.post
    /// Refinement check: imp refines spec iff
    ///   spec.pre => imp.pre   and   spec.pre ∧ imp.post => spec.post
    pub fn check_refinement(&self, spec: &Design, imp: &Design) -> Result<RefinementResult> {
        // Positional return renaming: the impl's post-state return variables
        // (e.g. new_from') denote the same values as the spec's post-state
        // returns (from_balance'). Rewrite impl.post so both sides share
        // post-state symbols, otherwise the obligation is unprovable by
        // construction (independent SMT constants).
        if spec.returns.len() != imp.returns.len() {
            return Err(anyhow!(
                "spec has {} return(s) but impl has {} — cannot align post-state variables",
                spec.returns.len(), imp.returns.len()
            ));
        }
        let mut ret_map: std::collections::HashMap<String, String> = std::collections::HashMap::new();
        for (s, i) in spec.returns.iter().zip(imp.returns.iter()) {
            if s.name != i.name {
                ret_map.insert(i.name.clone(), s.name.clone());
            }
        }
        let imp_post = subst_primed(&imp.post, &ret_map);

        // Merge typed + free vars from both designs
        let mut seeds: Vec<(String, Ty)> = design_closure_vars(spec);
        for (n, ty) in design_closure_vars(imp) {
            if !seeds.iter().any(|(k, _)| k == &n) { seeds.push((n, ty)); }
        }
        let typed_vars = closure_with(
            &[&spec.pre, &spec.post, &imp.pre, &imp_post],
            seeds,
        );

        // Merge enum and struct definitions from both designs.
        let mut all_enums: Vec<EnumDef> = spec.enums.clone();
        for e in &imp.enums {
            if !all_enums.iter().any(|d| d.name == e.name) {
                all_enums.push(e.clone());
            }
        }
        let mut all_structs: Vec<StructDef> = spec.structs.clone();
        for s in &imp.structs {
            if !all_structs.iter().any(|d| d.name == s.name) {
                all_structs.push(s.clone());
            }
        }

        let pre_holds = self.check_impl_typed(&spec.pre, &imp.pre, &typed_vars, &all_enums, &all_structs)?;
        let framed_post = Pred::And(vec![spec.pre.clone(), imp_post.clone()]);
        let post_holds  = self.check_impl_typed(&framed_post, &spec.post, &typed_vars, &all_enums, &all_structs)?;
        let own_framed = Pred::And(vec![imp.pre.clone(), imp_post.clone()]);
        let safety_holds = self.check_impl_typed(&own_framed, &spec.post, &typed_vars, &all_enums, &all_structs)?;
        // Invariant obligation: within the impl's own domain (imp.pre ∧
        // renamed imp.post), every spec data invariant must hold. This is
        // what catches a missing guard: an impl with pre = true must keep
        // the spec's invariants for ALL inputs it accepts.
        let inv_conj = Pred::And(spec.invariants.clone());
        let inv_frame = if spec.invariants.is_empty() {
            Pred::True
        } else {
            Pred::And(vec![imp.pre.clone(), imp_post.clone()])
        };
        let invariants_hold = spec.invariants.is_empty()
            || self.check_impl_typed(&inv_frame, &inv_conj, &typed_vars, &all_enums, &all_structs)?;
        Ok(RefinementResult {
            impl_name: imp.name.clone(),
            spec_name:  spec.name.clone(),
            pre_holds,
            post_holds,
            safety_holds,
            invariants_hold,
        })
    }

    /// Protocol compatibility: producer's outputs must satisfy consumer's
    /// preconditions on the shared interface variables — UTP sequential
    /// composition feasibility (P ; Q is feasible iff P's after-state
    /// satisfies Q's before-state).
    /// Encoded as unsat(producer.pre ∧ producer.post ∧ connections ∧ ¬consumer.pre).
    pub fn check_protocol(&self, proto: &Protocol) -> Result<ProtocolResult> {
        let producer = &proto.producer;
        let consumer = &proto.consumer;

        // Validate interface vars exist on both sides
        for iv in &proto.interface_vars {
            if !producer.returns.iter().any(|v| &v.name == iv) {
                return Err(anyhow!(
                    "interface var '{}' is not a return of producer '{}'",
                    iv, producer.name
                ));
            }
            if !consumer.params.iter().any(|v| &v.name == iv) {
                return Err(anyhow!(
                    "interface var '{}' is not a param of consumer '{}'",
                    iv, consumer.name
                ));
            }
        }

        // Namespaced symbol universe: P_in_x / P_out_x / C_in_x / C_out_x.
        // Declare typed symbols for declared params/returns, plus Int symbols
        // for every free variable the predicates mention (closure), so
        // LLM-synthesised specs never fail on undeclared constants.
        let mut producer_free: BTreeSet<String> = BTreeSet::new();
        scan_pred(&producer.pre,  &mut producer_free);
        scan_pred(&producer.post, &mut producer_free);
        let mut consumer_free: BTreeSet<String> = BTreeSet::new();
        scan_pred(&consumer.pre,  &mut consumer_free);
        scan_pred(&consumer.post, &mut consumer_free);

        let sort_of = |design: &Design, name: &str| -> String {
            let ty = design.params.iter().chain(design.returns.iter())
                .find(|v| v.name == name)
                .map(|v| v.ty.clone())
                .unwrap_or(Ty::Int);
            smt_sort(&ty)
        };

        let mut decl = String::new();
        let mut symbols: Vec<(String, String)> = vec![]; // (smt symbol, display)
        let mut declared: BTreeSet<String> = BTreeSet::new();
        let mut push_sym = |decl: &mut String, declared: &mut BTreeSet<String>,
                             symbols: &mut Vec<(String, String)>,
                             sym: String, display: String, sort: String| {
            if declared.insert(sym.clone()) {
                decl.push_str(&format!("(declare-fun {sym} () {sort})\n"));
                symbols.push((sym, display));
            }
        };
        for v in &producer.params {
            let sort = sort_of(producer, &v.name);
            push_sym(&mut decl, &mut declared, &mut symbols,
                format!("P_in_{}", v.name), format!("{}.{}", producer.name, v.name), sort.clone());
            push_sym(&mut decl, &mut declared, &mut symbols,
                format!("P_out_{}", v.name), format!("{}.'{}", producer.name, v.name), sort);
        }
        for v in &producer.returns {
            let sort = sort_of(producer, &v.name);
            push_sym(&mut decl, &mut declared, &mut symbols,
                format!("P_in_{}", v.name), format!("{}.{}", producer.name, v.name), sort.clone());
            push_sym(&mut decl, &mut declared, &mut symbols,
                format!("P_out_{}", v.name), format!("{}.'{}", producer.name, v.name), sort);
        }
        for name in &producer_free {
            let sort = sort_of(producer, name);
            push_sym(&mut decl, &mut declared, &mut symbols,
                format!("P_in_{name}"), format!("{}.{name}", producer.name), sort.clone());
            push_sym(&mut decl, &mut declared, &mut symbols,
                format!("P_out_{name}"), format!("{}.'{name}", producer.name), sort);
        }
        for v in &consumer.params {
            let sort = sort_of(consumer, &v.name);
            push_sym(&mut decl, &mut declared, &mut symbols,
                format!("C_in_{}", v.name), format!("{}.{}", consumer.name, v.name), sort.clone());
            push_sym(&mut decl, &mut declared, &mut symbols,
                format!("C_out_{}", v.name), format!("{}.'{}", consumer.name, v.name), sort);
        }
        for name in &consumer_free {
            let sort = sort_of(consumer, name);
            push_sym(&mut decl, &mut declared, &mut symbols,
                format!("C_in_{name}"), format!("{}.{name}", consumer.name), sort.clone());
            push_sym(&mut decl, &mut declared, &mut symbols,
                format!("C_out_{name}"), format!("{}.'{name}", consumer.name), sort);
        }

        let mut script = decl;
        script.push_str(&format!("(assert {})\n", enc_pred_pfx(&producer.pre, "P")?));
        script.push_str(&format!("(assert {})\n", enc_pred_pfx(&producer.post, "P")?));
        for iv in &proto.interface_vars {
            script.push_str(&format!(
                "(assert (= P_out_{iv} C_in_{iv}))\n"
            ));
        }
        script.push_str(&format!("(assert (not {}))\n", enc_pred_pfx(&consumer.pre, "C")?));
        script.push_str("(check-sat)\n");

        let out = self.run(&script)?;
        match first_status(&out) {
            Some("unsat") => Ok(ProtocolResult {
                name: proto.name.clone(),
                producer: producer.name.clone(),
                consumer: consumer.name.clone(),
                passed: true,
                counterexample: vec![],
            }),
            Some("sat") => {
                let mut model_script = script.clone();
                model_script.push_str("(get-model)\n");
                let model_out = self.run(&model_script)?;
                let witness = parse_symbols(&model_out, &symbols);
                Ok(ProtocolResult {
                    name: proto.name.clone(),
                    producer: producer.name.clone(),
                    consumer: consumer.name.clone(),
                    passed: false,
                    counterexample: witness,
                })
            }
            _ => Ok(ProtocolResult {
                name: proto.name.clone(),
                producer: producer.name.clone(),
                consumer: consumer.name.clone(),
                passed: false,
                counterexample: vec!["z3 returned unknown".into()],
            }),
        }
    }

    /// Validity of p => q, encoded as unsat(p ∧ ¬q). Uses typed declaration.
    fn check_impl_typed(
        &self,
        p: &Pred,
        q: &Pred,
        vars: &[(String, Ty)],
        enums: &[EnumDef],
        structs: &[StructDef],
    ) -> Result<bool> {
        let mut s = String::new();
        s.push_str(&enum_decls(enums));
        declare_typed(&mut s, vars, structs);
        s.push_str(&format!(
            "(assert (and {} (not {})))\n(check-sat)\n",
            enc_pred(p)?,
            enc_pred(q)?
        ));
        let out = self.run(&s)?;
        Ok(first_status(&out).map(|st| st == "unsat").unwrap_or(false))
    }

    /// Validity of p => q, encoded as unsat(p ∧ ¬q). Legacy Int-only.
    fn check_impl(&self, p: &Pred, q: &Pred, names: &[String]) -> Result<bool> {
        let mut s = String::new();
        declare(&mut s, names);
        s.push_str(&format!(
            "(assert (and {} (not {})))\n(check-sat)\n",
            enc_pred(p)?,
            enc_pred(q)?
        ));
        let out = self.run(&s)?;
        Ok(first_status(&out).map(|st| st == "unsat").unwrap_or(false))
    }

    pub fn run(&self, script: &str) -> Result<String> {
        let mut child = Command::new(&self.z3)
            .arg("-smt2")
            .arg("-in")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(|e| anyhow!("failed to launch z3 at `{}`: {}", self.z3, e))?;
        if let Some(mut stdin) = child.stdin.take() {
            stdin.write_all(script.as_bytes())?;
        }
        let out = child.wait_with_output()?;
        if !out.status.success() {
            let stderr = String::from_utf8_lossy(&out.stderr);
            let stdout = String::from_utf8_lossy(&out.stdout);
            return Err(anyhow!("z3 exited with status {}: {} {}",
                out.status,
                stderr.trim(),
                stdout.lines().find(|l| l.starts_with("(error")).unwrap_or("").trim()
            ));
        }
        Ok(String::from_utf8_lossy(&out.stdout).into_owned())
    }
}

// ---------------------------------------------------------------------------
// Type-aware variable declaration
// ---------------------------------------------------------------------------

/// Returns (smt_name, Ty) pairs for all pre- and post-state vars of a Design.
pub fn design_typed_vars(d: &Design) -> Vec<(String, Ty)> {
    let mut out: std::collections::BTreeMap<String, Ty> = std::collections::BTreeMap::new();
    for v in &d.params {
        out.insert(v.name.clone(), v.ty.clone());
    }
    for v in &d.returns {
        out.insert(format!("{}{}", v.name, POST), v.ty.clone());
    }
    out.into_iter().collect()
}

/// SMT sort string for a type.
fn smt_sort(ty: &Ty) -> String {
    match ty {
        Ty::Int => "Int".into(),
        Ty::Bool => "Bool".into(),
        Ty::Float => "Real".into(),
        Ty::Str => "String".into(),
        Ty::List(inner) => format!("(Seq {})", smt_sort(inner)),
        Ty::Option(_) => "Int".into(), // encoded as Int; -1 = None
        // Fixed-width integers stay Int-sorted; range assertions pin them
        // to their two's-complement interval (see declare_typed).
        Ty::WInt { .. } => "Int".into(),
        // Tuple and ResultT are flattened; smt_sort is never used for them directly.
        Ty::Tuple { .. } | Ty::ResultT { .. } => "Int".into(),
        // Map and Set use Z3 Array sorts.
        Ty::MapT { key, val } => format!("(Array {} {})", smt_sort(key), smt_sort(val)),
        Ty::SetT { elem } => format!("(Array {} Bool)", smt_sort(elem)),
        // Enum is encoded as Int; StructT is always flattened (placeholder).
        Ty::EnumT { .. } => "Int".into(),
        Ty::StructT { .. } => "Int".into(),
    }
}

/// Return the SMT-LIB2 sort string for a type.
/// Used for Map/Set array sort declarations.
/// Errors for Tuple and ResultT (which are flattened and cannot appear as
/// Array key/value sorts directly).
pub(crate) fn z3_sort(ty: &Ty) -> Result<String> {
    match ty {
        Ty::Int   => Ok("Int".into()),
        Ty::Bool  => Ok("Bool".into()),
        Ty::Float => Ok("Real".into()),
        Ty::Str   => Ok("String".into()),
        Ty::List(t) => Ok(format!("(Seq {})", z3_sort(t)?)),
        Ty::WInt { width } => Ok(format!("(_ BitVec {})", width)),
        Ty::MapT { key, val } => Ok(format!("(Array {} {})", z3_sort(key)?, z3_sort(val)?)),
        Ty::SetT { elem } => Ok(format!("(Array {} Bool)", z3_sort(elem)?)),
        Ty::Option(t) => z3_sort(t),
        Ty::Tuple { .. } | Ty::ResultT { .. } =>
            Err(anyhow!("use flattened component names for Tuple/ResultT sorts")),
        Ty::EnumT { .. } => Ok("Int".into()),
        Ty::StructT { .. } => Err(anyhow!("use flattened component names for StructT sorts")),
    }
}

/// Recursively declare flattened SMT constants for one variable.
/// Tuple{fields:[A,B]} -> name__0 (sort A), name__1 (sort B).
/// ResultT{ok:T,..}    -> name__ok (Bool), name__val (sort T).
/// StructT{name}       -> name__field (field sort) for each field in structs.
/// All other types use their direct sort (Option gets companion bool).
fn component_declare(script: &mut String, name: &str, ty: &Ty, structs: &[StructDef]) {
    match ty {
        Ty::Tuple { fields } => {
            for (i, f) in fields.iter().enumerate() {
                component_declare(script, &format!("{name}__{i}"), f, structs);
            }
        }
        Ty::ResultT { ok, .. } => {
            script.push_str(&format!("(declare-fun {name}__ok () Bool)\n"));
            component_declare(script, &format!("{name}__val"), ok, structs);
        }
        Ty::Option(_) => {
            script.push_str(&format!(
                "(declare-fun {name} () Int)\n(declare-fun {name}__some () Bool)\n"
            ));
        }
        Ty::WInt { width } => {
            let w = if *width >= 1 && *width <= 64 { *width as u32 } else { 64 };
            let half: i128 = 1i128 << (w - 1);
            let max = half - 1;
            script.push_str(&format!("(declare-fun {name} () Int)\n"));
            script.push_str(&format!(
                "(assert (and (>= {name} -{half}) (<= {name} {max})))\n"
            ));
        }
        Ty::StructT { name: sname } => {
            if let Some(def) = structs.iter().find(|d| d.name == *sname) {
                for f in &def.fields {
                    component_declare(script, &format!("{name}__{}", f.name), &f.ty, structs);
                }
            } else {
                // Unknown struct definition: declare as Int placeholder.
                script.push_str(&format!("(declare-fun {name} () Int)\n"));
            }
        }
        _ => {
            script.push_str(&format!(
                "(declare-fun {name} () {})\n",
                smt_sort(ty)
            ));
        }
    }
}

/// Declare a set of typed variables (flattens Tuple, ResultT, and StructT).
pub fn declare_typed(script: &mut String, vars: &[(String, Ty)], structs: &[StructDef]) {
    for (name, ty) in vars {
        component_declare(script, name, ty, structs);
    }
}

/// Emit SMT-LIB2 constant declarations for all enum definitions.
/// Each variant becomes a declared-const Int asserted equal to its index.
pub fn enum_decls(enums: &[EnumDef]) -> String {
    let mut s = String::new();
    for e in enums {
        for (i, v) in e.variants.iter().enumerate() {
            s.push_str(&format!(
                "(declare-const {}_{} Int)\n(assert (= {}_{} {}))\n",
                e.name, v, e.name, v, i
            ));
        }
    }
    s
}

/// Legacy: declare a list of names as Int (backward compat for refinement checks).
fn declare(script: &mut String, names: &[String]) {
    for n in names {
        script.push_str(&format!("(declare-fun {} () Int)\n", n));
    }
}

/// Collect all variable names from a Design (for legacy parse_result).
fn design_names(d: &Design) -> Vec<String> {
    let mut set = BTreeSet::new();
    for v in &d.params  { set.insert(v.name.clone()); }
    for v in &d.returns { set.insert(format!("{}{}", v.name, POST)); }
    set.into_iter().collect()
}// ---------------------------------------------------------------------------
// Free-variable scan: declare every variable a predicate mentions
// ---------------------------------------------------------------------------

/// Collect every SMT symbol a predicate references (Var → x, PrimedVar → x_post).
fn scan_pred(p: &Pred, acc: &mut BTreeSet<String>) {
    match p {
        Pred::True | Pred::False => {}
        Pred::Cmp { lhs, rhs, .. } => { scan_expr(lhs, acc); scan_expr(rhs, acc); }
        Pred::And(ps) | Pred::Or(ps) => ps.iter().for_each(|q| scan_pred(q, acc)),
        Pred::Not(inner) => scan_pred(inner, acc),
        Pred::Implies(a, b) => { scan_pred(a, acc); scan_pred(b, acc); }
        Pred::StrContains { haystack, needle } => { scan_expr(haystack, acc); scan_expr(needle, acc); }
        Pred::StrPrefix { prefix, s }    => { scan_expr(prefix, acc); scan_expr(s, acc); }
        Pred::StrSuffix { suffix, s }    => { scan_expr(suffix, acc); scan_expr(s, acc); }
        Pred::SeqContains { seq, elem }  => { scan_expr(seq, acc); scan_expr(elem, acc); }
        Pred::ForAll { bound, body, .. } => { scan_expr(bound, acc); scan_pred(body, acc); }
        Pred::Exists { bound, body, .. } => { scan_expr(bound, acc); scan_pred(body, acc); }
        Pred::IsSome { opt } | Pred::IsNone { opt } => scan_expr(opt, acc),
        Pred::IsOk { res } | Pred::IsErr { res } => scan_expr(res, acc),
        Pred::MapHasKey { map, key, sentinel } => {
            scan_expr(map, acc); scan_expr(key, acc); scan_expr(sentinel, acc);
        }
        Pred::SetContains { set, elem } => { scan_expr(set, acc); scan_expr(elem, acc); }
        Pred::SetSubset { sub, sup }   => { scan_expr(sub, acc); scan_expr(sup, acc); }
    }
}

fn scan_expr(e: &Expr, acc: &mut BTreeSet<String>) {
    match e {
        Expr::Var(n)       => { acc.insert(n.clone()); }
        Expr::PrimedVar(n) => { acc.insert(format!("{}{}", n, POST)); }
        Expr::IntLit(_) | Expr::FloatLit(_) | Expr::BoolLit(_) | Expr::StrLit(_)
        | Expr::MachineRef(_) | Expr::StateRef { .. } => {}
        Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) | Expr::Div(a, b)
        | Expr::Mod(a, b) | Expr::SeqConcat(a, b) | Expr::StrConcat(a, b)
        | Expr::SeqNth(a, b) | Expr::StrIndexOf(a, b)
        | Expr::BitAnd(a, b) | Expr::BitOr(a, b) | Expr::BitXor(a, b)
        | Expr::Shl(a, b) | Expr::Shr(a, b) => { scan_expr(a, acc); scan_expr(b, acc); }
        Expr::Neg(a) | Expr::StrLen(a) | Expr::SeqLen(a) | Expr::Abs(a) | Expr::Floor(a) | Expr::Ceil(a) => scan_expr(a, acc),
        Expr::StrSubstr(a, b, c) | Expr::StrReplace(a, b, c) => {
            scan_expr(a, acc); scan_expr(b, acc); scan_expr(c, acc);
        }
        Expr::TupleGet { tup, .. } => scan_expr(tup, acc),
        Expr::TupleLit { elems } => elems.iter().for_each(|e| scan_expr(e, acc)),
        Expr::OkVal(e) | Expr::ErrVal(e) => scan_expr(e, acc),
        Expr::MapGet { map, key } => { scan_expr(map, acc); scan_expr(key, acc); }
        Expr::MapSet { map, key, val } => {
            scan_expr(map, acc); scan_expr(key, acc); scan_expr(val, acc);
        }
        Expr::SetAdd { set, elem } => { scan_expr(set, acc); scan_expr(elem, acc); }
        Expr::EnumVal { .. } => {}
        Expr::FieldGet { rec, .. } => scan_expr(rec, acc),
    }
}

/// Merge a Design's typed vars with every free variable its predicates
/// mention; unknown free vars default to Int.
fn design_closure_vars(d: &Design) -> Vec<(String, Ty)> {
    let mut map: std::collections::BTreeMap<String, Ty> = std::collections::BTreeMap::new();
    for (n, ty) in design_typed_vars(d) { map.insert(n, ty); }
    let mut acc: BTreeSet<String> = BTreeSet::new();
    scan_pred(&d.pre, &mut acc);
    scan_pred(&d.post, &mut acc);
    for inv in &d.invariants { scan_pred(inv, &mut acc); }
    for n in acc { map.entry(n).or_insert_with(|| Ty::Int); }
    map.into_iter().collect()
}

/// Closure of typed vars plus every free var of the given predicates.
fn closure_with(preds: &[&Pred], seeds: Vec<(String, Ty)>) -> Vec<(String, Ty)> {
    let mut map: std::collections::BTreeMap<String, Ty> = seeds.into_iter().collect();
    let mut acc: BTreeSet<String> = BTreeSet::new();
    for p in preds { scan_pred(p, &mut acc); }
    for n in acc { map.entry(n).or_insert_with(|| Ty::Int); }
    map.into_iter().collect()
}

// ---------------------------------------------------------------------------
// Frame conditions (A5): primed-name scan + equality-invariant synthesis
// ---------------------------------------------------------------------------

/// Collect the BASE names of every PrimedVar reference inside a predicate.
/// (Unlike scan_pred, which yields SMT symbols like "x_post", this yields "x".)
fn scan_primed_names(p: &Pred, acc: &mut BTreeSet<String>) {
    match p {
        Pred::True | Pred::False => {}
        Pred::Cmp { lhs, rhs, .. } => { scan_primed_names_expr(lhs, acc); scan_primed_names_expr(rhs, acc); }
        Pred::And(ps) | Pred::Or(ps) => ps.iter().for_each(|q| scan_primed_names(q, acc)),
        Pred::Not(inner) => scan_primed_names(inner, acc),
        Pred::Implies(a, b) => { scan_primed_names(a, acc); scan_primed_names(b, acc); }
        Pred::StrContains { haystack, needle } => { scan_primed_names_expr(haystack, acc); scan_primed_names_expr(needle, acc); }
        Pred::StrPrefix { prefix, s }    => { scan_primed_names_expr(prefix, acc); scan_primed_names_expr(s, acc); }
        Pred::StrSuffix { suffix, s }    => { scan_primed_names_expr(suffix, acc); scan_primed_names_expr(s, acc); }
        Pred::SeqContains { seq, elem }  => { scan_primed_names_expr(seq, acc); scan_primed_names_expr(elem, acc); }
        Pred::ForAll { bound, body, .. } => { scan_primed_names_expr(bound, acc); scan_primed_names(body, acc); }
        Pred::Exists { bound, body, .. } => { scan_primed_names_expr(bound, acc); scan_primed_names(body, acc); }
        Pred::IsSome { opt } | Pred::IsNone { opt } => scan_primed_names_expr(opt, acc),
        Pred::IsOk { res } | Pred::IsErr { res } => scan_primed_names_expr(res, acc),
        Pred::MapHasKey { map, key, sentinel } => {
            scan_primed_names_expr(map, acc); scan_primed_names_expr(key, acc); scan_primed_names_expr(sentinel, acc);
        }
        Pred::SetContains { set, elem } => { scan_primed_names_expr(set, acc); scan_primed_names_expr(elem, acc); }
        Pred::SetSubset { sub, sup }     => { scan_primed_names_expr(sub, acc); scan_primed_names_expr(sup, acc); }
    }
}

fn scan_primed_names_expr(e: &Expr, acc: &mut BTreeSet<String>) {
    match e {
        Expr::PrimedVar(n) => { acc.insert(n.clone()); }
        Expr::Var(_) | Expr::IntLit(_) | Expr::FloatLit(_) | Expr::BoolLit(_) | Expr::StrLit(_)
        | Expr::MachineRef(_) | Expr::StateRef { .. } | Expr::EnumVal { .. } => {}
        Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) | Expr::Div(a, b)
        | Expr::Mod(a, b) | Expr::SeqConcat(a, b) | Expr::StrConcat(a, b)
        | Expr::SeqNth(a, b) | Expr::StrIndexOf(a, b)
        | Expr::BitAnd(a, b) | Expr::BitOr(a, b) | Expr::BitXor(a, b)
        | Expr::Shl(a, b) | Expr::Shr(a, b) => { scan_primed_names_expr(a, acc); scan_primed_names_expr(b, acc); }
        Expr::Neg(a) | Expr::StrLen(a) | Expr::SeqLen(a) | Expr::Abs(a) | Expr::Floor(a) | Expr::Ceil(a) => scan_primed_names_expr(a, acc),
        Expr::StrSubstr(a, b, c) | Expr::StrReplace(a, b, c) => {
            scan_primed_names_expr(a, acc); scan_primed_names_expr(b, acc); scan_primed_names_expr(c, acc);
        }
        Expr::TupleGet { tup, .. } => scan_primed_names_expr(tup, acc),
        Expr::TupleLit { elems } => elems.iter().for_each(|e| scan_primed_names_expr(e, acc)),
        Expr::OkVal(e) | Expr::ErrVal(e) => scan_primed_names_expr(e, acc),
        Expr::MapGet { map, key } => { scan_primed_names_expr(map, acc); scan_primed_names_expr(key, acc); }
        Expr::MapSet { map, key, val } => {
            scan_primed_names_expr(map, acc); scan_primed_names_expr(key, acc); scan_primed_names_expr(val, acc);
        }
        Expr::SetAdd { set, elem } => { scan_primed_names_expr(set, acc); scan_primed_names_expr(elem, acc); }
        Expr::FieldGet { rec, .. } => scan_primed_names_expr(rec, acc),
    }
}

/// Frame-condition scope (documented precisely):
///
/// `d.frame` lists the variable names this design is PERMITTED to modify.
/// A frame constraint is generated for every name `v` such that:
///   (1) `PrimedVar(v)` occurs somewhere in `d.post`, AND
///   (2) `v` names a declared parameter or return variable of the design, AND
///   (3) `v` is NOT listed in `d.frame`.
/// The generated constraint is the equality predicate `v' == v` (SMT:
/// `v_post == v`).  These constraints are merged into the invariant set of
/// check_design, so a postcondition that changes a non-frame variable makes
/// `pre ∧ post ∧ (v' != v)` satisfiable and the check FAILS with a
/// counterexample naming the modified variable.
///
/// Params are pre-state: their primed counterparts only exist when the post
/// references them, which condition (1) enforces.  Return variables are
/// observable post-state; a return not in frame must not change relative to
/// its pre-state symbol when such a symbol exists (a return sharing a param
/// name compares against that param; a return-only name compares against the
/// free pre-state constant the closure scan declares).  An empty frame list
/// produces no constraints — fully backward compatible.
fn build_frame_invariants(d: &Design) -> Vec<Pred> {
    if d.frame.is_empty() { return vec![]; }
    let frame_set: std::collections::BTreeSet<&str> =
        d.frame.iter().map(|s| s.as_str()).collect();

    let mut primed_in_post: BTreeSet<String> = BTreeSet::new();
    scan_primed_names(&d.post, &mut primed_in_post);

    let mut invariants = vec![];
    for name in &primed_in_post {
        if frame_set.contains(name.as_str()) { continue; }
        // Only emit a frame constraint when the name is a declared param or
        // return of this design; free primed names are left to the closure
        // scan (declaring a symbol), not framed.
        let is_declared = d.params.iter().any(|v| &v.name == name)
            || d.returns.iter().any(|v| &v.name == name);
        if !is_declared { continue; }
        invariants.push(Pred::Cmp {
            lhs: Expr::PrimedVar(name.clone()),
            op: crate::ir::CmpOp::Eq,
            rhs: Expr::Var(name.clone()),
        });
    }
    invariants
}

// ---------------------------------------------------------------------------
// Post-state variable substitution (positional return renaming)
// ---------------------------------------------------------------------------

/// Rewrite every PrimedVar named `from` in a predicate to PrimedVar `to`.
/// Pre-state Var occurrences are untouched. Structural recursion over Pred.
fn subst_primed(p: &Pred, map: &std::collections::HashMap<String, String>) -> Pred {
    use std::collections::HashMap;
    if map.is_empty() { return p.clone(); }
    match p {
        Pred::True | Pred::False => p.clone(),
        Pred::Cmp { lhs, op, rhs } => Pred::Cmp {
            lhs: subst_expr_primed(lhs, map),
            op: op.clone(),
            rhs: subst_expr_primed(rhs, map),
        },
        Pred::And(ps) => Pred::And(ps.iter().map(|q| subst_primed(q, map)).collect()),
        Pred::Or(ps)  => Pred::Or(ps.iter().map(|q| subst_primed(q, map)).collect()),
        Pred::Not(inner) => Pred::Not(Box::new(subst_primed(inner, map))),
        Pred::Implies(a, b) => Pred::Implies(
            Box::new(subst_primed(a, map)),
            Box::new(subst_primed(b, map)),
        ),
        Pred::StrContains { haystack, needle } => Pred::StrContains {
            haystack: Box::new(subst_expr_primed(haystack, map)),
            needle:   Box::new(subst_expr_primed(needle, map)),
        },
        Pred::StrPrefix { prefix, s } => Pred::StrPrefix {
            prefix: Box::new(subst_expr_primed(prefix, map)),
            s:      Box::new(subst_expr_primed(s, map)),
        },
        Pred::StrSuffix { suffix, s } => Pred::StrSuffix {
            suffix: Box::new(subst_expr_primed(suffix, map)),
            s:      Box::new(subst_expr_primed(s, map)),
        },
        Pred::SeqContains { seq, elem } => Pred::SeqContains {
            seq:  Box::new(subst_expr_primed(seq, map)),
            elem: Box::new(subst_expr_primed(elem, map)),
        },
        Pred::ForAll { var, bound, body } => Pred::ForAll {
            var: var.clone(),
            bound: Box::new(subst_expr_primed(bound, map)),
            body: Box::new(subst_primed(body, map)),
        },
        Pred::Exists { var, bound, body } => Pred::Exists {
            var: var.clone(),
            bound: Box::new(subst_expr_primed(bound, map)),
            body: Box::new(subst_primed(body, map)),
        },
        Pred::IsSome { opt } => Pred::IsSome { opt: Box::new(subst_expr_primed(opt, map)) },
        Pred::IsNone { opt } => Pred::IsNone { opt: Box::new(subst_expr_primed(opt, map)) },
        Pred::IsOk { res } => Pred::IsOk { res: Box::new(subst_expr_primed(res, map)) },
        Pred::IsErr { res } => Pred::IsErr { res: Box::new(subst_expr_primed(res, map)) },
        Pred::MapHasKey { map: m, key: k, sentinel: s } => Pred::MapHasKey {
            map:      Box::new(subst_expr_primed(m, map)),
            key:      Box::new(subst_expr_primed(k, map)),
            sentinel: Box::new(subst_expr_primed(s, map)),
        },
        Pred::SetContains { set, elem } => Pred::SetContains {
            set:  Box::new(subst_expr_primed(set, map)),
            elem: Box::new(subst_expr_primed(elem, map)),
        },
        Pred::SetSubset { sub, sup } => Pred::SetSubset {
            sub: Box::new(subst_expr_primed(sub, map)),
            sup: Box::new(subst_expr_primed(sup, map)),
        },
    }
}

fn subst_expr_primed(e: &Expr, map: &std::collections::HashMap<String, String>) -> Expr {
    use std::collections::HashMap;
    match e {
        Expr::PrimedVar(n) => match map.get(n) {
            Some(to) => Expr::PrimedVar(to.clone()),
            None => e.clone(),
        },
        Expr::Add(a, b) => Expr::Add(bx(subst_expr_primed(a, map)), bx(subst_expr_primed(b, map))),
        Expr::Sub(a, b) => Expr::Sub(bx(subst_expr_primed(a, map)), bx(subst_expr_primed(b, map))),
        Expr::Mul(a, b) => Expr::Mul(bx(subst_expr_primed(a, map)), bx(subst_expr_primed(b, map))),
        Expr::Div(a, b) => Expr::Div(bx(subst_expr_primed(a, map)), bx(subst_expr_primed(b, map))),
        Expr::Mod(a, b) => Expr::Mod(bx(subst_expr_primed(a, map)), bx(subst_expr_primed(b, map))),
        Expr::Neg(a)    => Expr::Neg(bx(subst_expr_primed(a, map))),
        Expr::Abs(a)    => Expr::Abs(bx(subst_expr_primed(a, map))),
        Expr::Floor(a)  => Expr::Floor(bx(subst_expr_primed(a, map))),
        Expr::Ceil(a)   => Expr::Ceil(bx(subst_expr_primed(a, map))),
        Expr::StrLen(a) => Expr::StrLen(bx(subst_expr_primed(a, map))),
        Expr::SeqLen(a) => Expr::SeqLen(bx(subst_expr_primed(a, map))),
        Expr::SeqNth(xs, i) => Expr::SeqNth(
            bx(subst_expr_primed(xs, map)), bx(subst_expr_primed(i, map))),
        Expr::SeqConcat(a, b) => Expr::SeqConcat(
            bx(subst_expr_primed(a, map)), bx(subst_expr_primed(b, map))),
        Expr::StrConcat(a, b) => Expr::StrConcat(
            bx(subst_expr_primed(a, map)), bx(subst_expr_primed(b, map))),
        Expr::StrIndexOf(a, b) => Expr::StrIndexOf(
            bx(subst_expr_primed(a, map)), bx(subst_expr_primed(b, map))),
        Expr::StrSubstr(a, b, c) => Expr::StrSubstr(
            bx(subst_expr_primed(a, map)), bx(subst_expr_primed(b, map)), bx(subst_expr_primed(c, map))),
        Expr::StrReplace(a, b, c) => Expr::StrReplace(
            bx(subst_expr_primed(a, map)), bx(subst_expr_primed(b, map)), bx(subst_expr_primed(c, map))),
        Expr::BitAnd(a, b) => Expr::BitAnd(bx(subst_expr_primed(a, map)), bx(subst_expr_primed(b, map))),
        Expr::BitOr(a, b)  => Expr::BitOr( bx(subst_expr_primed(a, map)), bx(subst_expr_primed(b, map))),
        Expr::BitXor(a, b) => Expr::BitXor(bx(subst_expr_primed(a, map)), bx(subst_expr_primed(b, map))),
        Expr::Shl(a, b)    => Expr::Shl(   bx(subst_expr_primed(a, map)), bx(subst_expr_primed(b, map))),
        Expr::Shr(a, b)    => Expr::Shr(   bx(subst_expr_primed(a, map)), bx(subst_expr_primed(b, map))),
        Expr::MapGet { map: m, key: k } => Expr::MapGet {
            map: bx(subst_expr_primed(m, map)),
            key: bx(subst_expr_primed(k, map)),
        },
        Expr::MapSet { map: m, key: k, val: v } => Expr::MapSet {
            map: bx(subst_expr_primed(m, map)),
            key: bx(subst_expr_primed(k, map)),
            val: bx(subst_expr_primed(v, map)),
        },
        Expr::SetAdd { set: st, elem: el } => Expr::SetAdd {
            set:  bx(subst_expr_primed(st, map)),
            elem: bx(subst_expr_primed(el, map)),
        },
        Expr::EnumVal { .. } => e.clone(),
        Expr::FieldGet { rec, field } => Expr::FieldGet {
            rec: bx(subst_expr_primed(rec, map)),
            field: field.clone(),
        },
        _ => e.clone(),
    }
}

#[inline]
fn bx(e: Expr) -> Box<Expr> { Box::new(e) }

// ---------------------------------------------------------------------------
// Predicate encoder
// ---------------------------------------------------------------------------

pub fn enc_pred(p: &Pred) -> Result<String> {
    match p {
        Pred::True  => Ok("true".into()),
        Pred::False => Ok("false".into()),
        Pred::Cmp { lhs, op, rhs } => {
            let l = enc_expr(lhs)?;
            let r = enc_expr(rhs)?;
            let sym = match op {
                CmpOp::Eq => "=",
                CmpOp::Ne => "distinct",
                CmpOp::Lt => "<",
                CmpOp::Le => "<=",
                CmpOp::Gt => ">",
                CmpOp::Ge => ">=",
            };
            Ok(format!("({} {} {})", sym, l, r))
        }
        Pred::And(ps) => {
            if ps.is_empty() { return Ok("true".into()); }
            let parts: Result<Vec<String>> = ps.iter().map(enc_pred).collect();
            Ok(format!("(and {})", parts?.join(" ")))
        }
        Pred::Or(ps) => {
            if ps.is_empty() { return Ok("false".into()); }
            let parts: Result<Vec<String>> = ps.iter().map(enc_pred).collect();
            Ok(format!("(or {})", parts?.join(" ")))
        }
        Pred::Not(inner)    => Ok(format!("(not {})", enc_pred(inner)?)),
        Pred::Implies(a, b) => Ok(format!("(=> {} {})", enc_pred(a)?, enc_pred(b)?)),
        // --- String predicates ---
        Pred::StrContains { haystack, needle } =>
            Ok(format!("(str.contains {} {})", enc_expr(haystack)?, enc_expr(needle)?)),
        Pred::StrPrefix { prefix, s } =>
            Ok(format!("(str.prefixof {} {})", enc_expr(prefix)?, enc_expr(s)?)),
        Pred::StrSuffix { suffix, s } =>
            Ok(format!("(str.suffixof {} {})", enc_expr(suffix)?, enc_expr(s)?)),
        // --- Sequence predicates ---
        Pred::SeqContains { seq, elem } =>
            Ok(format!("(seq.contains {} (seq.unit {}))", enc_expr(seq)?, enc_expr(elem)?)),
        // --- Bounded quantifiers: expand into finite conjunction/disjunction ---
        Pred::ForAll { var, bound, body } => {
            let n = quant_bound(bound)?;
            expand_quant(var, *n, body, true)
        }
        Pred::Exists { var, bound, body } => {
            let n = quant_bound(bound)?;
            expand_quant(var, *n, body, false)
        }
        // --- Option presence predicates ---
        Pred::IsSome { opt } => Ok(opt_companion_sym(opt)?),
        Pred::IsNone { opt } => Ok(format!("(not {})", opt_companion_sym(opt)?)),
        // --- Result presence predicates ---
        Pred::IsOk { res } => match res.as_ref() {
            Expr::Var(n)       => Ok(format!("{n}__ok")),
            Expr::PrimedVar(n) => Ok(format!("{n}{POST}__ok")),
            _ => Err(anyhow!("IsOk only supported on Var or PrimedVar")),
        },
        Pred::IsErr { res } => match res.as_ref() {
            Expr::Var(n)       => Ok(format!("(not {n}__ok)")),
            Expr::PrimedVar(n) => Ok(format!("(not {n}{POST}__ok)")),
            _ => Err(anyhow!("IsErr only supported on Var or PrimedVar")),
        },
        // --- Map/Set predicates ---
        // Z3 arrays are total; "has key" is approximated by checking the stored
        // value at key differs from the caller-supplied sentinel.
        Pred::MapHasKey { map, key, sentinel } => Ok(format!(
            "(distinct (select {} {}) {})",
            enc_expr(map)?, enc_expr(key)?, enc_expr(sentinel)?
        )),
        // Set membership: (select set elem) == true in the (Array elem Bool) encoding.
        Pred::SetContains { set, elem } => Ok(format!(
            "(select {} {})", enc_expr(set)?, enc_expr(elem)?
        )),
        // SetSubset requires universal quantification and is not supported yet.
        Pred::SetSubset { .. } => Err(anyhow!("SetSubset not yet supported")),
    }
}

/// Return the SMT boolean companion symbol for an Option-typed expression.
/// Convention: Var(x) → "x__some", PrimedVar(x) → "x_post__some".
fn opt_companion_sym(opt: &Expr) -> Result<String> {
    match opt {
        Expr::Var(n)       => Ok(format!("{n}__some")),
        Expr::PrimedVar(n) => Ok(format!("{n}{}__some", POST)),
        _ => Err(anyhow!("IsSome/IsNone only supported on Var or PrimedVar")),
    }
}

/// Bare variable name inside an Option expression (protocol encoding).
fn opt_var_name(opt: &Expr) -> Result<String> {
    match opt {
        Expr::Var(n) | Expr::PrimedVar(n) => Ok(n.clone()),
        _ => Err(anyhow!("IsSome/IsNone only supported on Var or PrimedVar")),
    }
}

fn quant_bound(bound: &Expr) -> Result<&i64> {
    match bound {
        Expr::IntLit(n) => Ok(n),
        _ => Err(anyhow!("quantifier bound must be an integer literal (bounded quantification only)")),
    }
}

/// Expand a bounded quantifier over var ∈ [0..n) into And (universal) or Or (existential).
fn expand_quant(var: &str, n: i64, body: &Pred, universal: bool) -> Result<String> {
    if n <= 0 {
        return Ok(if universal { "true".into() } else { "false".into() });
    }
    let mut parts = Vec::with_capacity(n as usize);
    for i in 0..n {
        parts.push(enc_pred(&subst_pred_var(body, var, i))?);
    }
    if parts.len() == 1 {
        return Ok(parts.pop().unwrap());
    }
    Ok(if universal {
        format!("(and {})", parts.join(" "))
    } else {
        format!("(or {})", parts.join(" "))
    })
}

/// Substitute every Expr::Var(v) where v == var with IntLit(val), recursively.
fn subst_pred_var(p: &Pred, var: &str, val: i64) -> Pred {
    match p {
        Pred::True | Pred::False => p.clone(),
        Pred::Cmp { lhs, op, rhs } => Pred::Cmp {
            lhs: subst_expr_var(lhs, var, val),
            op: op.clone(),
            rhs: subst_expr_var(rhs, var, val),
        },
        Pred::And(ps) => Pred::And(ps.iter().map(|q| subst_pred_var(q, var, val)).collect()),
        Pred::Or(ps)  => Pred::Or(ps.iter().map(|q| subst_pred_var(q, var, val)).collect()),
        Pred::Not(inner) => Pred::Not(Box::new(subst_pred_var(inner, var, val))),
        Pred::Implies(a, b) => Pred::Implies(
            Box::new(subst_pred_var(a, var, val)),
            Box::new(subst_pred_var(b, var, val)),
        ),
        Pred::StrContains { haystack, needle } => Pred::StrContains {
            haystack: Box::new(subst_expr_var(haystack, var, val)),
            needle:   Box::new(subst_expr_var(needle, var, val)),
        },
        Pred::StrPrefix { prefix, s } => Pred::StrPrefix {
            prefix: Box::new(subst_expr_var(prefix, var, val)),
            s:      Box::new(subst_expr_var(s, var, val)),
        },
        Pred::StrSuffix { suffix, s } => Pred::StrSuffix {
            suffix: Box::new(subst_expr_var(suffix, var, val)),
            s:      Box::new(subst_expr_var(s, var, val)),
        },
        Pred::SeqContains { seq, elem } => Pred::SeqContains {
            seq:  Box::new(subst_expr_var(seq, var, val)),
            elem: Box::new(subst_expr_var(elem, var, val)),
        },
        Pred::ForAll { var: v, bound, body } => Pred::ForAll {
            var: v.clone(),
            bound: Box::new(subst_expr_var(bound, var, val)),
            body: Box::new(subst_pred_var(body, var, val)),
        },
        Pred::Exists { var: v, bound, body } => Pred::Exists {
            var: v.clone(),
            bound: Box::new(subst_expr_var(bound, var, val)),
            body: Box::new(subst_pred_var(body, var, val)),
        },
        Pred::IsSome { opt } => Pred::IsSome {
            opt: Box::new(subst_expr_var(opt, var, val)),
        },
        Pred::IsNone { opt } => Pred::IsNone {
            opt: Box::new(subst_expr_var(opt, var, val)),
        },
        Pred::IsOk { res } => Pred::IsOk {
            res: Box::new(subst_expr_var(res, var, val)),
        },
        Pred::IsErr { res } => Pred::IsErr {
            res: Box::new(subst_expr_var(res, var, val)),
        },
        Pred::MapHasKey { map, key, sentinel } => Pred::MapHasKey {
            map:      Box::new(subst_expr_var(map, var, val)),
            key:      Box::new(subst_expr_var(key, var, val)),
            sentinel: Box::new(subst_expr_var(sentinel, var, val)),
        },
        Pred::SetContains { set, elem } => Pred::SetContains {
            set:  Box::new(subst_expr_var(set, var, val)),
            elem: Box::new(subst_expr_var(elem, var, val)),
        },
        Pred::SetSubset { sub, sup } => Pred::SetSubset {
            sub: Box::new(subst_expr_var(sub, var, val)),
            sup: Box::new(subst_expr_var(sup, var, val)),
        },
    }
}

fn subst_expr_var(e: &Expr, var: &str, val: i64) -> Expr {
    match e {
        Expr::Var(n) if n == var => Expr::IntLit(val),
        Expr::Var(n) if n == &format!("{}{}", var, POST) => Expr::IntLit(val),
        Expr::PrimedVar(n) => Expr::PrimedVar(n.clone()),
        Expr::Add(a, b) => Expr::Add(
            Box::new(subst_expr_var(a, var, val)),
            Box::new(subst_expr_var(b, var, val))),
        Expr::Sub(a, b) => Expr::Sub(
            Box::new(subst_expr_var(a, var, val)),
            Box::new(subst_expr_var(b, var, val))),
        Expr::Mul(a, b) => Expr::Mul(
            Box::new(subst_expr_var(a, var, val)),
            Box::new(subst_expr_var(b, var, val))),
        Expr::Div(a, b) => Expr::Div(
            Box::new(subst_expr_var(a, var, val)),
            Box::new(subst_expr_var(b, var, val))),
        Expr::Mod(a, b) => Expr::Mod(
            Box::new(subst_expr_var(a, var, val)),
            Box::new(subst_expr_var(b, var, val))),
        Expr::Neg(a) => Expr::Neg(Box::new(subst_expr_var(a, var, val))),
        Expr::Abs(a) => Expr::Abs(Box::new(subst_expr_var(a, var, val))),
        Expr::Floor(a) => Expr::Floor(Box::new(subst_expr_var(a, var, val))),
        Expr::Ceil(a) => Expr::Ceil(Box::new(subst_expr_var(a, var, val))),
        Expr::StrLen(a) => Expr::StrLen(Box::new(subst_expr_var(a, var, val))),
        Expr::SeqLen(a) => Expr::SeqLen(Box::new(subst_expr_var(a, var, val))),
        Expr::SeqNth(xs, i) => Expr::SeqNth(
            Box::new(subst_expr_var(xs, var, val)),
            Box::new(subst_expr_var(i, var, val))),
        Expr::SeqConcat(a, b) => Expr::SeqConcat(
            Box::new(subst_expr_var(a, var, val)),
            Box::new(subst_expr_var(b, var, val))),
        Expr::StrConcat(a, b) => Expr::StrConcat(
            Box::new(subst_expr_var(a, var, val)),
            Box::new(subst_expr_var(b, var, val))),
        Expr::StrIndexOf(a, b) => Expr::StrIndexOf(
            Box::new(subst_expr_var(a, var, val)),
            Box::new(subst_expr_var(b, var, val))),
        Expr::StrSubstr(a, b, c) => Expr::StrSubstr(
            Box::new(subst_expr_var(a, var, val)),
            Box::new(subst_expr_var(b, var, val)),
            Box::new(subst_expr_var(c, var, val))),
        Expr::StrReplace(a, b, c) => Expr::StrReplace(
            Box::new(subst_expr_var(a, var, val)),
            Box::new(subst_expr_var(b, var, val)),
            Box::new(subst_expr_var(c, var, val))),
        Expr::BitAnd(a, b) => Expr::BitAnd(
            Box::new(subst_expr_var(a, var, val)),
            Box::new(subst_expr_var(b, var, val))),
        Expr::BitOr(a, b) => Expr::BitOr(
            Box::new(subst_expr_var(a, var, val)),
            Box::new(subst_expr_var(b, var, val))),
        Expr::BitXor(a, b) => Expr::BitXor(
            Box::new(subst_expr_var(a, var, val)),
            Box::new(subst_expr_var(b, var, val))),
        Expr::Shl(a, b) => Expr::Shl(
            Box::new(subst_expr_var(a, var, val)),
            Box::new(subst_expr_var(b, var, val))),
        Expr::Shr(a, b) => Expr::Shr(
            Box::new(subst_expr_var(a, var, val)),
            Box::new(subst_expr_var(b, var, val))),
        Expr::MapGet { map: m, key: k } => Expr::MapGet {
            map: Box::new(subst_expr_var(m, var, val)),
            key: Box::new(subst_expr_var(k, var, val)),
        },
        Expr::MapSet { map: m, key: k, val: vbox } => Expr::MapSet {
            map: Box::new(subst_expr_var(m, var, val)),
            key: Box::new(subst_expr_var(k, var, val)),
            val: Box::new(subst_expr_var(vbox, var, val)),
        },
        Expr::SetAdd { set: st, elem: el } => Expr::SetAdd {
            set:  Box::new(subst_expr_var(st, var, val)),
            elem: Box::new(subst_expr_var(el, var, val)),
        },
        Expr::EnumVal { .. } => e.clone(),
        Expr::FieldGet { rec, field } => Expr::FieldGet {
            rec: Box::new(subst_expr_var(rec, var, val)),
            field: field.clone(),
        },
        _ => e.clone(),
    }
}

// ---------------------------------------------------------------------------
// Expression encoder
// ---------------------------------------------------------------------------

pub fn enc_expr(e: &Expr) -> Result<String> {
    match e {
        Expr::Var(n)        => Ok(n.clone()),
        Expr::PrimedVar(n)  => Ok(format!("{}{}", n, POST)),
        Expr::IntLit(v)     => Ok(v.to_string()),
        Expr::FloatLit(v)   => Ok(if v.fract() == 0.0 { format!("{:.1}", v) } else { format!("{v}") }),
        Expr::BoolLit(b)    => Ok(if *b { "true".into() } else { "false".into() }),
        Expr::StrLit(s)     => Ok(format!("\"{}\"", s.replace('\\', "\\\\").replace('"', "\\\""))),
        Expr::Add(a, b)     => Ok(format!("(+ {} {})",   enc_expr(a)?, enc_expr(b)?)),
        Expr::Sub(a, b)     => Ok(format!("(- {} {})",   enc_expr(a)?, enc_expr(b)?)),
        Expr::Mul(a, b)     => Ok(format!("(* {} {})",   enc_expr(a)?, enc_expr(b)?)),
        Expr::Div(a, b)     => Ok(format!("(/ {} {})",   enc_expr(a)?, enc_expr(b)?)),
        Expr::Mod(a, b)     => Ok(format!("(mod {} {})", enc_expr(a)?, enc_expr(b)?)),
        Expr::Neg(a)        => Ok(format!("(- {})", enc_expr(a)?)),
        // --- Float/Real operations (use only on Real-sorted expressions) ---
        Expr::Abs(a) => {
            let inner = enc_expr(a)?;
            // (ite (>= e 0.0) e (- 0.0 e))
            Ok(format!("(ite (>= {inner} 0.0) {inner} (- 0.0 {inner}))"))
        }
        Expr::Floor(a) => {
            // Truncates toward zero; exact for non-negative reals
            let inner = enc_expr(a)?;
            Ok(format!("(to_real (to_int {inner}))"))
        }
        Expr::Ceil(a) => {
            let inner = enc_expr(a)?;
            Ok(format!("(- 0.0 (to_real (to_int (- 0.0 {inner}))))"))
        }
        Expr::StrLen(s)     => Ok(format!("(str.len {})", enc_expr(s)?)),
        Expr::SeqLen(s)     => Ok(format!("(seq.len {})", enc_expr(s)?)),
        Expr::SeqNth(xs, i) => Ok(format!("(seq.nth {} {})", enc_expr(xs)?, enc_expr(i)?)),
        Expr::SeqConcat(a, b) => Ok(format!("(seq.++ {} {})", enc_expr(a)?, enc_expr(b)?)),
        Expr::StrConcat(a, b) => Ok(format!("(str.++ {} {})", enc_expr(a)?, enc_expr(b)?)),
        Expr::StrIndexOf(a, b) => Ok(format!("(str.indexof {} {} 0)", enc_expr(a)?, enc_expr(b)?)),
        Expr::StrSubstr(a, b, c) => Ok(format!("(str.substr {} {} {})", enc_expr(a)?, enc_expr(b)?, enc_expr(c)?)),
        Expr::StrReplace(a, b, c) => Ok(format!("(str.replace {} {} {})", enc_expr(a)?, enc_expr(b)?, enc_expr(c)?)),
        // Bitwise ops: variables are Int-sorted, so round-trip through a
        // 64-bit bitvector via int2bv/bv2int to get two's-complement i64
        // semantics for and/or/xor/shl/shr.
        Expr::BitAnd(a, b) => int_bv2("bvand",  enc_expr(a)?, enc_expr(b)?),
        Expr::BitOr(a, b)  => int_bv2("bvor",   enc_expr(a)?, enc_expr(b)?),
        Expr::BitXor(a, b) => int_bv2("bvxor",  enc_expr(a)?, enc_expr(b)?),
        Expr::Shl(a, b)    => int_bv2("bvshl",  enc_expr(a)?, enc_expr(b)?),
        Expr::Shr(a, b)    => int_bv2("bvlshr", enc_expr(a)?, enc_expr(b)?),
        // --- Tuple / Result expressions ---
        Expr::TupleGet { tup, index } => match tup.as_ref() {
            Expr::Var(n)       => Ok(format!("{n}__{index}")),
            Expr::PrimedVar(n) => Ok(format!("{n}{POST}__{index}")),
            Expr::TupleLit { elems } => {
                if *index < elems.len() {
                    enc_expr(&elems[*index])
                } else {
                    Err(anyhow!("TupleGet index {index} out of bounds (len={})", elems.len()))
                }
            }
            _ => Err(anyhow!("TupleGet only supported on Var, PrimedVar, or TupleLit")),
        },
        Expr::TupleLit { .. } =>
            Err(anyhow!("TupleLit can only appear as the subject of TupleGet")),
        Expr::OkVal(e) => match e.as_ref() {
            Expr::Var(n)       => Ok(format!("{n}__val")),
            Expr::PrimedVar(n) => Ok(format!("{n}{POST}__val")),
            _ => Err(anyhow!("OkVal only supported on Var or PrimedVar")),
        },
        Expr::ErrVal(e) => match e.as_ref() {
            Expr::Var(n)       => Ok(format!("{n}__val")),
            Expr::PrimedVar(n) => Ok(format!("{n}{POST}__val")),
            _ => Err(anyhow!("ErrVal only supported on Var or PrimedVar")),
        },
        Expr::MachineRef(_) | Expr::StateRef { .. } =>
            Err(anyhow!("concurrent-system expressions are only valid in concurrent encoding")),
        Expr::MapGet { map: m, key: k } => Ok(format!(
            "(select {} {})", enc_expr(m)?, enc_expr(k)?
        )),
        Expr::MapSet { map: m, key: k, val: v } => Ok(format!(
            "(store {} {} {})", enc_expr(m)?, enc_expr(k)?, enc_expr(v)?
        )),
        Expr::SetAdd { set: st, elem: el } => Ok(format!(
            "(store {} {} true)", enc_expr(st)?, enc_expr(el)?
        )),
        // --- Enum and Struct expressions ---
        Expr::EnumVal { ty, variant } => Ok(format!("{ty}_{variant}")),
        Expr::FieldGet { rec, field } => match rec.as_ref() {
            Expr::Var(n)       => Ok(format!("{n}__{field}")),
            Expr::PrimedVar(n) => Ok(format!("{n}{POST}__{field}")),
            _ => Err(anyhow!("FieldGet is only supported on Var or PrimedVar")),
        },
    }
}

/// Encode a two-operand bitwise op on Int-sorted terms by converting both
/// operands to 64-bit vectors, applying the bitvector op, and converting the
/// unsigned result back to a signed i64 (subtract 2^64 when the sign bit
/// is set).
#[inline]
pub(crate) fn int_bv2(op: &str, a: String, b: String) -> Result<String> {
    let u = format!("(bv2int ({op} ((_ int2bv 64) {a}) ((_ int2bv 64) {b})))");
    Ok(format!(
        "(ite (>= {u} 9223372036854775808) (- {u} 18446744073709551616) {u})"
    ))
}

fn first_status(out: &str) -> Option<&str> {
    out.lines()
        .map(|l| l.trim())
        .find(|l| *l == "sat" || *l == "unsat" || *l == "unknown")
}

// ---------------------------------------------------------------------------
// Protocol helpers: namespaced encoders (P = producer, C = consumer)
// ---------------------------------------------------------------------------

fn enc_pred_pfx(p: &Pred, pfx: &str) -> Result<String> {
    match p {
        Pred::True  => Ok("true".into()),
        Pred::False => Ok("false".into()),
        Pred::Cmp { lhs, op, rhs } => {
            let l = enc_expr_pfx(lhs, pfx)?;
            let r = enc_expr_pfx(rhs, pfx)?;
            let sym = match op {
                CmpOp::Eq => "=", CmpOp::Ne => "distinct",
                CmpOp::Lt => "<", CmpOp::Le => "<=",
                CmpOp::Gt => ">", CmpOp::Ge => ">=",
            };
            Ok(format!("({sym} {l} {r})"))
        }
        Pred::And(ps) => {
            let parts: Result<Vec<String>> = ps.iter().map(|p| enc_pred_pfx(p, pfx)).collect();
            Ok(format!("(and {})", parts?.join(" ")))
        }
        Pred::Or(ps) => {
            let parts: Result<Vec<String>> = ps.iter().map(|p| enc_pred_pfx(p, pfx)).collect();
            Ok(format!("(or {})", parts?.join(" ")))
        }
        Pred::Not(inner)    => Ok(format!("(not {})", enc_pred_pfx(inner, pfx)?)),
        Pred::Implies(a, b) => Ok(format!("(=> {} {})", enc_pred_pfx(a, pfx)?, enc_pred_pfx(b, pfx)?)),
        Pred::StrContains { haystack, needle } =>
            Ok(format!("(str.contains {} {})", enc_expr_pfx(haystack, pfx)?, enc_expr_pfx(needle, pfx)?)),
        Pred::StrPrefix { prefix, s } =>
            Ok(format!("(str.prefixof {} {})", enc_expr_pfx(prefix, pfx)?, enc_expr_pfx(s, pfx)?)),
        Pred::StrSuffix { suffix, s } =>
            Ok(format!("(str.suffixof {} {})", enc_expr_pfx(suffix, pfx)?, enc_expr_pfx(s, pfx)?)),
        Pred::SeqContains { seq, elem } =>
            Ok(format!("(seq.contains {} (seq.unit {}))", enc_expr_pfx(seq, pfx)?, enc_expr_pfx(elem, pfx)?)),
        Pred::IsSome { opt } => Ok(format!("{}_in_{}__some", pfx, opt_var_name(opt)?)),
        Pred::IsNone { opt } => Ok(format!("(not {}_in_{}__some)", pfx, opt_var_name(opt)?)),
        Pred::IsOk { res } => match res.as_ref() {
            Expr::Var(n)       => Ok(format!("{pfx}_in_{n}__ok")),
            Expr::PrimedVar(n) => Ok(format!("{pfx}_out_{n}__ok")),
            _ => Err(anyhow!("IsOk only supported on Var or PrimedVar in protocol encoding")),
        },
        Pred::IsErr { res } => match res.as_ref() {
            Expr::Var(n)       => Ok(format!("(not {pfx}_in_{n}__ok)")),
            Expr::PrimedVar(n) => Ok(format!("(not {pfx}_out_{n}__ok)")),
            _ => Err(anyhow!("IsErr only supported on Var or PrimedVar in protocol encoding")),
        },
        Pred::ForAll { .. } | Pred::Exists { .. } =>
            Err(anyhow!("quantifiers not supported in protocol encoding")),
        Pred::MapHasKey { map, key, sentinel } => Ok(format!(
            "(distinct (select {} {}) {})",
            enc_expr_pfx(map, pfx)?, enc_expr_pfx(key, pfx)?, enc_expr_pfx(sentinel, pfx)?
        )),
        Pred::SetContains { set, elem } => Ok(format!(
            "(select {} {})", enc_expr_pfx(set, pfx)?, enc_expr_pfx(elem, pfx)?
        )),
        Pred::SetSubset { .. } => Err(anyhow!("SetSubset not yet supported")),
    }
}

fn enc_expr_pfx(e: &Expr, pfx: &str) -> Result<String> {
    match e {
        Expr::Var(n)        => Ok(format!("{pfx}_in_{n}")),
        Expr::PrimedVar(n)  => Ok(format!("{pfx}_out_{n}")),
        Expr::IntLit(v)     => Ok(v.to_string()),
        Expr::FloatLit(v)   => Ok(if v.fract() == 0.0 { format!("{:.1}", v) } else { format!("{v}") }),
        Expr::BoolLit(b)    => Ok(if *b { "true".into() } else { "false".into() }),
        Expr::StrLit(s)     => Ok(format!("\"{}\"", s.replace('\\', "\\\\").replace('"', "\\\""))),
        Expr::Add(a, b)     => Ok(format!("(+ {} {})",   enc_expr_pfx(a, pfx)?, enc_expr_pfx(b, pfx)?)),
        Expr::Sub(a, b)     => Ok(format!("(- {} {})",   enc_expr_pfx(a, pfx)?, enc_expr_pfx(b, pfx)?)),
        Expr::Mul(a, b)     => Ok(format!("(* {} {})",   enc_expr_pfx(a, pfx)?, enc_expr_pfx(b, pfx)?)),
        Expr::Div(a, b)     => Ok(format!("(/ {} {})", enc_expr_pfx(a, pfx)?, enc_expr_pfx(b, pfx)?)),
        Expr::Mod(a, b)     => Ok(format!("(mod {} {})", enc_expr_pfx(a, pfx)?, enc_expr_pfx(b, pfx)?)),
        Expr::Neg(a)        => Ok(format!("(- {})", enc_expr_pfx(a, pfx)?)),
        // --- Float/Real operations (Real-sorted expressions only) ---
        Expr::Abs(a) => {
            let inner = enc_expr_pfx(a, pfx)?;
            Ok(format!("(ite (>= {inner} 0.0) {inner} (- 0.0 {inner}))"))
        }
        Expr::Floor(a) => {
            // Truncates toward zero; exact for non-negative reals
            let inner = enc_expr_pfx(a, pfx)?;
            Ok(format!("(to_real (to_int {inner}))"))
        }
        Expr::Ceil(a) => {
            let inner = enc_expr_pfx(a, pfx)?;
            Ok(format!("(- 0.0 (to_real (to_int (- 0.0 {inner}))))"))
        }
        Expr::StrLen(s)     => Ok(format!("(str.len {})",  enc_expr_pfx(s, pfx)?)),
        Expr::SeqLen(s)     => Ok(format!("(seq.len {})",  enc_expr_pfx(s, pfx)?)),
        Expr::SeqNth(xs, i) => Ok(format!("(seq.nth {} {})", enc_expr_pfx(xs, pfx)?, enc_expr_pfx(i, pfx)?)),
        Expr::SeqConcat(a, b) => Ok(format!("(seq.++ {} {})", enc_expr_pfx(a, pfx)?, enc_expr_pfx(b, pfx)?)),
        Expr::StrConcat(a, b) => Ok(format!("(str.++ {} {})", enc_expr_pfx(a, pfx)?, enc_expr_pfx(b, pfx)?)),
        Expr::StrIndexOf(a, b) => Ok(format!("(str.indexof {} {} 0)", enc_expr_pfx(a, pfx)?, enc_expr_pfx(b, pfx)?)),
        Expr::StrSubstr(a, b, c) => Ok(format!("(str.substr {} {} {})", enc_expr_pfx(a, pfx)?, enc_expr_pfx(b, pfx)?, enc_expr_pfx(c, pfx)?)),
        Expr::StrReplace(a, b, c) => Ok(format!("(str.replace {} {} {})", enc_expr_pfx(a, pfx)?, enc_expr_pfx(b, pfx)?, enc_expr_pfx(c, pfx)?)),
        Expr::BitAnd(a, b) => int_bv2("bvand",  enc_expr_pfx(a, pfx)?, enc_expr_pfx(b, pfx)?),
        Expr::BitOr(a, b)  => int_bv2("bvor",   enc_expr_pfx(a, pfx)?, enc_expr_pfx(b, pfx)?),
        Expr::BitXor(a, b) => int_bv2("bvxor",  enc_expr_pfx(a, pfx)?, enc_expr_pfx(b, pfx)?),
        Expr::Shl(a, b)    => int_bv2("bvshl",  enc_expr_pfx(a, pfx)?, enc_expr_pfx(b, pfx)?),
        Expr::Shr(a, b)    => int_bv2("bvlshr", enc_expr_pfx(a, pfx)?, enc_expr_pfx(b, pfx)?),
        // --- Tuple / Result expressions ---
        Expr::TupleGet { tup, index } => match tup.as_ref() {
            Expr::Var(n)       => Ok(format!("{pfx}_in_{n}__{index}")),
            Expr::PrimedVar(n) => Ok(format!("{pfx}_out_{n}__{index}")),
            _ => Err(anyhow!("TupleGet only supported on Var or PrimedVar in protocol encoding")),
        },
        Expr::TupleLit { .. } =>
            Err(anyhow!("TupleLit not supported in protocol encoding")),
        Expr::OkVal(e) => match e.as_ref() {
            Expr::Var(n)       => Ok(format!("{pfx}_in_{n}__val")),
            Expr::PrimedVar(n) => Ok(format!("{pfx}_out_{n}__val")),
            _ => Err(anyhow!("OkVal only supported on Var or PrimedVar in protocol encoding")),
        },
        Expr::ErrVal(e) => match e.as_ref() {
            Expr::Var(n)       => Ok(format!("{pfx}_in_{n}__val")),
            Expr::PrimedVar(n) => Ok(format!("{pfx}_out_{n}__val")),
            _ => Err(anyhow!("ErrVal only supported on Var or PrimedVar in protocol encoding")),
        },
        Expr::MachineRef(_) | Expr::StateRef { .. } =>
            Err(anyhow!("concurrent-system expressions not valid in protocol encoding")),
        Expr::MapGet { map: m, key: k } => Ok(format!(
            "(select {} {})", enc_expr_pfx(m, pfx)?, enc_expr_pfx(k, pfx)?
        )),
        Expr::MapSet { map: m, key: k, val: v } => Ok(format!(
            "(store {} {} {})", enc_expr_pfx(m, pfx)?, enc_expr_pfx(k, pfx)?, enc_expr_pfx(v, pfx)?
        )),
        Expr::SetAdd { set: st, elem: el } => Ok(format!(
            "(store {} {} true)", enc_expr_pfx(st, pfx)?, enc_expr_pfx(el, pfx)?
        )),
        // --- Enum and Struct expressions ---
        Expr::EnumVal { ty, variant } => Ok(format!("{ty}_{variant}")),
        Expr::FieldGet { rec, field } => match rec.as_ref() {
            Expr::Var(n)       => Ok(format!("{pfx}_in_{n}__{field}")),
            Expr::PrimedVar(n) => Ok(format!("{pfx}_out_{n}__{field}")),
            _ => Err(anyhow!("FieldGet is only supported on Var or PrimedVar in protocol encoding")),
        },
    }
}

/// Extract a readable witness from a z3 model for an arbitrary symbol set.
fn parse_symbols(out: &str, symbols: &[(String, String)]) -> Vec<String> {
    let flat = out.replace('\n', " ");
    let mut witness = vec![];
    for chunk in flat.split("(define-fun").skip(1) {
        let toks: Vec<&str> = chunk.split_whitespace().collect();
        if toks.len() < 4 { continue; }
        let raw_name = toks[0];
        let Some((_, display)) = symbols.iter().find(|(s, _)| s == raw_name) else { continue };
        let Some(type_pos) = toks.iter().position(|t| {
            matches!(*t, "Int" | "Bool" | "String" | "Real")
        }) else { continue };
        let val_toks = &toks[type_pos + 1..];
        if val_toks.is_empty() { continue; }
        let raw_val = val_toks.join(" ");
        // strip trailing wrapper parens
        let mut v = raw_val.trim().to_string();
        while v.ends_with(')') {
            v.pop();
            v = v.trim_end().to_string();
        }
        let val_display = if v.starts_with("(- ") && v.ends_with(')') {
            format!("-{}", v[3..v.len() - 1].trim())
        } else {
            v.trim_matches(|c| c == '(' || c == ')').to_string()
        };
        witness.push(format!("{display} = {val_display}"));
    }
    witness
}

fn parse_result(out: &str, names: &[String]) -> Result<CheckResult> {
    match first_status(out) {
        Some("unsat") => Ok(CheckResult::Valid),
        Some("unknown") => Ok(CheckResult::Unknown("z3 returned unknown".into())),
        Some("sat") => {
            // Z3 model format (multiline):
            //   (define-fun var_name () Int
            //     value_or_(- n))
            // Collect lines into one flat string, then split on "(define-fun"
            let flat = out.replace('\n', " ");
            let mut witness = vec![];
            for chunk in flat.split("(define-fun").skip(1) {
                // chunk starts with: " var_name () Int  value )"
                let toks: Vec<&str> = chunk.split_whitespace().collect();
                if toks.len() < 4 { continue; }
                let raw_name = toks[0];
                if !names.iter().any(|n| n.as_str() == raw_name) { continue; }
                // value is everything from index 3 onward, strip outer parens
                let val_parts = &toks[3..];
                let mut val_str: String = val_parts.join(" ");
                // Drop every closing paren that belongs to the define-fun wrapper
                while val_str.trim_end().ends_with(')') {
                    let trimmed = val_str.trim_end();
                    val_str = trimmed[..trimmed.len() - 1].to_string();
                    val_str = val_str.trim_end().to_string();
                }
                let val_str = val_str.trim().to_string();
                // Render negative literals: "(- 1)" -> "-1"
                let val_display = if val_str.starts_with("(- ") && val_str.ends_with(')') {
                    format!("-{}", val_str[3..val_str.len() - 1].trim())
                } else {
                    val_str.trim_matches(|c| c == '(' || c == ')').to_string()
                };
                let display_name = raw_name.strip_suffix(POST)
                    .map(|n| format!("{}'", n))
                    .unwrap_or_else(|| raw_name.to_string());
                witness.push(format!("{} = {}", display_name, val_display));
            }
            Ok(CheckResult::Counterexample(witness))
        }
        _ => Err(anyhow!("could not parse z3 output:\n{}", out)),
    }
}

#[derive(Debug)]
pub enum CheckResult {
    Valid,
    Counterexample(Vec<String>),
    Unknown(String),
    /// Precondition is unsatisfiable: no input can trigger the spec.
    /// Returned by the C5 vacuity check inside check_design.
    VacuousPre,
}

#[derive(Debug)]
pub struct RefinementResult {
    pub impl_name: String,
    pub spec_name: String,
    pub pre_holds: bool,
    pub post_holds: bool,
    pub safety_holds: bool,
    pub invariants_hold: bool,
}

impl RefinementResult {
    pub fn is_valid(&self) -> bool {
        self.pre_holds && self.post_holds && self.safety_holds && self.invariants_hold
    }
}

#[derive(Debug)]
pub struct ProtocolResult {
    pub name: String,
    pub producer: String,
    pub consumer: String,
    pub passed: bool,
    pub counterexample: Vec<String>,
}
