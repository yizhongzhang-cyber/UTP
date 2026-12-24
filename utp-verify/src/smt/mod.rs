/// SMT backend: encodes UTP predicates as SMT-LIB2 scripts and
/// discharges them through a standalone z3 executable.

pub mod machine;
pub mod concurrent;
pub mod proof;
pub mod csp;

use anyhow::{anyhow, Result};
use std::collections::BTreeSet;
use std::io::Write;
use std::process::{Command, Stdio};

use crate::ir::{CmpOp, Design, EnumDef, Expr, Pred, Protocol, StructDef, Ty, ProbabilisticDesign};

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
        // ------------------------------------------------------------------ E4
        // Reject specs that reference undeclared variables. Must run against
        // the DECLARED-only typed vars (design_typed_vars), not the closure
        // vars that already absorb free names as Int (design_closure_vars).
        {
            let declared = design_typed_vars(d);
            check_no_undeclared(&declared, &[&d.pre, &d.post], &d.name)?;
            for inv in &d.invariants {
                check_no_undeclared(&declared, &[inv], &d.name)?;
            }
        }
        // ------------------------------------------------------------------ C5
        // Vacuity check: run a separate Z3 query asserting only declarations +
        // pre.  If UNSAT, no input can ever satisfy the precondition — the spec
        // is vacuously true and reports a failure.
        {
            let vars = design_closure_vars(d);
            let mut vac = String::new();
            vac.push_str(&enum_decls(&d.enums));
            declare_typed(&mut vac, &vars, &d.structs)?;
            vac.push_str(&format!("(assert {})\n(check-sat)\n", enc_pred(&d.pre)?));
            let vac_out = self.run(&vac)?;
            if first_status(&vac_out) == Some("unsat") {
                return Ok(CheckResult::VacuousPre);
            }
        }

        // ------------------------------------------------------------------ v0.6
        // H1/H2 healthiness: only for Designs that opted into the ok/ok'
        // observable encoding. Abort-path detection (zero divisors) runs before
        // the main query so an abort report is never masked by a Valid verdict.
        if let Some(violations) = self.check_healthiness(d)? {
            return Ok(CheckResult::HealthinessViolation(violations));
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
        declare_typed(&mut script, &vars, &d.structs)?;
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
                let raw = parse_result(&model_out, &names)?;
                // C3 — Counterexample minimisation (skip when UTP_NO_MINIMISE=1)
                if let CheckResult::Counterexample(witness) = raw {
                    if std::env::var("UTP_NO_MINIMISE").as_deref() != Ok("1") {
                        let (min_w, was_min) =
                            minimise_counterexample(&self.z3, d, &all_invariants, witness)?;
                        return Ok(if was_min {
                            CheckResult::MinimisedCounterexample(min_w)
                        } else {
                            CheckResult::Counterexample(min_w)
                        });
                    } else {
                        return Ok(CheckResult::Counterexample(witness));
                    }
                } else {
                    Ok(raw)
                }
            }
            Some("unsat") => {
                // A3 — Nondeterministic safety: when nondet vars are declared,
                // search for alternative outputs that satisfy pre ∧ post but
                // violate an invariant.  The standard query already covers the
                // deterministic case; this loop enumerates up to 3 extra witnesses
                // per nondet variable to surface demonic violations early.
                if !d.nondet.is_empty() && !all_invariants.is_empty() {
                    let violations = check_nondet_safety(
                        &self.z3, d, &all_invariants,
                    )?;
                    if !violations.is_empty() {
                        return Ok(CheckResult::Counterexample(violations));
                    }
                }
                Ok(CheckResult::Valid)
            }
            _ => parse_result(&out, &names),
        }
    }

    /// v0.6.0 — H1/H2 healthiness check for Designs with ok_observable=true.
    ///
    /// UTP Designs are predicates over an observation space that includes the
    /// healthiness observables ok (started) and ok' (terminated normally):
    ///   H1 — ¬ok ⊢ ¬ok'
    ///   H2 — ok ∧ pre ⊢ ok'        (Total termination claim)
    ///
    /// A pre/post pair written without ok/ok' is H1-healthy by construction,
    /// and H2-Total reduces to feasibility (pre ∧ post satisfiable — already
    /// enforced by the main check) PLUS the absence of abort paths under the
    /// stated precondition. The abort paths detectable at the predicate level
    /// are division/modulo with a divisor that can be zero: Z3's `div`/`mod`
    /// are underspecified total functions, so a spec whose precondition
    /// permits a zero divisor verifies "cleanly" while the real program
    /// aborts — the classic false positive H2 exists to eliminate.
    ///
    /// For every Div/Mod node in the postcondition we ask Z3 whether
    /// `pre ∧ divisor = 0` is satisfiable. SAT means the precondition admits
    /// an input on which the program would abort before establishing post,
    /// i.e. an H2 violation for a Total design. Returns None when healthy.
    fn check_healthiness(&self, d: &Design) -> Result<Option<Vec<String>>> {
        use crate::ir::Termination;
        if !d.ok_observable { return Ok(None); }
        // H2 only promises ok' for Total designs; Partial/Reactive designs
        // never claimed normal termination, so abort paths are not violations.
        if d.termination != Termination::Total { return Ok(None); }

        let divisors = collect_divisors_pred(&d.post);
        if divisors.is_empty() { return Ok(None); }

        let vars = design_closure_vars(d);
        let names: Vec<String> = vars.iter().map(|(n, _)| n.clone()).collect();
        let mut violations: Vec<String> = Vec::new();

        for div in divisors {
            let div_smt = enc_expr(div)?;
            let mut script = String::new();
            script.push_str(&enum_decls(&d.enums));
            declare_typed(&mut script, &vars, &d.structs)?;
            script.push_str(&format!("(assert {})\n", enc_pred(&d.pre)?));
            script.push_str(&format!("(assert (= {} 0))\n", div_smt));
            script.push_str("(check-sat)\n");
            let out = self.run(&script)?;
            if first_status(&out) == Some("sat") {
                let mut model_script = script;
                model_script.push_str("(get-model)\n");
                let model_out = self.run(&model_script)?;
                violations.push(
                    "H2 violation (Total): divisor of a division/modulo in the postcondition can be 0 under the precondition — the program may abort before terminating normally".into(),
                );
                if let Ok(CheckResult::Counterexample(w)) = parse_result(&model_out, &names) {
                    for line in w { violations.push(format!("    {}", line)); }
                }
            }
        }
        Ok(if violations.is_empty() { None } else { Some(violations) })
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

        // E4: reject undeclared variables in both spec and impl.
        // The imp_post has already had its return variables renamed to match
        // spec names (subst_primed above), so check the impl against its
        // ORIGINAL declared returns — after renaming "result_post" becomes
        // "r_post" (the spec's symbol) which would otherwise look undeclared.
        {
            let spec_declared = design_typed_vars(spec);
            check_no_undeclared(&spec_declared, &[&spec.pre, &spec.post], &spec.name)?;
            // B7: invariants must be checked for undeclared variables too.
            for inv in &spec.invariants {
                check_no_undeclared(&spec_declared, &[inv], &spec.name)?;
            }
            // Check impl against its own declared returns, not the renamed post.
            let imp_declared = design_typed_vars(imp);
            check_no_undeclared(&imp_declared, &[&imp.pre, &imp.post], &imp.name)?;
            for inv in &imp.invariants {
                check_no_undeclared(&imp_declared, &[inv], &imp.name)?;
            }
        }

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

        // ---------------------------------------------------------------- v0.6 → P0-1
        // Unified single-query refinement (ok-observable pairs): ONE Z3
        // query whose UNSAT establishes all four obligations at once:
        //   unsat( (spec.pre ∧ ¬imp.pre)                        // pre weakening
        //        ∨ (spec.pre ∧ imp.post' ∧ ¬spec.post)         // post strengthening
        //        ∨ (imp.pre  ∧ imp.post' ∧ ¬spec.post)         // safety
        //        ∨ (imp.pre  ∧ imp.post' ∧ ¬(⋀spec.invariants)) ) // invariant preservation
        // The previous encoding asserted the negated obligations and then
        // queried UNSAT(conj ∧ ¬Pred::True) — trivially unsat, so EVERY
        // implementation passed (defect D1). Pred::False as the consequent
        // reduces the query to UNSAT(disjunction) as intended.
        let mut healthiness_notes: Vec<String> = Vec::new();
        let unified_holds = if spec.ok_observable && imp.ok_observable {
            let ce_pre = Pred::And(vec![
                spec.pre.clone(),
                Pred::Not(Box::new(imp.pre.clone())),
            ]);
            let ce_post = Pred::And(vec![
                spec.pre.clone(),
                imp_post.clone(),
                Pred::Not(Box::new(spec.post.clone())),
            ]);
            let ce_safety = Pred::And(vec![
                imp.pre.clone(),
                imp_post.clone(),
                Pred::Not(Box::new(spec.post.clone())),
            ]);
            let mut disjuncts = vec![ce_pre, ce_post, ce_safety];
            if !spec.invariants.is_empty() {
                disjuncts.push(Pred::And(vec![
                    imp.pre.clone(),
                    imp_post.clone(),
                    Pred::Not(Box::new(inv_conj.clone())),
                ]));
            }
            let neg_disj = if disjuncts.len() == 1 {
                disjuncts.pop().expect("non-empty disjuncts")
            } else {
                Pred::Or(disjuncts)
            };
            // UNSAT(neg_disj ∧ ¬False) ≡ UNSAT(neg_disj).
            let holds = self.check_impl_typed(
                &neg_disj, &Pred::False, &typed_vars, &all_enums, &all_structs,
            ).unwrap_or(false);
            // H2 transfer: the implementation must not introduce abort paths
            // outside what the spec's precondition already excludes.
            if holds && spec.termination == crate::ir::Termination::Total {
                for div in collect_divisors_pred(&imp_post) {
                    let div_smt = enc_expr(div)?;
                    let mut script = String::new();
                    script.push_str(&enum_decls(&all_enums));
                    declare_typed(&mut script, &typed_vars, &all_structs)?;
                    script.push_str(&format!("(assert {})\n", enc_pred(&spec.pre)?));
                    script.push_str(&format!("(assert {})\n", enc_pred(&imp.pre)?));
                    script.push_str(&format!("(assert (= {} 0))\n", div_smt));
                    script.push_str("(check-sat)\n");
                    let out = self.run(&script)?;
                    if first_status(&out) == Some("sat") {
                        healthiness_notes.push(
                            "H2 abort path: implementation divides by an expression that can be 0 under the spec precondition — refinement would not preserve Total termination".into(),
                        );
                    }
                }
            }
            Some(holds && healthiness_notes.is_empty())
        } else {
            None
        };

        Ok(RefinementResult {
            impl_name: imp.name.clone(),
            spec_name:  spec.name.clone(),
            pre_holds,
            post_holds,
            safety_holds,
            invariants_hold,
            unified_holds,
            healthiness_notes,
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

    /// Probabilistic Design verification via bounded outcome expansion.
    ///
    /// Step 1: Check post_certain using standard check_design semantics.
    /// Step 2: Expand `outcomes` independent post-state symbol sets.
    ///         Ask Z3: is there an assignment where count(outcomes satisfying
    ///         pre→post_probable) >= ceil(threshold * outcomes)?
    ///         UNSAT = impossible to meet the threshold = violation.
    pub fn check_probabilistic_design(&self, d: &ProbabilisticDesign) -> Result<ProbCheckResult> {
        // Build a Design for the post_certain check
        let certain_design = Design {
            name: d.name.clone(),
            params: d.params.clone(),
            returns: d.returns.clone(),
            pre: d.pre.clone(),
            post: d.post_certain.clone(),
            invariants: vec![],
            enums: d.enums.clone(),
            structs: d.structs.clone(),
            frame: vec![],
            nondet: vec![],
            ok_observable: false,
            termination: crate::ir::Termination::Total,
        };
        let certain_result = self.check_design(&certain_design)?;
        let certain_passed = matches!(certain_result, CheckResult::Valid);
        let mut details: Vec<String> = Vec::new();

        if !certain_passed {
            details.push(format!("✗ post_certain obligation failed for `{}`", d.name));
            if let CheckResult::Counterexample(ref w) | CheckResult::MinimisedCounterexample(ref w) = certain_result {
                for line in w { details.push(format!("    {}", line)); }
            }
            return Ok(ProbCheckResult {
                name: d.name.clone(),
                certain_passed: false,
                probable_passed: false,
                unsupported: false,
                threshold: d.threshold,
                outcomes: d.outcomes,
                details,
            });
        }
        details.push(format!("✓ post_certain verified for `{}`", d.name));

        // D11 (roadmap-1.0-supplement §2.1): a threshold strictly between 0
        // and 1 requires pGCL weakest-pre-expectation semantics (P5-1).
        // The old satisfiability check was unsound: it passed the 99%-threshold
        // spec by merely showing post_probable is *attainable*, not that it
        // holds with the required probability mass. Return UNSUPPORTED until
        // pGCL is implemented.
        if d.threshold > 0.0 && d.threshold < 1.0 {
            details.push(format!(
                "✗ UNSUPPORTED: threshold {:.4} is in (0, 1); pGCL weakest-\
pre-expectation semantics are not yet implemented (roadmap P5-1). \
Use threshold = 1.0 for a deterministic post_probable check, or \
threshold = 0.0 to disable the probabilistic obligation.",
                d.threshold
            ));
            return Ok(ProbCheckResult {
                name: d.name.clone(),
                certain_passed: true,
                probable_passed: false,
                unsupported: true,
                threshold: d.threshold,
                outcomes: d.outcomes,
                details,
            });
        }

        // Threshold-cased obligations for the remaining sound cases:
        //   t >= 1  — validity: pre ⇒ post_probable must hold for every state
        //   t <= 0  — vacuous: nothing to discharge
        let n = d.outcomes.max(1) as usize;
        let probable_passed = if d.threshold <= 0.0 {
            details.push("✓ threshold ≤ 0: probabilistic obligation vacuous".into());
            true
        } else {
            // Typed universe: params plus returns as post-state symbols
            // (<name>_post), matching enc_pred's PrimedVar encoding.
            let mut pvars: Vec<(String, Ty)> = Vec::new();
            for v in &d.params {
                pvars.push((v.name.clone(), v.ty.clone()));
            }
            for v in &d.returns {
                pvars.push((format!("{}{}", v.name, POST), v.ty.clone()));
            }
            // E4: reject undeclared free variables in probabilistic predicates.
            check_no_undeclared(&pvars, &[&d.pre, &d.post_probable], &d.name)?;

            // threshold >= 1.0: validity check (pre ⇒ post_probable)
            let holds = self.check_impl_typed(
                &d.pre, &d.post_probable, &pvars, &d.enums, &d.structs,
            ).unwrap_or(false);
            if holds {
                details.push(format!(
                    "✓ post_probable holds with probability 1 (threshold {:.0}%): pre ⇒ post_probable is valid",
                    d.threshold * 100.0
                ));
            } else {
                details.push(format!(
                    "✗ post_probable violated at threshold {:.0}%: pre does not force post_probable — a satisfying state exists that misses it",
                    d.threshold * 100.0
                ));
            }
            holds
        };

        Ok(ProbCheckResult {
            name: d.name.clone(),
            certain_passed: true,
            probable_passed,
            unsupported: false,
            threshold: d.threshold,
            outcomes: n as u32,
            details,
        })
    }

    /// Validity of p => q, encoded as unsat(p ∧ ¬q). Uses typed declaration.
    pub(crate) fn check_impl_typed(
        &self,
        p: &Pred,
        q: &Pred,
        vars: &[(String, Ty)],
        enums: &[EnumDef],
        structs: &[StructDef],
    ) -> Result<bool> {
        let mut s = String::new();
        s.push_str(&enum_decls(enums));
        declare_typed(&mut s, vars, structs)?;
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
    // E4/frame interplay: a postcondition may legitimately prime a PARAM
    // (frame condition "v' == v" for a non-frame param) and may reference a
    // RETURN's pre-state constant. Their SMT symbols — `param_post` and the
    // unprimed return name — must therefore count as declared for the
    // undeclared-variable guard, otherwise specs like examples/frame_test.json
    // are rejected with a spurious E4 error before Z3 even runs.
    // or_insert: the authoritative entries above (param base symbol, return
    // post symbol) always win over these auxiliary declarations.
    for v in &d.params {
        out.entry(format!("{}{}", v.name, POST))
            .or_insert_with(|| v.ty.clone());
    }
    for v in &d.returns {
        out.entry(v.name.clone()).or_insert_with(|| v.ty.clone());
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
        // Char is encoded as a length-1 String.
        Ty::Char => "String".into(),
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
        Ty::Char => Ok("String".into()),
    }
}

/// Recursively declare flattened SMT constants for one variable.
/// Tuple{fields:[A,B]} -> name__0 (sort A), name__1 (sort B).
/// ResultT{ok:T,..}    -> name__ok (Bool), name__val (sort T).
/// StructT{name}       -> name__field (field sort) for each field in structs.
/// All other types use their direct sort (Option gets companion bool).
/// E4: an unknown StructT definition is an error, not an Int placeholder.
fn component_declare(script: &mut String, name: &str, ty: &Ty, structs: &[StructDef]) -> Result<()> {
    match ty {
        Ty::Tuple { fields } => {
            for (i, f) in fields.iter().enumerate() {
                component_declare(script, &format!("{name}__{i}"), f, structs)?;
            }
        }
        Ty::ResultT { ok, .. } => {
            script.push_str(&format!("(declare-fun {name}__ok () Bool)\n"));
            component_declare(script, &format!("{name}__val"), ok, structs)?;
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
            let def = structs.iter().find(|d| d.name == *sname)
                .ok_or_else(|| anyhow!(
                    "undeclared struct type '{sname}' for variable '{name}' — add it to the spec's structs list (E4)"
                ))?;
            for f in &def.fields {
                component_declare(script, &format!("{name}__{}", f.name), &f.ty, structs)?;
            }
        }
        _ => {
            script.push_str(&format!(
                "(declare-fun {name} () {})\n",
                smt_sort(ty)
            ));
        }
    }
    Ok(())
}

/// Declare a set of typed variables (flattens Tuple, ResultT, and StructT).
pub fn declare_typed(script: &mut String, vars: &[(String, Ty)], structs: &[StructDef]) -> Result<()> {
    for (name, ty) in vars {
        component_declare(script, name, ty, structs)?;
    }
    Ok(())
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
        Pred::ForAll { var: v, bound, body } => {
            scan_expr(bound, acc);
            // v is bound inside body — scan body in a fresh set, then remove v.
            let mut inner = BTreeSet::new();
            scan_pred(body, &mut inner);
            inner.remove(v.as_str());
            acc.extend(inner);
        }
        Pred::Exists { var: v, bound, body } => {
            scan_expr(bound, acc);
            let mut inner = BTreeSet::new();
            scan_pred(body, &mut inner);
            inner.remove(v.as_str());
            acc.extend(inner);
        }
        Pred::IsSome { opt } | Pred::IsNone { opt } => scan_expr(opt, acc),
        Pred::IsOk { res } | Pred::IsErr { res } => scan_expr(res, acc),
        Pred::MapHasKey { map, key, sentinel, bound } => {
            scan_expr(map, acc); scan_expr(key, acc); scan_expr(sentinel, acc);
            if let Some(b) = bound { scan_expr(b, acc); }
        }
        Pred::SetContains { set, elem } => { scan_expr(set, acc); scan_expr(elem, acc); }
        Pred::SetSubset { sub, sup, bound }   => {
            scan_expr(sub, acc); scan_expr(sup, acc);
            if let Some(b) = bound { scan_expr(b, acc); }
        }
        Pred::MapEmpty { map, sentinel, bound } => {
            scan_expr(map, acc); scan_expr(sentinel, acc);
            if let Some(b) = bound { scan_expr(b, acc); }
        }
        Pred::MapForAll { map, sentinel, body, bound, key_var: kv } => {
            scan_expr(map, acc); scan_expr(sentinel, acc);
            if let Some(b) = bound { scan_expr(b, acc); }
            let mut inner = BTreeSet::new();
            scan_pred(body, &mut inner);
            inner.remove(kv.as_str());
            acc.extend(inner);
        }
        Pred::SetEmpty { set, bound } => {
            scan_expr(set, acc);
            if let Some(b) = bound { scan_expr(b, acc); }
        }
        Pred::MapExists { map, sentinel, body, bound, key_var: kv } => {
            scan_expr(map, acc); scan_expr(sentinel, acc);
            if let Some(b) = bound { scan_expr(b, acc); }
            let mut inner = BTreeSet::new();
            scan_pred(body, &mut inner);
            inner.remove(kv.as_str());
            acc.extend(inner);
        }
        Pred::SetExists { set, body, bound, elem_var: ev } => {
            scan_expr(set, acc);
            if let Some(b) = bound { scan_expr(b, acc); }
            let mut inner = BTreeSet::new();
            scan_pred(body, &mut inner);
            inner.remove(ev.as_str());
            acc.extend(inner);
        }
    }
}

fn scan_expr(e: &Expr, acc: &mut BTreeSet<String>) {
    match e {
        Expr::Var(n)       => { acc.insert(n.clone()); }
        Expr::PrimedVar(n) => { acc.insert(format!("{}{}", n, POST)); }
        Expr::IntLit(_) | Expr::FloatLit(_) | Expr::BoolLit(_) | Expr::StrLit(_)
        | Expr::BigLit(_)
        | Expr::MachineRef(_) | Expr::StateRef { .. } | Expr::CharLit(_) => {}
        Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) | Expr::Div(a, b)
        | Expr::IntDiv(a, b)
        | Expr::Mod(a, b) | Expr::SeqConcat(a, b) | Expr::StrConcat(a, b)
        | Expr::SeqNth(a, b) | Expr::StrIndexOf(a, b)
        | Expr::BitAnd(a, b) | Expr::BitOr(a, b) | Expr::BitXor(a, b)
        | Expr::Shl(a, b) | Expr::Shr(a, b) => { scan_expr(a, acc); scan_expr(b, acc); }
        Expr::Neg(a) | Expr::StrLen(a) | Expr::SeqLen(a) | Expr::Abs(a) | Expr::Floor(a) | Expr::Ceil(a) => scan_expr(a, acc),
        Expr::StrSubstr(a, b, c) | Expr::StrReplace(a, b, c) => {
            scan_expr(a, acc); scan_expr(b, acc); scan_expr(c, acc);
        }
        Expr::StrAt { s, i } => { scan_expr(s, acc); scan_expr(i, acc); }
        Expr::TupleGet { tup, .. } => scan_expr(tup, acc),
        Expr::TupleLit { elems } => elems.iter().for_each(|e| scan_expr(e, acc)),
        Expr::OkVal(e) | Expr::ErrVal(e) => scan_expr(e, acc),
        Expr::MapGet { map, key } => { scan_expr(map, acc); scan_expr(key, acc); }
        Expr::MapSet { map, key, val } => {
            scan_expr(map, acc); scan_expr(key, acc); scan_expr(val, acc);
        }
        Expr::SetAdd { set, elem } => { scan_expr(set, acc); scan_expr(elem, acc); }
        Expr::MapDelete { map, key, sentinel } => {
            scan_expr(map, acc); scan_expr(key, acc); scan_expr(sentinel, acc);
        }
        Expr::SetRemove { set, elem } => { scan_expr(set, acc); scan_expr(elem, acc); }
        Expr::EnumVal { .. } => {}
        Expr::FieldGet { rec, .. } => scan_expr(rec, acc),
    }
}

/// E4: Reject a Design whose predicates reference a name that is not declared
/// in `params` or `returns`. Called from `check_design` and
/// `check_refinement` after the typed-var map is built, so the error surfaces
/// before any Z3 query runs.
///
/// Primed-variable SMT symbols (`x_post`) come from declared returns and are
/// already in the typed map — this check never fires on them.
///
/// The check can be disabled by setting `UTP_LENIENT_VARS=1` for callers that
/// intentionally use free constants (advisory / Protocol paths).
fn check_no_undeclared(vars: &[(String, Ty)], preds: &[&Pred], design_name: &str) -> Result<()> {
    if std::env::var("UTP_LENIENT_VARS").as_deref() == Ok("1") {
        return Ok(());
    }
    let declared: BTreeSet<&str> = vars.iter().map(|(n, _)| n.as_str()).collect();
    let mut free: BTreeSet<String> = BTreeSet::new();
    for p in preds {
        scan_pred(p, &mut free);
    }
    let mut undecl: Vec<String> = free
        .into_iter()
        .filter(|n| !declared.contains(n.as_str()))
        .collect();
    undecl.sort();
    if !undecl.is_empty() {
        return Err(anyhow!(
            "undeclared variable(s) {:?} in spec/impl '{}' — add them to params or returns (E4)",
            undecl, design_name
        ));
    }
    Ok(())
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

// ---------------------------------------------------------------------------
// v0.6.0 — divisor collection for the H2 abort-path check
// ---------------------------------------------------------------------------

/// Collect the divisor sub-expressions of every Div / IntDiv / Mod node in a
/// predicate tree. These are the expressions whose value must be nonzero on
/// every execution for a Total design to terminate normally.
fn collect_divisors_pred<'a>(p: &'a Pred) -> Vec<&'a Expr> {
    let mut acc = Vec::new();
    collect_divisors_pred_into(p, &mut acc);
    acc
}

#[cfg(test)]
mod divisor_tests {
    use super::*;
    use crate::ir::{CmpOp, Expr, Pred};

    fn var(n: &str) -> Expr { Expr::Var(n.into()) }
    fn int(n: i64) -> Expr { Expr::IntLit(n) }
    fn boxed(e: Expr) -> Box<Expr> { Box::new(e) }

    #[test]
    fn no_divisor_in_plain_predicate() {
        let p = Pred::Cmp {
            lhs: Expr::Add(boxed(var("a")), boxed(var("b"))),
            op: CmpOp::Ge,
            rhs: int(0),
        };
        assert!(collect_divisors_pred(&p).is_empty());
    }

    #[test]
    fn collects_intdiv_and_mod_divisors() {
        // post: r' = (a // b) % c + a / d
        let div_term = Expr::Add(
            boxed(Expr::Mod(
                boxed(Expr::IntDiv(boxed(var("a")), boxed(var("b")))),
                boxed(var("c")),
            )),
            boxed(Expr::Div(boxed(var("a")), boxed(var("d")))),
        );
        let p = Pred::Cmp {
            lhs: Expr::PrimedVar("r".into()),
            op: CmpOp::Eq,
            rhs: div_term,
        };
        let ds = collect_divisors_pred(&p);
        assert_eq!(ds.len(), 3, "IntDiv/Mod/Div divisors all collected");
        // Each collected divisor must be exactly Var(b) / Var(c) / Var(d).
        for d in &ds {
            assert!(matches!(d, Expr::Var(n) if n == "b" || n == "c" || n == "d"));
        }
    }

    #[test]
    fn collects_through_nested_logic_and_quantifiers() {
        // post: (∀ k ∈ [0..n). body) ∧ (x' = 10 % m)
        let forall = Pred::ForAll {
            var: "k".into(),
            bound: boxed(var("n")),
            body: Box::new(Pred::Cmp {
                lhs: Expr::Mod(boxed(var("k")), boxed(var("m"))),
                op: CmpOp::Ne,
                rhs: int(0),
            }),
        };
        let eq = Pred::Cmp {
            lhs: Expr::PrimedVar("x".into()),
            op: CmpOp::Eq,
            rhs: Expr::Mod(boxed(int(10)), boxed(var("m2"))),
        };
        let p = Pred::And(vec![forall, eq]);
        let ds = collect_divisors_pred(&p);
        assert_eq!(ds.len(), 2);
        assert!(matches!(ds[0], Expr::Var(n) if n == "m"));
        assert!(matches!(ds[1], Expr::Var(n) if n == "m2"));
    }

    #[test]
    fn divisor_of_divisor_also_collected() {
        // post: r' = a / (b / c) — both the inner divisor c and the outer divisor (b/c) are collected.
        // DFS order: recurse into outer divisor (b/c) first → pushes c (inner divisor),
        // then pushes (b/c) itself as the outer divisor. So ds = [c, b/c].
        let p = Pred::Cmp {
            lhs: Expr::PrimedVar("r".into()),
            op: CmpOp::Eq,
            rhs: Expr::Div(
                boxed(var("a")),
                boxed(Expr::Div(boxed(var("b")), boxed(var("c")))),
            ),
        };
        let ds = collect_divisors_pred(&p);
        assert_eq!(ds.len(), 2);
        // ds[0] is c (inner divisor, collected first by DFS)
        assert!(matches!(ds[0], Expr::Var(n) if n == "c"));
        // ds[1] is b/c (the outer divisor expression, collected after recursing into it)
        assert!(matches!(ds[1], Expr::Div(_, _)));
    }
}


fn collect_divisors_pred_into<'a>(p: &'a Pred, acc: &mut Vec<&'a Expr>) {
    match p {
        Pred::True | Pred::False => {}
        Pred::Cmp { lhs, rhs, .. } => {
            collect_divisors_expr_into(lhs, acc);
            collect_divisors_expr_into(rhs, acc);
        }
        Pred::And(ps) | Pred::Or(ps) => ps.iter().for_each(|q| collect_divisors_pred_into(q, acc)),
        Pred::Not(inner) => collect_divisors_pred_into(inner, acc),
        Pred::Implies(a, b) => {
            collect_divisors_pred_into(a, acc);
            collect_divisors_pred_into(b, acc);
        }
        Pred::StrContains { haystack, needle } => {
            collect_divisors_expr_into(haystack, acc);
            collect_divisors_expr_into(needle, acc);
        }
        Pred::SeqContains { seq, elem } => {
            collect_divisors_expr_into(seq, acc);
            collect_divisors_expr_into(elem, acc);
        }
        Pred::StrPrefix { prefix, s } => {
            collect_divisors_expr_into(prefix, acc);
            collect_divisors_expr_into(s, acc);
        }
        Pred::StrSuffix { suffix, s } => {
            collect_divisors_expr_into(suffix, acc);
            collect_divisors_expr_into(s, acc);
        }
        Pred::ForAll { bound, body, .. } | Pred::Exists { bound, body, .. } => {
            collect_divisors_expr_into(bound, acc);
            collect_divisors_pred_into(body, acc);
        }
        Pred::IsSome { opt } | Pred::IsNone { opt } => collect_divisors_expr_into(opt, acc),
        Pred::IsOk { res } | Pred::IsErr { res } => collect_divisors_expr_into(res, acc),
        Pred::MapHasKey { map, key, sentinel, bound } => {
            collect_divisors_expr_into(map, acc);
            collect_divisors_expr_into(key, acc);
            collect_divisors_expr_into(sentinel, acc);
            if let Some(b) = bound { collect_divisors_expr_into(b, acc); }
        }
        Pred::SetContains { set, elem } => {
            collect_divisors_expr_into(set, acc);
            collect_divisors_expr_into(elem, acc);
        }
        Pred::SetSubset { sub, sup, bound } => {
            collect_divisors_expr_into(sub, acc);
            collect_divisors_expr_into(sup, acc);
            if let Some(b) = bound { collect_divisors_expr_into(b, acc); }
        }
        Pred::MapEmpty { map, sentinel, bound } => {
            collect_divisors_expr_into(map, acc);
            collect_divisors_expr_into(sentinel, acc);
            if let Some(b) = bound { collect_divisors_expr_into(b, acc); }
        }
        Pred::MapForAll { map, sentinel, body, bound, .. } => {
            collect_divisors_expr_into(map, acc);
            collect_divisors_expr_into(sentinel, acc);
            collect_divisors_pred_into(body, acc);
            if let Some(b) = bound { collect_divisors_expr_into(b, acc); }
        }
        Pred::SetEmpty { set, bound } => {
            collect_divisors_expr_into(set, acc);
            if let Some(b) = bound { collect_divisors_expr_into(b, acc); }
        }
        Pred::MapExists { map, sentinel, body, bound, .. } => {
            collect_divisors_expr_into(map, acc);
            collect_divisors_expr_into(sentinel, acc);
            collect_divisors_pred_into(body, acc);
            if let Some(b) = bound { collect_divisors_expr_into(b, acc); }
        }
        Pred::SetExists { set, body, bound, .. } => {
            collect_divisors_expr_into(set, acc);
            collect_divisors_pred_into(body, acc);
            if let Some(b) = bound { collect_divisors_expr_into(b, acc); }
        }
    }
}

fn collect_divisors_expr_into<'a>(e: &'a Expr, acc: &mut Vec<&'a Expr>) {
    match e {
        // The divisor is the second argument; recurse into both and push the divisor.
        Expr::Div(a, b) | Expr::IntDiv(a, b) | Expr::Mod(a, b) => {
            collect_divisors_expr_into(a, acc);
            collect_divisors_expr_into(b, acc);
            acc.push(b);
        }
        // Two-child arithmetic / sequence nodes — no divisor at this level.
        Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b)
        | Expr::SeqNth(a, b) | Expr::StrIndexOf(a, b)
        | Expr::BitAnd(a, b) | Expr::BitOr(a, b) | Expr::BitXor(a, b)
        | Expr::Shl(a, b) | Expr::Shr(a, b)
        | Expr::SeqConcat(a, b) | Expr::StrConcat(a, b) => {
            collect_divisors_expr_into(a, acc);
            collect_divisors_expr_into(b, acc);
        }
        // Single-child wrappers.
        Expr::Neg(a) | Expr::StrLen(a) | Expr::SeqLen(a)
        | Expr::Abs(a) | Expr::Floor(a) | Expr::Ceil(a)
        | Expr::OkVal(a) | Expr::ErrVal(a) => collect_divisors_expr_into(a, acc),
        // Three-child string operations.
        Expr::StrSubstr(a, b, c) | Expr::StrReplace(a, b, c) => {
            collect_divisors_expr_into(a, acc);
            collect_divisors_expr_into(b, acc);
            collect_divisors_expr_into(c, acc);
        }
        Expr::StrAt { s, i } => {
            collect_divisors_expr_into(s, acc);
            collect_divisors_expr_into(i, acc);
        }
        Expr::TupleLit { elems } => elems.iter().for_each(|x| collect_divisors_expr_into(x, acc)),
        Expr::TupleGet { tup, .. } => collect_divisors_expr_into(tup, acc),
        Expr::FieldGet { rec, .. } => collect_divisors_expr_into(rec, acc),
        Expr::MapGet { map, key } => {
            collect_divisors_expr_into(map, acc);
            collect_divisors_expr_into(key, acc);
        }
        Expr::MapSet { map, key, val } => {
            collect_divisors_expr_into(map, acc);
            collect_divisors_expr_into(key, acc);
            collect_divisors_expr_into(val, acc);
        }
        Expr::SetAdd { set, elem } | Expr::SetRemove { set, elem } => {
            collect_divisors_expr_into(set, acc);
            collect_divisors_expr_into(elem, acc);
        }
        Expr::MapDelete { map, key, sentinel } => {
            collect_divisors_expr_into(map, acc);
            collect_divisors_expr_into(key, acc);
            collect_divisors_expr_into(sentinel, acc);
        }
        // Leaves: no sub-expressions.
        Expr::Var(_) | Expr::PrimedVar(_) | Expr::IntLit(_) | Expr::BigLit(_)
        | Expr::FloatLit(_) | Expr::BoolLit(_) | Expr::StrLit(_) | Expr::CharLit(_)
        | Expr::EnumVal { .. } | Expr::MachineRef(_) | Expr::StateRef { .. } => {}
    }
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
        Pred::MapHasKey { map, key, sentinel, bound } => {
            scan_primed_names_expr(map, acc); scan_primed_names_expr(key, acc); scan_primed_names_expr(sentinel, acc);
            if let Some(b) = bound { scan_primed_names_expr(b, acc); }
        }
        Pred::SetContains { set, elem } => { scan_primed_names_expr(set, acc); scan_primed_names_expr(elem, acc); }
        Pred::SetSubset { sub, sup, bound }     => {
            scan_primed_names_expr(sub, acc); scan_primed_names_expr(sup, acc);
            if let Some(b) = bound { scan_primed_names_expr(b, acc); }
        }
        Pred::MapEmpty { map, sentinel, bound } => {
            scan_primed_names_expr(map, acc); scan_primed_names_expr(sentinel, acc);
            if let Some(b) = bound { scan_primed_names_expr(b, acc); }
        }
        Pred::MapForAll { map, sentinel, body, bound, .. } => {
            scan_primed_names_expr(map, acc); scan_primed_names_expr(sentinel, acc); scan_primed_names(body, acc);
            if let Some(b) = bound { scan_primed_names_expr(b, acc); }
        }
        Pred::SetEmpty { set, bound } => {
            scan_primed_names_expr(set, acc);
            if let Some(b) = bound { scan_primed_names_expr(b, acc); }
        }
        Pred::MapExists { map, sentinel, body, bound, .. } => {
            scan_primed_names_expr(map, acc); scan_primed_names_expr(sentinel, acc); scan_primed_names(body, acc);
            if let Some(b) = bound { scan_primed_names_expr(b, acc); }
        }
        Pred::SetExists { set, body, bound, .. } => {
            scan_primed_names_expr(set, acc); scan_primed_names(body, acc);
            if let Some(b) = bound { scan_primed_names_expr(b, acc); }
        }
    }
}

fn scan_primed_names_expr(e: &Expr, acc: &mut BTreeSet<String>) {
    match e {
        Expr::PrimedVar(n) => { acc.insert(n.clone()); }
        Expr::Var(_) | Expr::IntLit(_) | Expr::FloatLit(_) | Expr::BoolLit(_) | Expr::StrLit(_)
        | Expr::BigLit(_)
        | Expr::MachineRef(_) | Expr::StateRef { .. } | Expr::EnumVal { .. } | Expr::CharLit(_) => {}
        Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) | Expr::Div(a, b)
        | Expr::IntDiv(a, b)
        | Expr::Mod(a, b) | Expr::SeqConcat(a, b) | Expr::StrConcat(a, b)
        | Expr::SeqNth(a, b) | Expr::StrIndexOf(a, b)
        | Expr::BitAnd(a, b) | Expr::BitOr(a, b) | Expr::BitXor(a, b)
        | Expr::Shl(a, b) | Expr::Shr(a, b) => { scan_primed_names_expr(a, acc); scan_primed_names_expr(b, acc); }
        Expr::Neg(a) | Expr::StrLen(a) | Expr::SeqLen(a) | Expr::Abs(a) | Expr::Floor(a) | Expr::Ceil(a) => scan_primed_names_expr(a, acc),
        Expr::StrSubstr(a, b, c) | Expr::StrReplace(a, b, c) => {
            scan_primed_names_expr(a, acc); scan_primed_names_expr(b, acc); scan_primed_names_expr(c, acc);
        }
        Expr::StrAt { s, i } => {
            scan_primed_names_expr(s, acc); scan_primed_names_expr(i, acc);
        }
        Expr::TupleGet { tup, .. } => scan_primed_names_expr(tup, acc),
        Expr::TupleLit { elems } => elems.iter().for_each(|e| scan_primed_names_expr(e, acc)),
        Expr::OkVal(e) | Expr::ErrVal(e) => scan_primed_names_expr(e, acc),
        Expr::MapGet { map, key } => { scan_primed_names_expr(map, acc); scan_primed_names_expr(key, acc); }
        Expr::MapSet { map, key, val } => {
            scan_primed_names_expr(map, acc); scan_primed_names_expr(key, acc); scan_primed_names_expr(val, acc);
        }
        Expr::SetAdd { set, elem } => { scan_primed_names_expr(set, acc); scan_primed_names_expr(elem, acc); }
        Expr::MapDelete { map, key, sentinel } => {
            scan_primed_names_expr(map, acc); scan_primed_names_expr(key, acc); scan_primed_names_expr(sentinel, acc);
        }
        Expr::SetRemove { set, elem } => { scan_primed_names_expr(set, acc); scan_primed_names_expr(elem, acc); }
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

/// Rewrite each PrimedVar(name) in a predicate to Var(map[name]) for probabilistic outcome encoding.
pub(crate) fn subst_primed_to_var(p: &Pred, map: &std::collections::HashMap<String, String>) -> Pred {
    if map.is_empty() { return p.clone(); }
    match p {
        Pred::True | Pred::False => p.clone(),
        Pred::Cmp { lhs, op, rhs } => Pred::Cmp {
            lhs: subst_primed_to_var_expr(lhs, map),
            op: op.clone(),
            rhs: subst_primed_to_var_expr(rhs, map),
        },
        Pred::And(ps) => Pred::And(ps.iter().map(|q| subst_primed_to_var(q, map)).collect()),
        Pred::Or(ps)  => Pred::Or(ps.iter().map(|q| subst_primed_to_var(q, map)).collect()),
        Pred::Not(inner) => Pred::Not(Box::new(subst_primed_to_var(inner, map))),
        Pred::Implies(a, b) => Pred::Implies(
            Box::new(subst_primed_to_var(a, map)),
            Box::new(subst_primed_to_var(b, map)),
        ),
        _ => p.clone(),
    }
}

fn subst_primed_to_var_expr(e: &Expr, map: &std::collections::HashMap<String, String>) -> Expr {
    match e {
        Expr::PrimedVar(n) => match map.get(n) {
            Some(new_name) => Expr::Var(new_name.clone()),
            None => e.clone(),
        },
        Expr::Add(a, b) => Expr::Add(Box::new(subst_primed_to_var_expr(a, map)), Box::new(subst_primed_to_var_expr(b, map))),
        Expr::Sub(a, b) => Expr::Sub(Box::new(subst_primed_to_var_expr(a, map)), Box::new(subst_primed_to_var_expr(b, map))),
        Expr::Mul(a, b) => Expr::Mul(Box::new(subst_primed_to_var_expr(a, map)), Box::new(subst_primed_to_var_expr(b, map))),
        _ => e.clone(),
    }
}


/// Rewrite every PrimedVar named `from` in a predicate to PrimedVar `to`.
/// Pre-state Var occurrences are untouched. Structural recursion over Pred.
pub(crate) fn subst_primed(p: &Pred, map: &std::collections::HashMap<String, String>) -> Pred {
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
        Pred::MapHasKey { map: m, key: k, sentinel: s, bound: bd } => Pred::MapHasKey {
            map:      Box::new(subst_expr_primed(m, map)),
            key:      Box::new(subst_expr_primed(k, map)),
            sentinel: Box::new(subst_expr_primed(s, map)),
            bound:    bd.as_ref().map(|b| Box::new(subst_expr_primed(b, map))),
        },
        Pred::SetContains { set, elem } => Pred::SetContains {
            set:  Box::new(subst_expr_primed(set, map)),
            elem: Box::new(subst_expr_primed(elem, map)),
        },
        Pred::SetSubset { sub, sup, bound } => Pred::SetSubset {
            sub: Box::new(subst_expr_primed(sub, map)),
            sup: Box::new(subst_expr_primed(sup, map)),
            bound: bound.as_ref().map(|b| Box::new(subst_expr_primed(b, map))),
        },
        Pred::MapEmpty { map: m, sentinel: s, bound: bd } => Pred::MapEmpty {
            map:      Box::new(subst_expr_primed(m, map)),
            sentinel: Box::new(subst_expr_primed(s, map)),
            bound: bd.as_ref().map(|b| Box::new(subst_expr_primed(b, map))),
        },
        Pred::MapForAll { map: m, key_var: kv, sentinel: s, body: b, bound: bd } => Pred::MapForAll {
            map:      Box::new(subst_expr_primed(m, map)),
            key_var:  kv.clone(),
            sentinel: Box::new(subst_expr_primed(s, map)),
            body:     Box::new(subst_primed(b, map)),
            bound: bd.as_ref().map(|b| Box::new(subst_expr_primed(b, map))),
        },
        Pred::SetEmpty { set, bound: bd } => Pred::SetEmpty {
            set: Box::new(subst_expr_primed(set, map)),
            bound: bd.as_ref().map(|b| Box::new(subst_expr_primed(b, map))),
        },
        Pred::MapExists { map: m, key_var: kv, sentinel: s, body: b, bound: bd } => Pred::MapExists {
            map:      Box::new(subst_expr_primed(m, map)),
            key_var:  kv.clone(),
            sentinel: Box::new(subst_expr_primed(s, map)),
            body:     Box::new(subst_primed(b, map)),
            bound: bd.as_ref().map(|b| Box::new(subst_expr_primed(b, map))),
        },
        Pred::SetExists { set, elem_var: ev, body: b, bound: bd } => Pred::SetExists {
            set: Box::new(subst_expr_primed(set, map)),
            elem_var: ev.clone(),
            body: Box::new(subst_primed(b, map)),
            bound: bd.as_ref().map(|b| Box::new(subst_expr_primed(b, map))),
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
        Expr::IntDiv(a, b) => Expr::IntDiv(bx(subst_expr_primed(a, map)), bx(subst_expr_primed(b, map))),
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
        Expr::MapDelete { map: m, key: k, sentinel: s } => Expr::MapDelete {
            map:      bx(subst_expr_primed(m, map)),
            key:      bx(subst_expr_primed(k, map)),
            sentinel: bx(subst_expr_primed(s, map)),
        },
        Expr::SetRemove { set: st, elem: el } => Expr::SetRemove {
            set:  bx(subst_expr_primed(st, map)),
            elem: bx(subst_expr_primed(el, map)),
        },
        Expr::EnumVal { .. } => e.clone(),
        Expr::FieldGet { rec, field } => Expr::FieldGet {
            rec: bx(subst_expr_primed(rec, map)),
            field: field.clone(),
        },
        Expr::StrAt { s, i } => Expr::StrAt {
            s: bx(subst_expr_primed(s, map)),
            i: bx(subst_expr_primed(i, map)),
        },
        _ => e.clone(),
    }
}

#[inline]
fn bx(e: Expr) -> Box<Expr> { Box::new(e) }

// ---------------------------------------------------------------------------
// Bounded expansion helpers (quantifier-free Map/Set predicates)
// ---------------------------------------------------------------------------

/// Extract i64 from an IntLit expr if present.
pub(crate) fn try_int_lit(e: &Expr) -> Option<i64> {
    if let Expr::IntLit(n) = e { Some(*n) } else { None }
}

// --- pub(crate) wrappers for the stepped/prefixed encoders (machine, concurrent) ---

pub(crate) fn expand_map_forall_bounded_pub(
    map_smt: &str, key_var: &str, sentinel_smt: &str,
    n: i64, body: &Pred, enc: impl Fn(&Pred) -> Result<String>,
) -> Result<String> {
    expand_map_forall_bounded(map_smt, key_var, sentinel_smt, n, body, enc)
}

pub(crate) fn expand_map_exists_bounded_pub(
    map_smt: &str, key_var: &str, sentinel_smt: &str,
    n: i64, body: &Pred, enc: impl Fn(&Pred) -> Result<String>,
) -> Result<String> {
    expand_map_exists_bounded(map_smt, key_var, sentinel_smt, n, body, enc)
}

pub(crate) fn expand_set_exists_bounded_pub(
    set_smt: &str, elem_var: &str,
    n: i64, body: &Pred, enc: impl Fn(&Pred) -> Result<String>,
) -> Result<String> {
    expand_set_exists_bounded(set_smt, elem_var, n, body, enc)
}

pub(crate) fn expand_set_subset_bounded_pub(sub_smt: &str, sup_smt: &str, n: i64) -> String {
    expand_set_subset_bounded(sub_smt, sup_smt, n)
}

pub(crate) fn expand_map_empty_bounded_pub(map_smt: &str, sentinel_smt: &str, n: i64) -> String {
    expand_map_empty_bounded(map_smt, sentinel_smt, n)
}

pub(crate) fn expand_set_empty_bounded_pub(set_smt: &str, n: i64) -> String {
    expand_set_empty_bounded(set_smt, n)
}

/// Join one-part or multi-part conjunction.
fn join_and(parts: Vec<String>) -> String {
    if parts.is_empty() { "true".into() }
    else if parts.len() == 1 { parts.into_iter().next().unwrap() }
    else { format!("(and {})", parts.join(" ")) }
}

/// Join one-part or multi-part disjunction.
fn join_or(parts: Vec<String>) -> String {
    if parts.is_empty() { "false".into() }
    else if parts.len() == 1 { parts.into_iter().next().unwrap() }
    else { format!("(or {})", parts.join(" ")) }
}

/// Bounded MapHasKey: (or (and (= key i) (distinct (select map i) sentinel)) for i in 0..n)
/// Expands to a finite disjunction — no Z3 quantifier, no unbounded Array theory.
fn expand_map_haskey_bounded(map_smt: &str, key_smt: &str, sentinel_smt: &str, n: i64) -> String {
    if n <= 0 { return "false".into(); }
    let parts: Vec<String> = (0..n)
        .map(|i| format!(
            "(and (= {} {}) (distinct (select {} {}) {}))",
            key_smt, i, map_smt, i, sentinel_smt
        ))
        .collect();
    join_or(parts)
}

/// Public wrapper (used by machine.rs / concurrent.rs).
pub(crate) fn expand_map_haskey_bounded_pub(map_smt: &str, key_smt: &str, sentinel_smt: &str, n: i64) -> String {
    expand_map_haskey_bounded(map_smt, key_smt, sentinel_smt, n)
}

/// Bounded MapForAll: (and (=> (distinct (select map i) sentinel) body[i]) for i in 0..n)
fn expand_map_forall_bounded(
    map_smt: &str, key_var: &str, sentinel_smt: &str,
    n: i64, body: &Pred, enc: impl Fn(&Pred) -> Result<String>,
) -> Result<String> {
    if n <= 0 { return Ok("true".into()); }
    let parts: Result<Vec<String>> = (0..n).map(|i| {
        let body_sub = subst_pred_var(body, key_var, i);
        Ok(format!("(=> (distinct (select {} {}) {}) {})",
            map_smt, i, sentinel_smt, enc(&body_sub)?))
    }).collect();
    Ok(join_and(parts?))
}

/// Bounded MapExists: (or (and (distinct (select map i) sentinel) body[i]) for i in 0..n)
fn expand_map_exists_bounded(
    map_smt: &str, key_var: &str, sentinel_smt: &str,
    n: i64, body: &Pred, enc: impl Fn(&Pred) -> Result<String>,
) -> Result<String> {
    if n <= 0 { return Ok("false".into()); }
    let parts: Result<Vec<String>> = (0..n).map(|i| {
        let body_sub = subst_pred_var(body, key_var, i);
        Ok(format!("(and (distinct (select {} {}) {}) {})",
            map_smt, i, sentinel_smt, enc(&body_sub)?))
    }).collect();
    Ok(join_or(parts?))
}

/// Bounded SetExists: (or (and (select set i) body[i]) for i in 0..n)
fn expand_set_exists_bounded(
    set_smt: &str, elem_var: &str,
    n: i64, body: &Pred, enc: impl Fn(&Pred) -> Result<String>,
) -> Result<String> {
    if n <= 0 { return Ok("false".into()); }
    let parts: Result<Vec<String>> = (0..n).map(|i| {
        let body_sub = subst_pred_var(body, elem_var, i);
        Ok(format!("(and (select {} {}) {})", set_smt, i, enc(&body_sub)?))
    }).collect();
    Ok(join_or(parts?))
}

/// Bounded SetSubset: (and (=> (select sub i) (select sup i)) for i in 0..n)
fn expand_set_subset_bounded(sub_smt: &str, sup_smt: &str, n: i64) -> String {
    if n <= 0 { return "true".into(); }
    let parts: Vec<String> = (0..n)
        .map(|i| format!("(=> (select {} {}) (select {} {}))", sub_smt, i, sup_smt, i))
        .collect();
    join_and(parts)
}

/// Bounded MapEmpty: (and (= (select map i) sentinel) for i in 0..n)
fn expand_map_empty_bounded(map_smt: &str, sentinel_smt: &str, n: i64) -> String {
    if n <= 0 { return "true".into(); }
    let parts: Vec<String> = (0..n)
        .map(|i| format!("(= (select {} {}) {})", map_smt, i, sentinel_smt))
        .collect();
    join_and(parts)
}

/// Bounded SetEmpty: (and (not (select set i)) for i in 0..n)
fn expand_set_empty_bounded(set_smt: &str, n: i64) -> String {
    if n <= 0 { return "true".into(); }
    let parts: Vec<String> = (0..n)
        .map(|i| format!("(not (select {} {}))", set_smt, i))
        .collect();
    join_and(parts)
}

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
        // Z3 arrays are total; "has key" is encoded as (distinct (select map key) sentinel).
        // When `bound` is Some(n), expands to a finite disjunction over keys [0..n) —
        // no Z3 quantifier, fully ground SMT for small key domains.
        Pred::MapHasKey { map, key, sentinel, bound } => {
            let ms = enc_expr(map)?;
            let ks = enc_expr(key)?;
            let sn = enc_expr(sentinel)?;
            if let Some(b) = bound {
                if let Some(n) = try_int_lit(b) {
                    return Ok(expand_map_haskey_bounded(&ms, &ks, &sn, n));
                }
            }
            Ok(format!("(distinct (select {} {}) {})", ms, ks, sn))
        }
        // Set membership: (select set elem) == true in the (Array elem Bool) encoding.
        Pred::SetContains { set, elem } => Ok(format!(
            "(select {} {})", enc_expr(set)?, enc_expr(elem)?
        )),
        // SetSubset: sub ⊆ sup over a finite element domain [0..bound) when a
        // literal bound is supplied (quantifier-free); otherwise fall back to
        // a Z3 universally-quantified formula over a fresh bound var.
        Pred::SetSubset { sub, sup, bound } => {
            let ss = enc_expr(sub)?;
            let sp = enc_expr(sup)?;
            if let Some(b) = bound {
                if let Some(n) = try_int_lit(b) {
                    if n <= 0 { return Ok("true".into()); }
                    let parts: Vec<String> = (0..n)
                        .map(|i| format!("(=> (select {} {}) (select {} {}))", ss, i, sp, i))
                        .collect();
                    return Ok(if parts.len() == 1 {
                        parts.into_iter().next().unwrap()
                    } else {
                        format!("(and {})", parts.join(" "))
                    });
                }
            }
            Ok(format!(
                "(forall ((__k Int)) (=> (select {} __k) (select {} __k)))",
                ss, sp
            ))
        }
        // MapEmpty: all entries equal the sentinel value.
        // Bounded form: (= (select map i) sentinel) for each i ∈ [0..n).
        Pred::MapEmpty { map, sentinel, bound } => {
            let ms = enc_expr(map)?;
            let sn = enc_expr(sentinel)?;
            if let Some(b) = bound {
                if let Some(n) = try_int_lit(b) {
                    if n <= 0 { return Ok("true".into()); }
                    let parts: Vec<String> = (0..n)
                        .map(|i| format!("(= (select {} {}) {})", ms, i, sn))
                        .collect();
                    return Ok(if parts.len() == 1 {
                        parts.into_iter().next().unwrap()
                    } else {
                        format!("(and {})", parts.join(" "))
                    });
                }
            }
            Ok(format!("(forall ((__k Int)) (= (select {} __k) {}))", ms, sn))
        }
        // MapForAll: ∀k: map[k] ≠ sentinel → body(k).
        // Bounded form: finite conjunction over keys [0..n) — no SMT quantifier,
        // sidestepping Z3 quantifier instability entirely.
        Pred::MapForAll { map, key_var, sentinel, body, bound } => {
            let ms = enc_expr(map)?;
            let sn = enc_expr(sentinel)?;
            if let Some(b) = bound {
                if let Some(n) = try_int_lit(b) {
                    return expand_map_forall_bounded(&ms, key_var, &sn, n, body, enc_pred);
                }
            }
            Ok(format!(
                "(forall (({} Int)) (=> (distinct (select {} {}) {}) {}))",
                key_var, ms, key_var, sn,
                enc_pred(body)?
            ))
        }
        // SetEmpty: no element is in the set.
        // Bounded form: (not (select set i)) for each i ∈ [0..n).
        Pred::SetEmpty { set, bound } => {
            let ss = enc_expr(set)?;
            if let Some(b) = bound {
                if let Some(n) = try_int_lit(b) {
                    if n <= 0 { return Ok("true".into()); }
                    let parts: Vec<String> = (0..n)
                        .map(|i| format!("(not (select {} {}))", ss, i))
                        .collect();
                    return Ok(if parts.len() == 1 {
                        parts.into_iter().next().unwrap()
                    } else {
                        format!("(and {})", parts.join(" "))
                    });
                }
            }
            Ok(format!("(forall ((__k Int)) (not (select {} __k)))", ss))
        }
        // MapExists: ∃k: map[k] ≠ sentinel ∧ body(k).
        // Bounded form: finite disjunction over keys [0..n).
        Pred::MapExists { map, key_var, sentinel, body, bound } => {
            let ms = enc_expr(map)?;
            let sn = enc_expr(sentinel)?;
            if let Some(b) = bound {
                if let Some(n) = try_int_lit(b) {
                    return expand_map_exists_bounded(&ms, key_var, &sn, n, body, enc_pred);
                }
            }
            Ok(format!(
                "(exists (({} Int)) (and (distinct (select {} {}) {}) {}))",
                key_var, ms, key_var, sn,
                enc_pred(body)?
            ))
        }
        // SetExists: ∃k ∈ set: body(k).
        // Bounded form: finite disjunction over elements [0..n).
        Pred::SetExists { set, elem_var, body, bound } => {
            let ss = enc_expr(set)?;
            if let Some(b) = bound {
                if let Some(n) = try_int_lit(b) {
                    return expand_set_exists_bounded(&ss, elem_var, n, body, enc_pred);
                }
            }
            Ok(format!(
                "(exists (({} Int)) (and (select {} {}) {}))",
                elem_var, ss, elem_var,
                enc_pred(body)?
            ))
        },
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
pub(crate) fn subst_pred_var(p: &Pred, var: &str, val: i64) -> Pred {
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
        Pred::MapHasKey { map, key, sentinel, bound: bd } => Pred::MapHasKey {
            map:      Box::new(subst_expr_var(map, var, val)),
            key:      Box::new(subst_expr_var(key, var, val)),
            sentinel: Box::new(subst_expr_var(sentinel, var, val)),
            bound:    bd.as_ref().map(|b| Box::new(subst_expr_var(b, var, val))),
        },
        Pred::SetContains { set, elem } => Pred::SetContains {
            set:  Box::new(subst_expr_var(set, var, val)),
            elem: Box::new(subst_expr_var(elem, var, val)),
        },
        Pred::SetSubset { sub, sup, bound: bd } => Pred::SetSubset {
            sub: Box::new(subst_expr_var(sub, var, val)),
            sup: Box::new(subst_expr_var(sup, var, val)),
            bound: bd.as_ref().map(|b| Box::new(subst_expr_var(b, var, val))),
        },
        Pred::MapEmpty { map, sentinel, bound: bd } => Pred::MapEmpty {
            map:      Box::new(subst_expr_var(map, var, val)),
            sentinel: Box::new(subst_expr_var(sentinel, var, val)),
            bound: bd.as_ref().map(|b| Box::new(subst_expr_var(b, var, val))),
        },
        Pred::MapForAll { map, key_var: kv, sentinel, body, bound: bd } => Pred::MapForAll {
            map:      Box::new(subst_expr_var(map, var, val)),
            key_var:  kv.clone(),
            sentinel: Box::new(subst_expr_var(sentinel, var, val)),
            body:     Box::new(subst_pred_var(body, var, val)),
            bound: bd.as_ref().map(|b| Box::new(subst_expr_var(b, var, val))),
        },
        Pred::SetEmpty { set, bound: bd } => Pred::SetEmpty {
            set: Box::new(subst_expr_var(set, var, val)),
            bound: bd.as_ref().map(|b| Box::new(subst_expr_var(b, var, val))),
        },
        Pred::MapExists { map, key_var: kv, sentinel, body, bound: bd } => Pred::MapExists {
            map:      Box::new(subst_expr_var(map, var, val)),
            key_var:  kv.clone(),
            sentinel: Box::new(subst_expr_var(sentinel, var, val)),
            body:     Box::new(subst_pred_var(body, var, val)),
            bound: bd.as_ref().map(|b| Box::new(subst_expr_var(b, var, val))),
        },
        Pred::SetExists { set, elem_var: ev, body, bound: bd } => Pred::SetExists {
            set:      Box::new(subst_expr_var(set, var, val)),
            elem_var: ev.clone(),
            body:     Box::new(subst_pred_var(body, var, val)),
            bound: bd.as_ref().map(|b| Box::new(subst_expr_var(b, var, val))),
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
        Expr::IntDiv(a, b) => Expr::IntDiv(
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
        Expr::MapDelete { map: m, key: k, sentinel: s } => Expr::MapDelete {
            map:      Box::new(subst_expr_var(m, var, val)),
            key:      Box::new(subst_expr_var(k, var, val)),
            sentinel: Box::new(subst_expr_var(s, var, val)),
        },
        Expr::SetRemove { set: st, elem: el } => Expr::SetRemove {
            set:  Box::new(subst_expr_var(st, var, val)),
            elem: Box::new(subst_expr_var(el, var, val)),
        },
        Expr::EnumVal { .. } => e.clone(),
        Expr::FieldGet { rec, field } => Expr::FieldGet {
            rec: Box::new(subst_expr_var(rec, var, val)),
            field: field.clone(),
        },
        Expr::StrAt { s, i } => Expr::StrAt {
            s: Box::new(subst_expr_var(s, var, val)),
            i: Box::new(subst_expr_var(i, var, val)),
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
        Expr::BigLit(s)     => Ok(s.clone()),
        Expr::FloatLit(v)   => Ok(if v.fract() == 0.0 { format!("{:.1}", v) } else { format!("{v}") }),
        Expr::BoolLit(b)    => Ok(if *b { "true".into() } else { "false".into() }),
        Expr::StrLit(s)     => Ok(format!("\"{}\"", s.replace('\\', "\\\\").replace('"', "\\\""))),
        Expr::Add(a, b)     => Ok(format!("(+ {} {})",   enc_expr(a)?, enc_expr(b)?)),
        Expr::Sub(a, b)     => Ok(format!("(- {} {})",   enc_expr(a)?, enc_expr(b)?)),
        Expr::Mul(a, b)     => Ok(format!("(* {} {})",   enc_expr(a)?, enc_expr(b)?)),
        Expr::Div(a, b)     => Ok(format!("(/ {} {})",   enc_expr(a)?, enc_expr(b)?)),
        Expr::IntDiv(a, b)  => Ok(format!("(div {} {})", enc_expr(a)?, enc_expr(b)?)),
        Expr::Mod(a, b)     => Ok(format!("(mod {} {})", enc_expr(a)?, enc_expr(b)?)),
        Expr::Neg(a)        => Ok(format!("(- {})", enc_expr(a)?)),
        Expr::Abs(a) => {
            let inner = enc_expr(a)?;
            // Sort-agnostic: works for both Int and Real
            Ok(format!("(ite (>= {inner} 0) {inner} (- {inner}))"))
        }
        Expr::Floor(a) => {
            let inner = enc_expr(a)?;
            Ok(z3_floor(&inner))
        }
        Expr::Ceil(a) => {
            let inner = enc_expr(a)?;
            Ok(z3_ceil(&inner))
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
        Expr::MapDelete { map: m, key: k, sentinel: s } => Ok(format!(
            "(store {} {} {})", enc_expr(m)?, enc_expr(k)?, enc_expr(s)?
        )),
        Expr::SetRemove { set: st, elem: el } => Ok(format!(
            "(store {} {} false)", enc_expr(st)?, enc_expr(el)?
        )),
        // --- Enum and Struct expressions ---
        Expr::EnumVal { ty, variant } => Ok(format!("{ty}_{variant}")),
        Expr::FieldGet { rec, field } => match rec.as_ref() {
            Expr::Var(n)       => Ok(format!("{n}__{field}")),
            Expr::PrimedVar(n) => Ok(format!("{n}{POST}__{field}")),
            _ => Err(anyhow!("FieldGet is only supported on Var or PrimedVar")),
        },
        // --- Char expressions ---
        Expr::CharLit(c) => {
            let escaped = match c {
                '"'  => "\\\"".to_string(),
                '\\' => "\\\\".to_string(),
                _    => c.to_string(),
            };
            Ok(format!("\"{}\"", escaped))
        }
        Expr::StrAt { s, i } => Ok(format!("(str.at {} {})", enc_expr(s)?, enc_expr(i)?)),
    }
}

/// Correct floor for all reals (including negative): largest integer ≤ inner.
/// Uses a Z3 let-binding to avoid duplicating the inner expression:
///   let fi = to_real(to_int(x)); ite(x >= fi, fi, fi - 1.0)
/// For non-negative x, to_int truncates toward zero which is correct (truncation == floor).
/// For negative non-integer x, to_int gives the ceiling (e.g. to_int(-0.5) = 0),
/// so we subtract 1 to get the true floor.
pub(crate) fn z3_floor(inner: &str) -> String {
    format!(
        "(let ((__fi (to_real (to_int {inner})))) (ite (>= {inner} __fi) __fi (- __fi 1.0)))"
    )
}

/// Correct ceil for all reals (including negative): smallest integer ≥ inner.
/// Implemented as -floor(-inner).
pub(crate) fn z3_ceil(inner: &str) -> String {
    let neg = format!("(- 0.0 {inner})");
    let floor_neg = format!(
        "(let ((__fi (to_real (to_int {neg})))) (ite (>= {neg} __fi) __fi (- __fi 1.0)))"
    );
    format!("(- 0.0 {floor_neg})")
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
        Pred::MapHasKey { map, key, sentinel, bound } => {
            let ms = enc_expr_pfx(map, pfx)?;
            let ks = enc_expr_pfx(key, pfx)?;
            let sn = enc_expr_pfx(sentinel, pfx)?;
            if let Some(b) = bound {
                if let Some(n) = try_int_lit(b) {
                    return Ok(expand_map_haskey_bounded(&ms, &ks, &sn, n));
                }
            }
            Ok(format!("(distinct (select {} {}) {})", ms, ks, sn))
        }
        Pred::SetContains { set, elem } => Ok(format!(
            "(select {} {})", enc_expr_pfx(set, pfx)?, enc_expr_pfx(elem, pfx)?
        )),
        Pred::SetSubset { sub, sup, bound } => {
            let ss = enc_expr_pfx(sub, pfx)?;
            let sp = enc_expr_pfx(sup, pfx)?;
            if let Some(b) = bound {
                if let Some(n) = try_int_lit(b) {
                    return Ok(expand_set_subset_bounded(&ss, &sp, n));
                }
            }
            Ok(format!("(forall ((__k Int)) (=> (select {} __k) (select {} __k)))", ss, sp))
        }
        Pred::MapEmpty { map, sentinel, bound } => {
            let ms = enc_expr_pfx(map, pfx)?;
            let sn = enc_expr_pfx(sentinel, pfx)?;
            if let Some(b) = bound {
                if let Some(n) = try_int_lit(b) {
                    return Ok(expand_map_empty_bounded(&ms, &sn, n));
                }
            }
            Ok(format!("(forall ((__k Int)) (= (select {} __k) {}))", ms, sn))
        }
        Pred::MapForAll { map, key_var, sentinel, body, bound } => {
            let ms = enc_expr_pfx(map, pfx)?;
            let sn = enc_expr_pfx(sentinel, pfx)?;
            if let Some(b) = bound {
                if let Some(n) = try_int_lit(b) {
                    return expand_map_forall_bounded(&ms, key_var, &sn, n, body,
                        |p| enc_pred_pfx(p, pfx));
                }
            }
            Ok(format!(
                "(forall (({} Int)) (=> (distinct (select {} {}) {}) {}))",
                key_var, ms, key_var, sn, enc_pred_pfx(body, pfx)?
            ))
        }
        Pred::SetEmpty { set, bound } => {
            let ss = enc_expr_pfx(set, pfx)?;
            if let Some(b) = bound {
                if let Some(n) = try_int_lit(b) {
                    return Ok(expand_set_empty_bounded(&ss, n));
                }
            }
            Ok(format!("(forall ((__k Int)) (not (select {} __k)))", ss))
        }
        Pred::MapExists { map, key_var, sentinel, body, bound } => {
            let ms = enc_expr_pfx(map, pfx)?;
            let sn = enc_expr_pfx(sentinel, pfx)?;
            if let Some(b) = bound {
                if let Some(n) = try_int_lit(b) {
                    return expand_map_exists_bounded(&ms, key_var, &sn, n, body,
                        |p| enc_pred_pfx(p, pfx));
                }
            }
            Ok(format!(
                "(exists (({} Int)) (and (distinct (select {} {}) {}) {}))",
                key_var, ms, key_var, sn, enc_pred_pfx(body, pfx)?
            ))
        }
        Pred::SetExists { set, elem_var, body, bound } => {
            let ss = enc_expr_pfx(set, pfx)?;
            if let Some(b) = bound {
                if let Some(n) = try_int_lit(b) {
                    return expand_set_exists_bounded(&ss, elem_var, n, body,
                        |p| enc_pred_pfx(p, pfx));
                }
            }
            Ok(format!(
                "(exists (({} Int)) (and (select {} {}) {}))",
                elem_var, ss, elem_var, enc_pred_pfx(body, pfx)?
            ))
        }
    }
}

fn enc_expr_pfx(e: &Expr, pfx: &str) -> Result<String> {
    match e {
        Expr::Var(n)        => Ok(format!("{pfx}_in_{n}")),
        Expr::PrimedVar(n)  => Ok(format!("{pfx}_out_{n}")),
        Expr::IntLit(v)     => Ok(v.to_string()),
        Expr::BigLit(s)     => Ok(s.clone()),
        Expr::FloatLit(v)   => Ok(if v.fract() == 0.0 { format!("{:.1}", v) } else { format!("{v}") }),
        Expr::BoolLit(b)    => Ok(if *b { "true".into() } else { "false".into() }),
        Expr::StrLit(s)     => Ok(format!("\"{}\"", s.replace('\\', "\\\\").replace('"', "\\\""))),
        Expr::Add(a, b)     => Ok(format!("(+ {} {})",   enc_expr_pfx(a, pfx)?, enc_expr_pfx(b, pfx)?)),
        Expr::Sub(a, b)     => Ok(format!("(- {} {})",   enc_expr_pfx(a, pfx)?, enc_expr_pfx(b, pfx)?)),
        Expr::Mul(a, b)     => Ok(format!("(* {} {})",   enc_expr_pfx(a, pfx)?, enc_expr_pfx(b, pfx)?)),
        Expr::Div(a, b)     => Ok(format!("(/ {} {})", enc_expr_pfx(a, pfx)?, enc_expr_pfx(b, pfx)?)),
        Expr::IntDiv(a, b)  => Ok(format!("(div {} {})", enc_expr_pfx(a, pfx)?, enc_expr_pfx(b, pfx)?)),
        Expr::Mod(a, b)     => Ok(format!("(mod {} {})", enc_expr_pfx(a, pfx)?, enc_expr_pfx(b, pfx)?)),
        Expr::Neg(a)        => Ok(format!("(- {})", enc_expr_pfx(a, pfx)?)),
        // --- Float/Real operations (Real-sorted expressions only) ---
        Expr::Abs(a) => {
            let inner = enc_expr_pfx(a, pfx)?;
            Ok(format!("(ite (>= {inner} 0) {inner} (- {inner}))"))
        }
        Expr::Floor(a) => {
            let inner = enc_expr_pfx(a, pfx)?;
            Ok(z3_floor(&inner))
        }
        Expr::Ceil(a) => {
            let inner = enc_expr_pfx(a, pfx)?;
            Ok(z3_ceil(&inner))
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
        Expr::MapDelete { map: m, key: k, sentinel: s } => Ok(format!(
            "(store {} {} {})", enc_expr_pfx(m, pfx)?, enc_expr_pfx(k, pfx)?, enc_expr_pfx(s, pfx)?
        )),
        Expr::SetRemove { set: st, elem: el } => Ok(format!(
            "(store {} {} false)", enc_expr_pfx(st, pfx)?, enc_expr_pfx(el, pfx)?
        )),
        // --- Enum and Struct expressions ---
        Expr::EnumVal { ty, variant } => Ok(format!("{ty}_{variant}")),
        Expr::FieldGet { rec, field } => match rec.as_ref() {
            Expr::Var(n)       => Ok(format!("{pfx}_in_{n}__{field}")),
            Expr::PrimedVar(n) => Ok(format!("{pfx}_out_{n}__{field}")),
            _ => Err(anyhow!("FieldGet is only supported on Var or PrimedVar in protocol encoding")),
        },
        // --- Char expressions ---
        Expr::CharLit(c) => {
            let escaped = match c {
                '"'  => "\\\"".to_string(),
                '\\' => "\\\\".to_string(),
                _    => c.to_string(),
            };
            Ok(format!("\"{}\"", escaped))
        }
        Expr::StrAt { s, i } => Ok(format!("(str.at {} {})", enc_expr_pfx(s, pfx)?, enc_expr_pfx(i, pfx)?)),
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
    /// C3: counterexample after minimisation pass (values simplified toward 0).
    MinimisedCounterexample(Vec<String>),
    Unknown(String),
    /// Precondition is unsatisfiable: no input can trigger the spec.
    /// Returned by the C5 vacuity check inside check_design.
    VacuousPre,
    /// v0.6.0: H1/H2 healthiness violation found in a Design with ok_observable=true.
    /// H1 — ¬ok ⊢ ¬ok' (non-started ⇒ no normal termination).
    /// H2 — ok ∧ pre ⊢ ok' (Total designs must always terminate normally given pre).
    /// In practice the check surfaces potential abort paths: divide-by-zero or
    /// similar runtime exceptions that can fire under the stated precondition.
    HealthinessViolation(Vec<String>),
}

#[derive(Debug)]
pub struct RefinementResult {
    pub impl_name: String,
    pub spec_name: String,
    pub pre_holds: bool,
    pub post_holds: bool,
    pub safety_holds: bool,
    pub invariants_hold: bool,
    /// v0.6.0: Some(bool) when both designs have ok_observable=true and the
    /// unified single-query check ran; None otherwise (legacy three-query path).
    pub unified_holds: Option<bool>,
    /// v0.6.0: H2 abort-path notes from the implementation's postcondition.
    /// Non-empty means the refinement introduced potential abort paths.
    pub healthiness_notes: Vec<String>,
}

impl RefinementResult {
    pub fn is_valid(&self) -> bool {
        // unified_holds supplements (never overrides) the sub-checks.
        // All five conditions must hold: unified query + all four obligations.
        let sub = self.pre_holds && self.post_holds && self.safety_holds
            && self.invariants_hold && self.healthiness_notes.is_empty();
        match self.unified_holds {
            Some(u) => u && sub,
            None    => sub,
        }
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

// ---------------------------------------------------------------------------
// A3 — Nondeterministic safety check
// ---------------------------------------------------------------------------

/// Parse a raw Z3 `(define-fun name () Sort value)` block and extract the
/// string representation of the value for the given SMT symbol.
fn extract_model_value(model_out: &str, smt_name: &str) -> Option<String> {
    let flat = model_out.replace('\n', " ");
    for chunk in flat.split("(define-fun").skip(1) {
        let toks: Vec<&str> = chunk.split_whitespace().collect();
        if toks.is_empty() { continue; }
        if toks[0] != smt_name { continue; }
        // skip "()" and sort token; value follows
        // format: name () Sort value … )
        let sort_pos = toks.iter().position(|t| {
            matches!(*t, "Int" | "Bool" | "String" | "Real")
        })?;
        let val_parts = &toks[sort_pos + 1..];
        if val_parts.is_empty() { return None; }
        let mut v = val_parts.join(" ");
        while v.trim_end().ends_with(')') {
            v = v.trim_end().to_string();
            v.pop();
            v = v.trim_end().to_string();
        }
        return Some(v.trim().to_string());
    }
    None
}

/// Canonical SMT-LIB2 literal for a model value string, so it can safely be
/// re-embedded in a later assertion: "-5" / "(- 5" → "(- 5)", "5" → "5",
/// string literals pass through, and any parenthesis imbalance left by model
/// parsing is repaired.
fn smt_value_literal(raw: &str) -> String {
    let v = raw.trim();
    if v.is_empty() { return "0".into(); }
    if let Ok(i) = v.parse::<i64>() {
        return if i < 0 { format!("(- {})", -i) } else { i.to_string() };
    }
    if v.starts_with("(-") && v.ends_with(')')
        && v.matches('(').count() == v.matches(')').count() {
        return v.to_string();
    }
    if v.starts_with('"') { return v.to_string(); }
    let mut out = String::new();
    let mut bal: i32 = 0;
    for c in v.chars() {
        out.push(c);
        bal += match c { '(' => 1, ')' => -1, _ => 0 };
    }
    while bal > 0 { out.push(')'); bal -= 1; }
    out
}

/// Human-readable rendering of a raw model value ("(- 5)" → "-5").
fn display_value(raw: &str) -> String {
    let v = raw.trim();
    if v.starts_with("(- ") && v.ends_with(')') {
        format!("-{}", v[3..v.len() - 1].trim())
    } else {
        v.to_string()
    }
}

/// A3 — Demonic nondet safety: for each variable in `d.nondet`, enumerate up
/// to 3 alternative primed-output values that satisfy `pre ∧ post` and check
/// whether any of them violates an invariant.  Returns human-readable violation
/// strings that flow into the Counterexample detail list.
///
/// The standard `check_design` SAT query already covers the full nondet output
/// space (it asserts ¬invs unconditionally), so this function is a secondary
/// diagnostic pass that runs ONLY when the standard query returned UNSAT (the
/// design appears valid).  It surfaces cases where alternative nondet outputs
/// violate invariants, providing targeted "nondet output 'x' may also be Y"
/// messages.
fn check_nondet_safety(
    z3: &str,
    d: &Design,
    all_invariants: &[Pred],
) -> Result<Vec<String>> {
    let checker = SmtChecker { z3: z3.to_string() };
    let vars = design_closure_vars(d);
    let mut violations: Vec<String> = vec![];

    // Shared prologue: enum/struct declarations + typed variable declarations.
    let mut decls = String::new();
    decls.push_str(&enum_decls(&d.enums));
    declare_typed(&mut decls, &vars, &d.structs)?;

    // Shared assertion prelude: pre ∧ post.
    let mut prelude = String::new();
    prelude.push_str(&format!("(assert {})\n", enc_pred(&d.pre)?));
    prelude.push_str(&format!("(assert {})\n", enc_pred(&d.post)?));

    // Disjunction of negated invariants (violation condition).
    let viol_disj: String = {
        let parts: Result<Vec<String>> = all_invariants.iter()
            .map(|inv| Ok(format!("(not {})", enc_pred(inv)?)))
            .collect();
        format!("(or {})", parts?.join(" "))
    };

    for nd_var in &d.nondet {
        let smt_name = format!("{}{}", nd_var, POST);

        // --- Step 1: base model for pre ∧ post, to seed the widening loop ---
        let mut base = decls.clone();
        base.push_str(&prelude);
        base.push_str("(check-sat)\n");
        let base_out = checker.run(&base)?;
        if first_status(&base_out) != Some("sat") {
            continue; // no reachable output at all; nothing to widen
        }
        base.push_str("(get-model)\n");
        let base_model_out = checker.run(&base)?;
        let Some(v0_raw) = extract_model_value(&base_model_out, &smt_name) else { continue };

        // --- Steps 2-4: up to 3 widening rounds per nondet variable ---
        let mut excluded: Vec<String> = vec![smt_value_literal(&v0_raw)];
        for _round in 0..3usize {
            let v_prev = excluded.last().cloned().unwrap_or_else(|| "0".into());

            // Query: pre ∧ post ∧ (smt_name ≠ v_prev) ∧ ¬invs
            let mut probe = decls.clone();
            probe.push_str(&prelude);
            probe.push_str(&format!(
                "(assert (distinct {} {}))\n", smt_name, v_prev
            ));
            probe.push_str(&format!("(assert {})\n", viol_disj));
            probe.push_str("(check-sat)\n");
            let probe_out = checker.run(&probe)?;
            if first_status(&probe_out) != Some("sat") {
                break; // nondet space exhausted within the bound → safe
            }
            probe.push_str("(get-model)\n");
            let probe_model_out = checker.run(&probe)?;
            let v_new_raw = extract_model_value(&probe_model_out, &smt_name)
                .unwrap_or_default();
            if v_new_raw.trim().is_empty() { break; }
            let v_new = smt_value_literal(&v_new_raw);

            // Identify the first invariant this output violates by pinning
            // smt_name = v_new and re-testing each invariant separately.
            let mut violated_inv: Option<usize> = None;
            for (k, inv) in all_invariants.iter().enumerate() {
                let mut s = decls.clone();
                s.push_str(&prelude);
                s.push_str(&format!("(assert (= {} {}))\n", smt_name, v_new));
                s.push_str(&format!("(assert (not {}))\n", enc_pred(inv)?));
                s.push_str("(check-sat)\n");
                if let Ok(o) = checker.run(&s) {
                    if first_status(&o) == Some("sat") {
                        violated_inv = Some(k + 1);
                        break;
                    }
                }
            }

            let inv_msg = match violated_inv {
                Some(k) => format!(", which violates invariant #{k}"),
                None    => String::new(),
            };
            violations.push(format!(
                "nondet output '{}' may also be {}{}",
                nd_var, display_value(&v_new_raw), inv_msg
            ));
            excluded.push(v_new);
        }
    }

    Ok(violations)
}

// ---------------------------------------------------------------------------
// Probabilistic Design verification
// ---------------------------------------------------------------------------

/// Result of probabilistic design verification.
#[derive(Debug)]
pub struct ProbCheckResult {
    pub name: String,
    pub certain_passed: bool,
    pub probable_passed: bool,
    /// True when the threshold is in (0, 1): pGCL semantics not yet
    /// implemented (D11 / roadmap P5-1). Callers must exit 3 (UNSUPPORTED).
    pub unsupported: bool,
    pub threshold: f64,
    pub outcomes: u32,
    pub details: Vec<String>,
}

impl ProbCheckResult {
    pub fn passed(&self) -> bool { !self.unsupported && self.certain_passed && self.probable_passed }
}



/// Result of the heuristic completeness analysis of a Design.
#[derive(Debug)]
pub struct CompletenessResult {
    /// Pre-condition clauses that appear removable (spec stays satisfiable without them).
    pub pre_warnings: Vec<String>,
    /// Post-condition weakness signals.
    pub post_warnings: Vec<String>,
    /// True when post == Pred::True (trivially unconstrained output).
    pub post_is_trivial: bool,
}

/// Declare vars from a Design and check SAT of `extra_pred` alone.
fn sat_check_design(z3: &str, design: &Design, extra_pred: &Pred) -> Result<bool> {
    let checker = SmtChecker { z3: z3.to_string() };
    let vars = design_closure_vars(design);
    let mut script = String::new();
    script.push_str(&enum_decls(&design.enums));
    declare_typed(&mut script, &vars, &design.structs)?;
    script.push_str(&format!("(assert {})\n(check-sat)\n", enc_pred(extra_pred)?));
    let out = checker.run(&script)?;
    Ok(first_status(&out) == Some("sat"))
}

/// Heuristic completeness analysis of a Design spec.
///
/// a) Trivial post: post == Pred::True → output is completely unconstrained.
/// b) Pre-strength: for each And-clause P_i, if (pre_without_P_i ∧ post) is SAT,
///    P_i may be an unnecessary restriction.
/// c) Post-invariant gap: if (pre ∧ post ∧ NOT(inv)) is SAT, post does not
///    imply the invariants — some invariant can be violated despite pre and post.
pub fn check_completeness(z3: &str, design: &Design) -> Result<CompletenessResult> {
    let mut result = CompletenessResult {
        pre_warnings: vec![],
        post_warnings: vec![],
        post_is_trivial: false,
    };

    // a) Trivial postcondition
    if matches!(design.post, Pred::True) {
        result.post_is_trivial = true;
        result.post_warnings.push(
            "Postcondition is True — no output constraint".into(),
        );
    }

    // b) Pre-strength: only for And-structured pre with 2+ clauses
    if let Pred::And(clauses) = &design.pre {
        if clauses.len() >= 2 {
            for i in 0..clauses.len() {
                let minus_i: Vec<Pred> = clauses.iter().enumerate()
                    .filter(|(j, _)| *j != i)
                    .map(|(_, p)| p.clone())
                    .collect();
                let pre_minus = if minus_i.len() == 1 {
                    minus_i.into_iter().next().unwrap()
                } else {
                    Pred::And(minus_i)
                };
                let check = Pred::And(vec![pre_minus, design.post.clone()]);
                if sat_check_design(z3, design, &check)? {
                    result.pre_warnings.push(format!(
                        "Clause #{} of precondition may be removable: spec is satisfiable without it",
                        i + 1
                    ));
                }
            }
        }
    }

    // c) Post-invariant gap: SAT of (pre ∧ post ∧ NOT(all_invariants))
    if !design.invariants.is_empty() {
        let inv_conj = Pred::And(design.invariants.clone());
        let check = Pred::And(vec![
            design.pre.clone(),
            design.post.clone(),
            Pred::Not(Box::new(inv_conj)),
        ]);
        if sat_check_design(z3, design, &check)? {
            result.post_warnings.push(
                "Post+pre does not imply invariants — counterexample exists where post holds but invariant fails".into(),
            );
        }
    }

    Ok(result)
}

// ---------------------------------------------------------------------------
// C3 — Counterexample minimisation
// ---------------------------------------------------------------------------

/// Parse a witness display line "name = int_value" into (display_name, smt_name, value).
/// Returns None for non-integer values or malformed lines.
fn parse_witness_int(line: &str) -> Option<(String, String, i64)> {
    let (name_part, val_part) = line.split_once(" = ")?;
    let val: i64 = val_part.trim().parse().ok()?;
    let display = name_part.trim().to_string();
    // Reverse the display-name transform: "x'" → "x_post", "x" → "x"
    let smt = if display.ends_with('\'') {
        format!("{}{}", &display[..display.len() - 1], POST)
    } else {
        display.clone()
    };
    Some((display, smt, val))
}

/// Returns true if the design violation (pre ∧ post ∧ ¬invs) is still SAT
/// when every (smt_name, value) pair is additionally asserted as an equality.
fn still_violates(
    z3: &str,
    design: &Design,
    all_invariants: &[Pred],
    partial_assign: &[(String, i64)],
) -> Result<bool> {
    let vars = design_closure_vars(design);
    let mut script = String::new();
    script.push_str(&enum_decls(&design.enums));
    declare_typed(&mut script, &vars, &design.structs)?;
    script.push_str(&format!("(assert {})\n", enc_pred(&design.pre)?));
    script.push_str(&format!("(assert {})\n", enc_pred(&design.post)?));
    if !all_invariants.is_empty() {
        let viol: Result<Vec<String>> = all_invariants.iter()
            .map(|inv| Ok(format!("(not {})", enc_pred(inv)?)))
            .collect();
        script.push_str(&format!("(assert (or {}))\n", viol?.join(" ")));
    }
    for (smt_name, val) in partial_assign {
        let val_smt = if *val < 0 {
            format!("(- {})", -val)
        } else {
            format!("{}", val)
        };
        script.push_str(&format!("(assert (= {} {}))\n", smt_name, val_smt));
    }
    script.push_str("(check-sat)\n");
    let checker = SmtChecker { z3: z3.to_string() };
    let out = checker.run(&script)?;
    Ok(first_status(&out) == Some("sat"))
}

/// C3 — Binary-search each integer witness variable toward 0 while the design
/// violation still holds.  Returns (minimised_witness, was_minimised).
///
/// For each integer variable with value V:
///   V > 0 → binary-search the smallest x ∈ [0, V] that still triggers the check.
///   V < 0 → binary-search the largest  x ∈ [V, 0] (closest to 0) that still triggers.
///   V = 0 → already minimal; skip.
///
/// Each variable is minimised in turn, holding all previously-minimised values fixed.
pub(crate) fn minimise_counterexample(
    z3: &str,
    design: &Design,
    all_invariants: &[Pred],
    witness: Vec<String>,
) -> Result<(Vec<String>, bool)> {
    struct Entry {
        original: String,
        display:  String,
        smt:      String,
        current:  i64,
        is_int:   bool,
    }

    let mut entries: Vec<Entry> = witness.into_iter().map(|line| {
        if let Some((display, smt, val)) = parse_witness_int(&line) {
            Entry { original: line, display, smt, current: val, is_int: true }
        } else {
            Entry { original: line.clone(), display: line, smt: String::new(), current: 0, is_int: false }
        }
    }).collect();

    let mut changed = false;

    for i in 0..entries.len() {
        if !entries[i].is_int { continue; }
        let val = entries[i].current;
        if val == 0 { continue; }

        let minimised_val = if val > 0 {
            // Find smallest x in [0, val] that still violates.
            let (mut lo, mut hi) = (0i64, val);
            while lo < hi {
                let mid = (lo + hi) / 2;
                let assign: Vec<(String, i64)> = entries.iter().enumerate()
                    .filter(|(_, e)| e.is_int)
                    .map(|(j, e)| (e.smt.clone(), if j == i { mid } else { e.current }))
                    .collect();
                if still_violates(z3, design, all_invariants, &assign).unwrap_or(false) {
                    hi = mid;
                } else {
                    lo = mid + 1;
                }
            }
            lo
        } else {
            // val < 0: find largest (closest to 0) x in [val, 0] that still violates.
            let (mut lo, mut hi) = (val, 0i64);
            while lo < hi {
                // Round mid up to avoid infinite loop when hi - lo == 1.
                let mid = lo + (hi - lo + 1) / 2;
                let assign: Vec<(String, i64)> = entries.iter().enumerate()
                    .filter(|(_, e)| e.is_int)
                    .map(|(j, e)| (e.smt.clone(), if j == i { mid } else { e.current }))
                    .collect();
                if still_violates(z3, design, all_invariants, &assign).unwrap_or(false) {
                    lo = mid;
                } else {
                    hi = mid - 1;
                }
            }
            lo
        };

        if minimised_val != val {
            changed = true;
            entries[i].current = minimised_val;
        }
    }

    let new_witness = entries.iter().map(|e| {
        if e.is_int {
            format!("{} = {}", e.display, e.current)
        } else {
            e.original.clone()
        }
    }).collect();

    Ok((new_witness, changed))
}

// ---------------------------------------------------------------------------
// Probabilistic Design checker (legacy — fields renamed, kept for enc_pred_subst helpers)
// ---------------------------------------------------------------------------



/// Encode a predicate substituting variable names via closures.
/// suffix_in maps pre-state var names; suffix_out maps post-state (primed) var names.
fn enc_pred_subst<F, G>(pred: &Pred, suffix_in: &F, suffix_out: &G) -> Result<String>
where
    F: Fn(&str) -> String,
    G: Fn(&str) -> String,
{
    // We re-use enc_pred but first perform a textual rewrite on the encoded
    // SMT string.  This is safe because variable names in SMT-LIB2 identifiers
    // are simple alphanumeric strings without spaces.
    let raw = enc_pred(pred)?;
    // Replace primed vars first (longer names), then unprimed.
    // Primed vars in enc_pred appear as "<name>_post".
    let mut result = raw;

    // Collect all variable names mentioned in the pred
    let mut var_names: Vec<String> = Vec::new();
    collect_pred_vars(pred, &mut var_names);
    var_names.sort();
    var_names.dedup();

    // Replace primed occurrences: "<name>_post" → suffix_out(name)
    for nm in &var_names {
        let old = format!("{}_post", nm);
        let new = suffix_out(nm);
        result = result.replace(&old, &new);
    }
    // Replace unprimed occurrences: " <name>" / "(<name>" / "<name>)" with guards
    // We replace word-boundary occurrences by wrapping with space heuristics.
    for nm in &var_names {
        let new = suffix_in(nm);
        // Replace in contexts like " nm " " nm)" "(nm " etc.
        result = result.replace(&format!(" {} ", nm), &format!(" {} ", new));
        result = result.replace(&format!(" {})", nm), &format!(" {})", new));
        result = result.replace(&format!("({} ", nm), &format!("({} ", new));
        result = result.replace(&format!(" {}\n", nm), &format!(" {}\n", new));
    }
    Ok(result)
}

fn collect_pred_vars(pred: &Pred, out: &mut Vec<String>) {
    match pred {
        Pred::Cmp { lhs, rhs, .. } => {
            collect_expr_vars(lhs, out);
            collect_expr_vars(rhs, out);
        }
        Pred::And(ps) | Pred::Or(ps) => ps.iter().for_each(|p| collect_pred_vars(p, out)),
        Pred::Not(p) | Pred::Implies(p, _) => collect_pred_vars(p, out),
        _ => {}
    }
}

fn collect_expr_vars(expr: &Expr, out: &mut Vec<String>) {
    match expr {
        Expr::Var(n) | Expr::PrimedVar(n) => out.push(n.clone()),
        Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b)
        | Expr::Div(a, b) | Expr::Mod(a, b) => {
            collect_expr_vars(a, out);
            collect_expr_vars(b, out);
        }
        _ => {}
    }
}

// ---------------------------------------------------------------------------
// Reactive / CSP Design checker  (v0.4.1) — delegates to smt::csp
// ---------------------------------------------------------------------------
//
// CspCheckResult is kept here for backward-compat (report/main import it
// from smt::CspCheckResult).  The full implementation lives in smt::csp.

/// Result of verifying a ReactiveDesign (CSP process, trace model).
#[derive(Debug)]
pub struct CspCheckResult {
    pub name: String,
    pub r1_ok: bool,
    pub r2_ok: bool,
    pub r3_ok: bool,
    pub consistency_ok: bool,
    pub deadlock_ok: bool,
    pub failures_ok: bool,
    pub divergence_ok: bool,
    pub violations: Vec<String>,
}

impl CspCheckResult {
    pub fn passed(&self) -> bool {
        self.r1_ok && self.r2_ok && self.r3_ok
            && self.consistency_ok && self.deadlock_ok
            && self.failures_ok && self.divergence_ok
    }

    pub fn report(&self) -> Vec<String> {
        let icon = if self.passed() { "✓" } else { "✗" };
        let mut out = vec![format!(
            "{} Reactive/CSP process `{}` (trace-failure model)",
            icon, self.name
        )];
        let chk = |ok: bool, lbl: &str| format!("  {} {}", if ok { "✓" } else { "✗" }, lbl);
        out.push(chk(self.r1_ok, "R1 healthiness (prefix closure)"));
        out.push(chk(self.r2_ok, "R2 healthiness (extension freedom)"));
        out.push(chk(self.r3_ok, "R3min healthiness (empty trace not refused)"));
        out.push(chk(self.consistency_ok, "Trace consistency (accept ∩ refuse = ∅, alphabet complete)"));
        out.push(chk(self.deadlock_ok, "Deadlock freedom"));
        out.push(chk(self.failures_ok, "Failures model (per-state refusal closure)"));
        out.push(chk(self.divergence_ok, "Divergence consistency"));
        for v in &self.violations {
            out.push(format!("    ⚠ {}", v));
        }
        out
    }
}

/// Convert from the full result in smt::csp to CspCheckResult.
impl From<csp::CspFullResult> for CspCheckResult {
    fn from(r: csp::CspFullResult) -> Self {
        CspCheckResult {
            name: r.name,
            r1_ok: r.r1_ok, r2_ok: r.r2_ok, r3_ok: r.r3_ok,
            consistency_ok: r.consistency_ok,
            deadlock_ok: r.deadlock_ok,
            failures_ok: r.failures_ok,
            divergence_ok: r.divergence_ok,
            violations: r.violations,
        }
    }
}

/// Verify a ReactiveDesign — full 7-obligation pipeline.
pub fn check_reactive(rd: &crate::ir::ReactiveDesign) -> anyhow::Result<CspCheckResult> {
    csp::check_reactive_full(rd).map(CspCheckResult::from)
}

/// Refinement result re-exported for use in report/main.
pub use csp::CspRefineResult;

/// Verify Q ⊑_T P (trace-inclusion refinement).
pub fn check_csp_refine(
    spec: &crate::ir::ReactiveDesign,
    imp:  &crate::ir::ReactiveDesign,
) -> anyhow::Result<CspRefineResult> {
    csp::check_csp_refine(spec, imp)
}

/// Expand a CspProcessSpec and verify it.
pub fn check_proc_spec(ps: &crate::ir::CspProcessSpec) -> anyhow::Result<CspCheckResult> {
    csp::check_proc_spec(ps).map(CspCheckResult::from)
}

/// Expand two CspProcessSpecs and check refinement.
pub fn check_proc_spec_refine(
    spec: &crate::ir::CspProcessSpec,
    imp:  &crate::ir::CspProcessSpec,
) -> anyhow::Result<CspRefineResult> {
    csp::check_proc_spec_refine(spec, imp)
}
// Reactive / CSP Design checker  (v0.4.0) — legacy inline version, compiled out
// in favour of smt::csp (v0.4.1).  Kept temporarily for reference.
// ---------------------------------------------------------------------------

/// Result of verifying a ReactiveDesign (CSP process, trace model).
#[cfg(any())]
#[derive(Debug)]
pub struct CspCheckResult {
    pub name: String,
    pub r1_ok: bool,
    pub r2_ok: bool,
    pub r3_ok: bool,
    pub consistency_ok: bool,   // accept ∩ refuse = ∅, every event in alphabet
    pub deadlock_ok: bool,
    pub violations: Vec<String>,
}

#[cfg(any())]
impl CspCheckResult {
    pub fn passed(&self) -> bool {
        self.r1_ok && self.r2_ok && self.r3_ok && self.consistency_ok && self.deadlock_ok
    }

    pub fn report(&self) -> Vec<String> {
        let icon = if self.passed() { "✓" } else { "✗" };
        let mut out = vec![format!(
            "{} Reactive/CSP process `{}` (trace model)",
            icon, self.name
        )];
        let chk = |ok: bool, lbl: &str| format!("  {} {}", if ok { "✓" } else { "✗" }, lbl);
        out.push(chk(self.r1_ok, "R1 healthiness (prefix closure)"));
        out.push(chk(self.r2_ok, "R2 healthiness (no improper refusal of accepted-trace extensions)"));
        out.push(chk(self.r3_ok, "R3min healthiness (empty trace not refused)"));
        out.push(chk(self.consistency_ok, "Trace consistency (accept ∩ refuse = ∅, alphabet complete)"));
        out.push(chk(self.deadlock_ok, "Deadlock freedom"));
        for v in &self.violations {
            out.push(format!("    ⚠ {}", v));
        }
        out
    }
}

/// Verify a `ReactiveDesign` against the UTP trace-model healthiness conditions.
///
/// # Checks performed
///
/// 1. **R1** — prefix closure: for every accepted trace `t` and every proper
///    prefix `p` of `t`, `p` is not in the refuse set.
/// 2. **R2** — extension freedom: for every accepted trace `t` and every event
///    `e` in the alphabet, the extension `t ++ [e]` is not simultaneously
///    refused AND listed as not-accepted when the refused set is exhaustive.
///    (Relaxed: we only check that accepted traces are not direct prefixes of
///    refused traces unless `deadlock_free` is also set.)
/// 3. **R3min** — the empty trace is not in the refuse set.
/// 4. **Consistency** — no trace appears in both accept and refuse; every
///    event name in accept/refuse traces exists in the alphabet.
/// 5. **Deadlock freedom** (iff `deadlock_free` is set) — for every accepted
///    trace `t` with `|t| < trace_bound`, there exists at least one event `e`
///    such that `t ++ [e]` is not in refuse.
#[cfg(any())]
pub fn check_reactive(rd: &crate::ir::ReactiveDesign) -> anyhow::Result<CspCheckResult> {
    let mut result = CspCheckResult {
        name: rd.name.clone(),
        r1_ok: true,
        r2_ok: true,
        r3_ok: true,
        consistency_ok: true,
        deadlock_ok: true,
        violations: Vec::new(),
    };

    // Index alphabet for fast lookup
    let alphabet_set: std::collections::HashSet<&str> =
        rd.alphabet.iter().map(|e| e.name.as_str()).collect();
    let refuse_set: std::collections::HashSet<&Vec<String>> =
        rd.refuse.iter().collect();
    let accept_set: std::collections::HashSet<&Vec<String>> =
        rd.accept.iter().collect();

    // ── Check R3min ──────────────────────────────────────────────────────────
    if refuse_set.contains(&vec![] as &Vec<String>) {
        result.r3_ok = false;
        result.violations.push("R3min: empty trace [] is in refuse set".into());
    }

    // ── Check event names in traces ──────────────────────────────────────────
    let check_events = |trace: &Vec<String>, tag: &str, violations: &mut Vec<String>, ok: &mut bool| {
        for ev in trace {
            if !alphabet_set.contains(ev.as_str()) {
                *ok = false;
                violations.push(format!("Consistency: unknown event '{}' in {} trace {:?}",
                    ev, tag, trace));
            }
        }
    };
    for t in &rd.accept {
        check_events(t, "accept", &mut result.violations, &mut result.consistency_ok);
    }
    for t in &rd.refuse {
        check_events(t, "refuse", &mut result.violations, &mut result.consistency_ok);
    }

    // ── Check accept ∩ refuse = ∅ ────────────────────────────────────────────
    for t in &rd.accept {
        if refuse_set.contains(t) {
            result.consistency_ok = false;
            result.violations.push(format!(
                "Consistency: trace {:?} is in both accept and refuse", t
            ));
        }
    }

    // ── Check R1 (prefix closure) ────────────────────────────────────────────
    // Every accepted trace must keep all of its prefixes accepted, and those
    // prefixes must not be refused. The empty trace is required whenever the
    // process accepts anything.
    if !rd.accept.is_empty() && !accept_set.contains(&Vec::new()) {
        result.r1_ok = false;
        result.violations.push("R1: empty trace [] is missing from the accept set".into());
    }
    'r1: for trace in &rd.accept {
        for prefix_len in 0..trace.len() {
            let prefix: Vec<String> = trace[..prefix_len].to_vec();
            if !accept_set.contains(&prefix) {
                result.r1_ok = false;
                result.violations.push(format!(
                    "R1: prefix {:?} of accepted trace {:?} is not accepted",
                    prefix, trace
                ));
                break 'r1;
            }
            if refuse_set.contains(&prefix) {
                result.r1_ok = false;
                result.violations.push(format!(
                    "R1: prefix {:?} of accepted trace {:?} is in refuse set",
                    prefix, trace
                ));
                break 'r1;
            }
        }
    }

    // ── Check R2 (extension freedom) ─────────────────────────────────────────
    // If the process accepts a continuation of T, it cannot also refuse the
    // intermediate one-step extension that leads to that continuation.
    'r2: for trace in &rd.accept {
        for longer in &rd.accept {
            if longer.len() > trace.len() && longer.starts_with(trace.as_slice()) {
                let step: Vec<String> = longer[..=trace.len()].to_vec();
                if refuse_set.contains(&step) {
                    result.r2_ok = false;
                    result.violations.push(format!(
                        "R2: accepted continuation {:?} refuses intermediate extension {:?}",
                        longer, step
                    ));
                    break 'r2;
                }
            }
        }
    }

    // ── Check deadlock freedom ────────────────────────────────────────────────
    if rd.deadlock_free {
        let bound = rd.trace_bound.min(16);
        for trace in &rd.accept {
            if trace.len() >= bound {
                continue; // skip traces at or beyond the bound
            }
            // A deadlock exists if every single-event extension is in refuse
            let all_refused = !rd.alphabet.is_empty() && rd.alphabet.iter().all(|ev| {
                let mut ext = trace.clone();
                ext.push(ev.name.clone());
                refuse_set.contains(&ext)
            });
            if all_refused {
                result.deadlock_ok = false;
                result.violations.push(format!(
                    "Deadlock: accepted trace {:?} has no non-refused single-event extension",
                    trace
                ));
            }
        }
    }

    Ok(result)
}

/// Extract a variable's value from a Z3 get-model response.
fn parse_model_value(model_out: &str, var_name: &str) -> Option<String> {
    for line in model_out.lines() {
        if line.contains(var_name) && line.contains("define-fun") {
            // Pattern: (define-fun var_name () Sort value)
            let parts: Vec<&str> = line.split_whitespace().collect();
            if let Some(val) = parts.last() {
                let val = val.trim_end_matches(')');
                return Some(val.to_string());
            }
        }
    }
    None
}
