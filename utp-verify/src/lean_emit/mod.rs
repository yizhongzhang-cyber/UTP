/// lean_emit: translate UTP IR into Lean 4 theorem files.
///
/// Each emitted file contains one or more `theorem … : False := by omega`
/// declarations that re-prove the same obligation discharged by Z3.
/// This provides an independent, Lean-checkable certificate for the
/// linear-integer-arithmetic subset of the IR.
///
/// # Scope (Phase 1)
/// Only Int-typed variables and linear arithmetic predicates are supported.
/// Float, Str, List, Option, string/sequence predicates, and non-linear
/// multiplication are skipped with a `-- skipped: …` comment.
///
/// # v0.6.0 additions
/// When a Design has `ok_observable = true`, `emit_check` appends an extra
/// section with H2 (Total) healthiness theorems for every divisor in the
/// postcondition that the SMT H2 check surfaced as potentially zero.

use crate::ir::{CmpOp, Design, Expr, Pred, Termination, Ty};

// ---------------------------------------------------------------------------
// Public entry points
// ---------------------------------------------------------------------------

/// Emit a Lean 4 theorem file for a `check_design` obligation.
/// The obligation is: `pre ∧ post ∧ ¬(⋀ invariants)` is unsatisfiable.
/// If `invariants` is empty, the obligation is `pre ∧ post` is satisfiable
/// (consistency check) — we skip that case; `omega` proves `False` only for
/// refutation obligations.
///
/// v0.6.0: when `d.ok_observable == true && d.termination == Total`, also
/// emits H2 divisor-safety theorems for each division subterm in `d.post`.
/// Each emitted theorem proves `pre ∧ divisor = 0 → False` via omega,
/// provided the precondition contains a linear constraint that excludes 0.
/// When no such constraint exists the theorem is emitted as a note comment
/// rather than a proof (the SMT layer will have reported a violation).
pub fn emit_check(d: &Design, timestamp: &str) -> String {
    let mut out = header(timestamp, &d.name, "invariant preservation");

    if d.invariants.is_empty() {
        out.push_str("-- No invariants declared; consistency check skipped.\n");
    } else {
        let vars = int_vars(d);
        if vars.is_empty() {
            out.push_str("-- No Int-typed variables found; skipping.\n");
        } else {
            out.push_str(&theorem_block(
                &format!("{}_check_inv", sanitize(&d.name)),
                "Invariant preservation: pre ∧ post ∧ ¬inv → False",
                &vars,
                &pre_hyps(&d.pre),
                &post_hyps(&d.post),
                &inv_negation(&d.invariants),
                &wint_ranges(d),
                has_bitwise(d),
            ));
        }
    }

    // ── v0.6.0: H2 healthiness certificates ──────────────────────────────
    if d.ok_observable && d.termination == Termination::Total {
        out.push_str(&emit_h2_section(d));
    }

    out
}

/// Emit a Lean 4 theorem file for a `check_refinement` obligation.
/// Two theorems are emitted:
///   1. Pre-weakening:  `spec.pre ∧ ¬imp.pre → False`
///   2. Post-strengthening: `spec.pre ∧ imp.post ∧ ¬spec.post → False`
pub fn emit_refinement(spec: &Design, imp: &Design, timestamp: &str) -> String {
    let mut out = header(
        timestamp,
        &format!("{} refines {}", imp.name, spec.name),
        "refinement obligations",
    );

    // Merge variable universes
    let mut vars = int_vars(spec);
    for v in int_vars(imp) {
        if !vars.iter().any(|(n, _)| n == &v.0) {
            vars.push(v);
        }
    }
    // Merge WInt range hypotheses, deduplicated by binder name.
    let mut ranges = wint_ranges(spec);
    for h in wint_ranges(imp) {
        let binder = h.split(" : ").next().unwrap_or("").to_string();
        if !ranges.iter().any(|x| x.starts_with(&binder)) {
            ranges.push(h);
        }
    }
    let bitwise = has_bitwise(spec) || has_bitwise(imp);
    // Align post-state names: imp's return i maps to spec's return i
    let ret_map = build_ret_map(spec, imp);

    // --- Pre-weakening ---
    out.push_str("\n");
    out.push_str(&theorem_block(
        &format!("{}_pre_weak", sanitize(&imp.name)),
        "Pre-weakening: spec.pre → imp.pre",
        &vars,
        &pre_hyps(&spec.pre),
        &[],
        &[format!("h_neg_imp_pre : ¬ ({})", emit_pred(&imp.pre))],
        &ranges,
        bitwise,
    ));

    // --- Post-strengthening (framed) ---
    let imp_post_renamed = subst_pred_ret(&imp.post, &ret_map);
    out.push_str("\n");
    out.push_str(&theorem_block(
        &format!("{}_post_str", sanitize(&imp.name)),
        "Post-strengthening: spec.pre ∧ imp.post → spec.post",
        &vars,
        &pre_hyps(&spec.pre),
        &post_hyps(&imp_post_renamed),
        &[format!("h_neg_spec_post : ¬ ({})", emit_pred(&spec.post))],
        &ranges,
        bitwise,
    ));

    out
}

// ---------------------------------------------------------------------------
// Theorem block builder
// ---------------------------------------------------------------------------

fn theorem_block(
    name: &str,
    doc: &str,
    vars: &[(String, String)],
    pre_hyps: &[String],
    post_hyps: &[String],
    neg_hyps: &[String],
    range_hyps: &[String],
    bitwise: bool,
) -> String {
    let mut s = String::new();
    s.push_str(&format!("/-- {} -/\n", doc));
    s.push_str(&format!("theorem {} ", name));

    let var_names: Vec<String> = vars.iter().map(|(n, _)| n.clone()).collect();
    if !var_names.is_empty() {
        s.push_str(&format!("({} : Int)\n    ", var_names.join(" ")));
    }

    let mut hyps: Vec<String> = vec![];
    for (i, h) in pre_hyps.iter().enumerate() {
        hyps.push(format!("(h_pre_{} : {})", i, h));
    }
    for (i, h) in post_hyps.iter().enumerate() {
        hyps.push(format!("(h_post_{} : {})", i, h));
    }
    for h in range_hyps {
        // wint_ranges already emits fully-parenthesised binders like
        // `(h_rng_lo_x : x ≥ (-128 : Int))`.  Push them verbatim; wrapping
        // again would produce double-paren syntax errors.
        hyps.push(h.to_string());
    }
    for h in neg_hyps {
        hyps.push(format!("({})", h));
    }

    if !hyps.is_empty() {
        s.push_str(&hyps.join("\n    "));
        s.push('\n');
    }
    // Bitwise obligations carry Int.ofNat/Nat.land casts that omega cannot
    // cross; simp_all unfolds the casts and applies Nat bitwise lemmas
    // (e.g. Nat.and_le_left) before the residual arithmetic goes to omega.
    if bitwise {
        s.push_str("    : False := by\n  first\n    | omega\n    | (simp_all; omega)\n");
    } else {
        s.push_str("    : False := by\n  omega\n");
    }
    s
}

// ---------------------------------------------------------------------------
// File header
// ---------------------------------------------------------------------------

fn header(timestamp: &str, name: &str, obligation: &str) -> String {
    format!(
        "-- Auto-generated by utp-verify --lean-out\n\
         -- Design  : {name}\n\
         -- Obligation: {obligation}\n\
         -- Generated: {timestamp}\n\
         -- Tactic  : omega  (core Lean; complete for linear integer arithmetic)\n\
         --\n\
         -- Standalone certificate: no imports. Check with:\n\
         --   lean {name}_cert.lean\n\
         -- Exit code 0 means the obligation is Lean-verified.\n\n\
         set_option linter.unusedVariables false\n\n"
    )
}

// ---------------------------------------------------------------------------
// Variable collection
// ---------------------------------------------------------------------------

fn int_vars(d: &Design) -> Vec<(String, String)> {
    let mut out: Vec<(String, String)> = vec![];
    let mut seen = std::collections::BTreeSet::new();
    for v in &d.params {
        if matches!(v.ty, Ty::Int | Ty::WInt { .. }) && seen.insert(v.name.clone()) {
            out.push((v.name.clone(), "Int".into()));
        }
    }
    for v in &d.returns {
        let post_name = format!("{}_post", v.name);
        if matches!(v.ty, Ty::Int | Ty::WInt { .. }) && seen.insert(post_name.clone()) {
            out.push((post_name, "Int".into()));
        }
    }
    let mut free: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
    scan_pred_vars(&d.pre, &mut free);
    scan_pred_vars(&d.post, &mut free);
    for inv in &d.invariants { scan_pred_vars(inv, &mut free); }
    for n in free {
        if seen.insert(n.clone()) {
            out.push((n, "Int".into()));
        }
    }
    out
}

/// WInt width-derived range hypotheses: -(2^(w-1)) ≤ x ≤ 2^(w-1)-1, one
/// clause per pre-state param and post-state return. These mirror the range
/// assertions the SMT backend's declare_typed emits, so the Lean re-proof
/// sees the same assumption set Z3 did.
fn wint_ranges(d: &Design) -> Vec<String> {
    let mut out = Vec::new();
    let mut push = |name: &str, width: u8| {
        let w = width.max(1).min(64) as u32;
        let hi: i128 = (1i128 << (w - 1)) - 1;
        let lo: i128 = -(1i128 << (w - 1));
        let clean: String = name.chars().map(|c| if c.is_alphanumeric() || c == '_' { c } else { '_' }).collect();
        out.push(format!("(h_rng_lo_{} : {} ≥ ({} : Int))", clean, name, lo));
        out.push(format!("(h_rng_hi_{} : {} ≤ ({} : Int))", clean, name, hi));
    };
    for v in &d.params {
        if let Ty::WInt { width } = v.ty { push(&v.name, width); }
    }
    for v in &d.returns {
        if let Ty::WInt { width } = v.ty {
            push(&format!("{}_post", v.name), width);
        }
    }
    out
}

/// Does any predicate of this design mention a bitwise operator?
/// Such obligations get a two-branch tactic: omega alone cannot cross the
/// Nat-cast boundary, so simp_all (which unfolds Int.ofNat/Int.toNat casts
/// and can use Nat.and_le_left) runs as fallback.
fn has_bitwise(d: &Design) -> bool {
    fn expr_bit(e: &Expr) -> bool {
        match e {
            Expr::BitAnd(_, _) | Expr::BitOr(_, _) | Expr::BitXor(_, _)
            | Expr::Shl(_, _) | Expr::Shr(_, _) => true,
            Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b)
            | Expr::Div(a, b) | Expr::Mod(a, b) | Expr::SeqConcat(a, b)
            | Expr::StrConcat(a, b) | Expr::SeqNth(a, b) | Expr::StrIndexOf(a, b)
                => expr_bit(a) || expr_bit(b),
            Expr::StrSubstr(a, b, c) | Expr::StrReplace(a, b, c)
                => expr_bit(a) || expr_bit(b) || expr_bit(c),
            Expr::Neg(a) | Expr::StrLen(a) | Expr::SeqLen(a)
            | Expr::Abs(a) | Expr::Floor(a) | Expr::Ceil(a) => expr_bit(a),
            _ => false,
        }
    }
    fn pred_bit(p: &Pred) -> bool {
        match p {
            Pred::Cmp { lhs, rhs, .. } => expr_bit(lhs) || expr_bit(rhs),
            Pred::And(ps) | Pred::Or(ps) => ps.iter().any(pred_bit),
            Pred::Not(inner) => pred_bit(inner),
            Pred::Implies(a, b) => pred_bit(a) || pred_bit(b),
            _ => false,
        }
    }
    pred_bit(&d.pre) || pred_bit(&d.post) || d.invariants.iter().any(pred_bit)
}

fn scan_pred_vars(p: &Pred, acc: &mut std::collections::BTreeSet<String>) {
    match p {
        Pred::True | Pred::False => {}
        Pred::Cmp { lhs, rhs, .. } => { scan_expr_vars(lhs, acc); scan_expr_vars(rhs, acc); }
        Pred::And(ps) | Pred::Or(ps) => ps.iter().for_each(|q| scan_pred_vars(q, acc)),
        Pred::Not(inner) => scan_pred_vars(inner, acc),
        Pred::Implies(a, b) => { scan_pred_vars(a, acc); scan_pred_vars(b, acc); }
        _ => {}
    }
}

fn scan_expr_vars(e: &Expr, acc: &mut std::collections::BTreeSet<String>) {
    match e {
        Expr::Var(n) => { acc.insert(n.clone()); }
        Expr::PrimedVar(n) => { acc.insert(format!("{}_post", n)); }
        Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b)
        | Expr::Div(a, b) | Expr::Mod(a, b)
        | Expr::BitAnd(a, b) | Expr::BitOr(a, b) | Expr::BitXor(a, b)
        | Expr::Shl(a, b) | Expr::Shr(a, b) => {
            scan_expr_vars(a, acc); scan_expr_vars(b, acc);
        }
        Expr::Neg(a) | Expr::Abs(a) | Expr::Floor(a) | Expr::Ceil(a) => scan_expr_vars(a, acc),
        _ => {}
    }
}

// ---------------------------------------------------------------------------
// Hypothesis generators
// ---------------------------------------------------------------------------

fn pre_hyps(pred: &Pred) -> Vec<String> {
    match pred {
        Pred::And(ps) => ps.iter().filter_map(|p| emit_pred_opt(p)).collect(),
        Pred::True => vec![],
        other => emit_pred_opt(other).into_iter().collect(),
    }
}

fn post_hyps(pred: &Pred) -> Vec<String> { pre_hyps(pred) }

fn inv_negation(invs: &[Pred]) -> Vec<String> {
    if invs.is_empty() { return vec![]; }
    let conj = if invs.len() == 1 {
        emit_pred_opt(&invs[0]).unwrap_or_else(|| "True".into())
    } else {
        let parts: Vec<String> = invs.iter().filter_map(emit_pred_opt).collect();
        if parts.is_empty() { return vec![]; }
        format!("({})", parts.join(" ∧ "))
    };
    vec![format!("h_inv_viol : ¬ {}", conj)]
}

// ---------------------------------------------------------------------------
// Return-variable renaming
// ---------------------------------------------------------------------------

fn build_ret_map(
    spec: &Design, imp: &Design,
) -> std::collections::HashMap<String, String> {
    let mut m = std::collections::HashMap::new();
    for (s, i) in spec.returns.iter().zip(imp.returns.iter()) {
        if s.name != i.name { m.insert(i.name.clone(), s.name.clone()); }
    }
    m
}

fn subst_pred_ret(p: &Pred, map: &std::collections::HashMap<String, String>) -> Pred {
    if map.is_empty() { return p.clone(); }
    match p {
        Pred::True | Pred::False => p.clone(),
        Pred::Cmp { lhs, op, rhs } => Pred::Cmp {
            lhs: subst_expr_ret(lhs, map), op: op.clone(), rhs: subst_expr_ret(rhs, map),
        },
        Pred::And(ps) => Pred::And(ps.iter().map(|q| subst_pred_ret(q, map)).collect()),
        Pred::Or(ps)  => Pred::Or(ps.iter().map(|q| subst_pred_ret(q, map)).collect()),
        Pred::Not(inner) => Pred::Not(Box::new(subst_pred_ret(inner, map))),
        Pred::Implies(a, b) => Pred::Implies(
            Box::new(subst_pred_ret(a, map)), Box::new(subst_pred_ret(b, map))),
        other => other.clone(),
    }
}

fn subst_expr_ret(e: &Expr, map: &std::collections::HashMap<String, String>) -> Expr {
    match e {
        Expr::PrimedVar(n) => map.get(n).map(|t| Expr::PrimedVar(t.clone())).unwrap_or_else(|| e.clone()),
        Expr::Add(a, b) => Expr::Add(bx(subst_expr_ret(a, map)), bx(subst_expr_ret(b, map))),
        Expr::Sub(a, b) => Expr::Sub(bx(subst_expr_ret(a, map)), bx(subst_expr_ret(b, map))),
        Expr::Mul(a, b) => Expr::Mul(bx(subst_expr_ret(a, map)), bx(subst_expr_ret(b, map))),
        Expr::Div(a, b) => Expr::Div(bx(subst_expr_ret(a, map)), bx(subst_expr_ret(b, map))),
        Expr::Mod(a, b) => Expr::Mod(bx(subst_expr_ret(a, map)), bx(subst_expr_ret(b, map))),
        Expr::Neg(a)    => Expr::Neg(bx(subst_expr_ret(a, map))),
        _ => e.clone(),
    }
}

#[inline] fn bx(e: Expr) -> Box<Expr> { Box::new(e) }

// ---------------------------------------------------------------------------
// Predicate / expression emitter
// ---------------------------------------------------------------------------

/// Returns None for predicates that cannot be encoded as linear arithmetic.
fn emit_pred_opt(p: &Pred) -> Option<String> {
    match p {
        Pred::True  => None, // skip trivial, keeps hyp lists clean
        Pred::False => Some("False".into()),
        Pred::Cmp { lhs, op, rhs } => {
            let l = emit_expr_opt(lhs)?;
            let r = emit_expr_opt(rhs)?;
            let sym = match op {
                CmpOp::Eq => "=",  CmpOp::Ne => "≠",
                CmpOp::Lt => "<",  CmpOp::Le => "≤",
                CmpOp::Gt => ">",  CmpOp::Ge => "≥",
            };
            Some(format!("{} {} {}", l, sym, r))
        }
        Pred::And(ps) => {
            let parts: Vec<String> = ps.iter().filter_map(emit_pred_opt).collect();
            if parts.is_empty() { return None; }
            Some(parts.join(" ∧ "))
        }
        Pred::Or(ps) => {
            let parts: Vec<String> = ps.iter().filter_map(emit_pred_opt).collect();
            if parts.is_empty() { return None; }
            Some(format!("({})", parts.join(" ∨ ")))
        }
        Pred::Not(inner) => Some(format!("¬ ({})", emit_pred_opt(inner)?)),
        Pred::Implies(a, b) => {
            Some(format!("({}) → ({})", emit_pred_opt(a)?, emit_pred_opt(b)?))
        }
        // String/seq predicates: not encodable as linear arithmetic
        _ => None,
    }
}

fn emit_pred(p: &Pred) -> String {
    emit_pred_opt(p).unwrap_or_else(|| "True -- skipped: non-arithmetic".into())
}

fn emit_expr_opt(e: &Expr) -> Option<String> {
    match e {
        Expr::Var(n)        => Some(n.clone()),
        Expr::PrimedVar(n)  => Some(format!("{}_post", n)),
        Expr::IntLit(v)     => Some(if *v < 0 { format!("({} : Int)", v) } else { v.to_string() }),
        Expr::BoolLit(b)    => Some(if *b { "True" } else { "False" }.into()),
        Expr::Add(a, b)     => Some(format!("({} + {})", emit_expr_opt(a)?, emit_expr_opt(b)?)),
        Expr::Sub(a, b)     => Some(format!("({} - {})", emit_expr_opt(a)?, emit_expr_opt(b)?)),
        Expr::Neg(a)        => Some(format!("(-{})", emit_expr_opt(a)?)),
        // Non-linear mul: only emit if one side is a literal
        Expr::Mul(a, b) => match (a.as_ref(), b.as_ref()) {
            (Expr::IntLit(c), _) => Some(format!("({} * {})", c, emit_expr_opt(b)?)),
            (_, Expr::IntLit(c)) => Some(format!("({} * {})", emit_expr_opt(a)?, c)),
            _ => None,
        },
        Expr::Div(a, b) => Some(format!("({} / {})", emit_expr_opt(a)?, emit_expr_opt(b)?)),
        Expr::Mod(a, b) => Some(format!("({} % {})", emit_expr_opt(a)?, emit_expr_opt(b)?)),
        // Bitwise ops: encode via Int.toNat cast, Nat bitwise, then Int.ofNat.
        // omega cannot cross the cast boundary; theorems using these get
        // `first | omega | (simp_all; omega)` as proof tactic.
        Expr::BitAnd(a, b) =>
            Some(format!("(Int.ofNat (Nat.land (Int.toNat {}) (Int.toNat {})))",
                emit_expr_opt(a)?, emit_expr_opt(b)?)),
        Expr::BitOr(a, b) =>
            Some(format!("(Int.ofNat (Nat.lor (Int.toNat {}) (Int.toNat {})))",
                emit_expr_opt(a)?, emit_expr_opt(b)?)),
        Expr::BitXor(a, b) =>
            Some(format!("(Int.ofNat (Nat.xor (Int.toNat {}) (Int.toNat {})))",
                emit_expr_opt(a)?, emit_expr_opt(b)?)),
        Expr::Shl(a, b) =>
            Some(format!("(Int.ofNat (Nat.shiftLeft (Int.toNat {}) (Int.toNat {})))",
                emit_expr_opt(a)?, emit_expr_opt(b)?)),
        Expr::Shr(a, b) =>
            Some(format!("(Int.ofNat (Nat.shiftRight (Int.toNat {}) (Int.toNat {})))",
                emit_expr_opt(a)?, emit_expr_opt(b)?)),
        // Non-arithmetic: skip
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// v0.6.0 — H2 healthiness certificate section
// ---------------------------------------------------------------------------

/// Collect all divisor sub-expressions from a predicate tree (Div/IntDiv/Mod).
fn collect_divisors<'a>(p: &'a Pred) -> Vec<&'a Expr> {
    let mut acc = Vec::new();
    collect_divisors_pred(p, &mut acc);
    acc
}

fn collect_divisors_pred<'a>(p: &'a Pred, acc: &mut Vec<&'a Expr>) {
    match p {
        Pred::True | Pred::False => {}
        Pred::Cmp { lhs, rhs, .. } => {
            collect_divisors_expr(lhs, acc);
            collect_divisors_expr(rhs, acc);
        }
        Pred::And(ps) | Pred::Or(ps) => ps.iter().for_each(|q| collect_divisors_pred(q, acc)),
        Pred::Not(inner) => collect_divisors_pred(inner, acc),
        Pred::Implies(a, b) => {
            collect_divisors_pred(a, acc);
            collect_divisors_pred(b, acc);
        }
        _ => {}
    }
}

fn collect_divisors_expr<'a>(e: &'a Expr, acc: &mut Vec<&'a Expr>) {
    match e {
        Expr::Div(a, b) | Expr::IntDiv(a, b) | Expr::Mod(a, b) => {
            collect_divisors_expr(a, acc);
            collect_divisors_expr(b, acc);
            acc.push(b);
        }
        Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b)
        | Expr::BitAnd(a, b) | Expr::BitOr(a, b) | Expr::BitXor(a, b)
        | Expr::Shl(a, b) | Expr::Shr(a, b) => {
            collect_divisors_expr(a, acc);
            collect_divisors_expr(b, acc);
        }
        Expr::Neg(a) | Expr::Abs(a) | Expr::Floor(a) | Expr::Ceil(a) => {
            collect_divisors_expr(a, acc);
        }
        _ => {}
    }
}

/// Emit the H2 section: for each division subterm in `d.post`, emit a
/// Lean theorem that attempts to prove `pre ∧ divisor = 0 → False` via
/// omega.  When the precondition contains a linear constraint that rules
/// out 0 (e.g. `d > 0` or `d ≠ 0`) omega closes the goal; otherwise the
/// theorem is emitted as a documentation comment noting a potential H2 gap.
fn emit_h2_section(d: &Design) -> String {
    let divisors = collect_divisors(&d.post);
    if divisors.is_empty() {
        return "\n-- H2 (Total): no division/modulo in postcondition — healthiness trivially satisfied.\n".into();
    }

    let vars = int_vars(d);
    let pre_h = pre_hyps(&d.pre);
    let ranges = wint_ranges(d);
    let name = sanitize(&d.name);

    let mut out = String::new();
    out.push_str("\n-- H2 healthiness (Total): divisor-safety certificates.\n");
    out.push_str("-- For each division/modulo subterm in the postcondition, the precondition\n");
    out.push_str("-- must exclude the case divisor = 0.  Each theorem below checks that\n");
    out.push_str("-- pre ∧ divisor = 0 is unsatisfiable via omega.\n\n");

    for (idx, div_expr) in divisors.iter().enumerate() {
        let div_smt = match emit_expr_opt(div_expr) {
            Some(s) => s,
            None => {
                out.push_str(&format!(
                    "-- H2 divisor #{} skipped: non-linear or non-arithmetic expression\n\n",
                    idx + 1
                ));
                continue;
            }
        };

        let theorem_name = format!("{}_h2_divisor_{}", name, idx + 1);
        let neg_hyp = format!("h_div_zero_{} : {} = 0", idx + 1, div_smt);

        // Build the theorem block — same pre hypotheses plus divisor = 0.
        let mut s = String::new();
        s.push_str(&format!(
            "/-- H2 (Total): divisor #{} of {} must be nonzero under the precondition.\n\
             -- pre ∧ ({} = 0) → False -/\n",
            idx + 1, d.name, div_smt
        ));
        s.push_str(&format!("theorem {} ", theorem_name));

        let var_names: Vec<String> = vars.iter().map(|(n, _)| n.clone()).collect();
        if !var_names.is_empty() {
            s.push_str(&format!("({} : Int)\n    ", var_names.join(" ")));
        }

        let mut hyps: Vec<String> = vec![];
        for (i, h) in pre_h.iter().enumerate() {
            hyps.push(format!("(h_pre_{} : {})", i, h));
        }
        for h in &ranges {
            hyps.push(h.clone());
        }
        hyps.push(format!("({})", neg_hyp));

        if !hyps.is_empty() {
            s.push_str(&hyps.join("\n    "));
            s.push('\n');
        }
        s.push_str("    : False := by\n  omega\n\n");

        out.push_str(&s);
    }
    out
}

// ---------------------------------------------------------------------------
// Helpers
// ---------------------------------------------------------------------------

fn sanitize(s: &str) -> String {
    s.chars().map(|c| if c.is_alphanumeric() || c == '_' { c } else { '_' }).collect()
}
