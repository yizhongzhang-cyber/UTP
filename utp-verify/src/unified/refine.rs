/// Unified refinement checker (v0.7.0).
///
/// UTP refinement P ⊑ Q (Q refines P) holds when every observation
/// satisfying the more concrete Q also satisfies the abstract P:
///
///     P ⊑ Q  ⟺  ∀ obs. Q.semantic(obs) ⇒ P.semantic(obs)
///
/// **Design ⊑ Design** — delegates directly to `smt::check_refinement`
/// (the same 4 obligations used by the `refine` CLI command) so that the
/// unified layer is never weaker than the classical refine path.  This
/// catches missing guards, invariant violations, and pre-weakening errors.
///
/// **Cross-paradigm** (Machine ⊑ Machine, Design ⊑ Machine, …) — falls
/// back to the predicate-implication check on the compiled `UPred`
/// semantics.  This is sound but incomplete for paradigms whose compiled
/// predicate is a step-relation (machines); treat cross-paradigm results
/// as advisory only until a richer encoding lands.
///
/// Both paths write their result into `RefinementResult` so callers that
/// inspect `is_valid()` work unchanged.

use anyhow::Result;
use crate::ir::Ty;
use crate::smt::{SmtChecker, RefinementResult, subst_primed};
use crate::unified::{UPred, UPredKind};
use super::ObsSpace;

/// Suffix the SMT backend uses for post-state (primed) variables.
const POST: &str = "_post";

// ---------------------------------------------------------------------------
// Public entry-point
// ---------------------------------------------------------------------------

/// Check whether `imp` refines `spec` (i.e. `spec ⊑ imp`).
///
/// When both sides were compiled from Designs, the check runs the same
/// four obligations as `smt::check_refinement`:
///   1. spec.pre ⇒ imp.pre          (pre weakening)
///   2. spec.pre ∧ imp.post ⇒ spec.post  (post strengthening)
///   3. imp.pre  ∧ imp.post ⇒ spec.post  (safety)
///   4. imp.pre  ∧ imp.post ⇒ spec.invariants  (invariant preservation)
///
/// For other pairs the check falls back to the predicate-implication path.
pub fn check_unified_refinement(
    spec: &UPred,
    imp:  &UPred,
    checker: &SmtChecker,
) -> Result<RefinementResult> {
    // ── Design ⊑ Design — delegate to the full legacy obligations ──────────
    if spec.kind == UPredKind::Design && imp.kind == UPredKind::Design {
        if let (Some(sd), Some(id)) = (&spec.design, &imp.design) {
            return checker.check_refinement(sd, id);
        }
    }

    // ── Machine ⊑ Machine — step-relation + initial/forbidden checks ───────
    if spec.kind == UPredKind::Machine && imp.kind == UPredKind::Machine {
        if let (Some(sm), Some(im)) = (&spec.machine, &imp.machine) {
            return machine_refinement_check(spec, imp, sm, im, checker);
        }
    }

    // ── Fallback: predicate-implication ────────────────────────────────────
    // Used for cross-paradigm pairs where the full IR is not available.
    predicate_implication_check(spec, imp, checker)
}

// ---------------------------------------------------------------------------
// Predicate-implication fallback
// ---------------------------------------------------------------------------

fn predicate_implication_check(
    spec: &UPred,
    imp:  &UPred,
    checker: &SmtChecker,
) -> Result<RefinementResult> {
    // Positional primed-return renaming (Design ⊑ Design only via Design IR;
    // kept here for completeness in cross-paradigm cases).
    let mut ret_map: std::collections::HashMap<String, String> =
        std::collections::HashMap::new();
    if spec.returns.len() == imp.returns.len() {
        for (s, i) in spec.returns.iter().zip(imp.returns.iter()) {
            if s != i {
                ret_map.insert(i.clone(), s.clone());
            }
        }
    }
    let rename = |p: &crate::ir::Pred| -> crate::ir::Pred {
        if ret_map.is_empty() { p.clone() } else { subst_primed(p, &ret_map) }
    };

    let spec_sem = spec.semantic();
    let imp_sem = {
        let body = rename(&imp.pred);
        let health: Vec<crate::ir::Pred> =
            imp.healthiness.iter().map(|h| rename(h)).collect();
        crate::ir::Pred::And({
            let mut parts = vec![body];
            parts.extend(health);
            parts
        })
    };

    let merged_obs = spec.obs.merge(&imp.obs);
    let vars = obs_to_smt_vars(&merged_obs);

    // Merge enum and struct definitions from both sides — enum constants
    // (`<ty>_<variant>`) and StructT flattening require them to be declared
    // in the script before the predicates reference them. Design ⊑ Design
    // pairs never reach this path (they delegate to check_refinement), so
    // this only feeds cross-paradigm / Machine-pair queries.
    let mut all_enums = spec.enums.clone();
    for e in &imp.enums {
        if !all_enums.iter().any(|x| x.name == e.name) {
            all_enums.push(e.clone());
        }
    }
    let mut all_structs = spec.structs.clone();
    for s in &imp.structs {
        if !all_structs.iter().any(|x| x.name == s.name) {
            all_structs.push(s.clone());
        }
    }

    // Direction: imp ⇒ spec  ⟺  spec ⊑ imp.
    let holds = checker.check_impl_typed(
        &imp_sem,
        &spec_sem,
        &vars,
        &all_enums,
        &all_structs,
    )?;

    Ok(RefinementResult {
        impl_name:        imp.name.clone(),
        spec_name:        spec.name.clone(),
        pre_holds:        holds,
        post_holds:       holds,
        safety_holds:     holds,
        invariants_hold:  holds,
        unified_holds:    Some(holds),
        healthiness_notes: vec![],
    })
}

// ---------------------------------------------------------------------------
// Machine ⊑ Machine — step-relation + initial/forbidden checks
// ---------------------------------------------------------------------------

/// Strengthened Machine refinement:
///   1. Step-relation predicate implication (same as the fallback path).
///   2. Initial-state name equality — the implementation must start in the
///      same named state as the specification.
///   3. Forbidden-state containment — every state the spec forbids must also
///      be forbidden by the implementation; a refinement cannot unlock states
///      the spec ruled out.
///
/// If either structural check fails the result is immediately FAIL (all
/// `holds` fields set to false) with a healthiness note describing which
/// obligation was violated.  The Z3 step-relation check is still run so that
/// callers receive full diagnostic information even when both checks fail.
fn machine_refinement_check(
    spec:    &UPred,
    imp:     &UPred,
    sm:      &crate::ir::StateMachine,
    im:      &crate::ir::StateMachine,
    checker: &SmtChecker,
) -> Result<RefinementResult> {
    // ── 0. P0-10: state correspondence must be by NAME ──────────────────────
    // Recompile BOTH sides against the spec's canonical state ordering so
    // the integer encoding of `__state` means the same named state in each
    // predicate. Comparing each machine's own positional indices let a
    // permuted states list defeat identical machines and let a reversed
    // transition alias the spec's encoding (ship-before-pay passing as
    // pay-before-ship).
    //
    // Also reject impl transitions that name states absent from the impl's
    // own `states` list — under index matching such typos silently encoded
    // as index 0 and could pass refinement.
    for t in &im.transitions {
        if im.state_index(&t.from).is_none() {
            return Err(anyhow::anyhow!(
                "impl machine '{}' transition '{}' references unknown source state '{}'",
                im.name, t.label, t.from
            ));
        }
        if im.state_index(&t.to).is_none() {
            return Err(anyhow::anyhow!(
                "impl machine '{}' transition '{}' references unknown target state '{}'",
                im.name, t.label, t.to
            ));
        }
    }
    for t in &sm.transitions {
        if sm.state_index(&t.from).is_none() {
            return Err(anyhow::anyhow!(
                "spec machine '{}' transition '{}' references unknown source state '{}'",
                sm.name, t.label, t.from
            ));
        }
        if sm.state_index(&t.to).is_none() {
            return Err(anyhow::anyhow!(
                "spec machine '{}' transition '{}' references unknown target state '{}'",
                sm.name, t.label, t.to
            ));
        }
    }

    use crate::unified::compile::machine_to_upred_with_order;
    let canonical = sm.states.clone();
    let spec_u = machine_to_upred_with_order(sm, &canonical);
    let imp_u  = machine_to_upred_with_order(im, &canonical);

    // ── 1. Step-relation predicate implication (name-aligned encodings) ────
    let mut result = predicate_implication_check(&spec_u, &imp_u, checker)?;

    // ── 2. Initial-state name equality ──────────────────────────────────────
    if sm.initial != im.initial {
        let note = format!(
            "Machine initial-state mismatch: spec starts in '{}', impl starts in '{}'",
            sm.initial, im.initial,
        );
        result.pre_holds        = false;
        result.post_holds       = false;
        result.safety_holds     = false;
        result.invariants_hold  = false;
        result.unified_holds    = Some(false);
        result.healthiness_notes.push(note);
        return Ok(result);
    }

    // ── 3. Forbidden-state containment: spec.forbidden ⊆ imp.forbidden ─────
    let missing: Vec<&String> = sm.forbidden.iter()
        .filter(|s| !im.forbidden.contains(s))
        .collect();
    if !missing.is_empty() {
        let note = format!(
            "Machine forbidden-state containment violated: spec forbids {:?} but impl does not",
            missing,
        );
        result.pre_holds        = false;
        result.post_holds       = false;
        result.safety_holds     = false;
        result.invariants_hold  = false;
        result.unified_holds    = Some(false);
        result.healthiness_notes.push(note);
        return Ok(result);
    }

    let _ = (spec, imp);
    Ok(result)
}

// ---------------------------------------------------------------------------
// Observation-space → SMT variable list
// ---------------------------------------------------------------------------

/// Flatten an `ObsSpace` into the `(name, Ty)` list that `check_impl_typed`
/// (and the underlying `declare_typed`) expects.
///
/// Every variable appears twice: once unprimed (`x`, pre-state) and once
/// with the `_post` suffix (`x_post`, post-state), because `enc_expr`
/// encodes `Pred::PrimedVar("x")` as the SMT symbol `x_post`.
/// The ok observables are Bool-sorted and use the reserved names
/// `__ok` / `__ok_post`.
pub fn obs_to_smt_vars(obs: &ObsSpace) -> Vec<(String, Ty)> {
    let mut map: std::collections::BTreeMap<String, Ty> = std::collections::BTreeMap::new();
    for v in &obs.vars {
        map.insert(v.name.clone(), v.ty.clone());
        map.insert(format!("{}{}", v.name, POST), v.ty.clone());
    }
    if obs.has_ok {
        map.insert("__ok".into(),      Ty::Bool);
        map.insert("__ok_post".into(), Ty::Bool);
    }
    map.into_iter().collect()
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::{CmpOp, Expr, Pred};
    use crate::unified::{ObsVar, UPred, UPredKind};

    fn int_obs(names: &[&str]) -> ObsSpace {
        ObsSpace::new(
            names.iter()
                .map(|n| ObsVar { name: n.to_string(), ty: Ty::Int })
                .collect(),
            false,
        )
    }

    // -----------------------------------------------------------------------

    #[test]
    fn obs_to_smt_vars_emits_pre_and_post_forms() {
        let obs = int_obs(&["x", "y"]);
        let vars = obs_to_smt_vars(&obs);
        let names: Vec<&str> = vars.iter().map(|(n, _)| n.as_str()).collect();
        assert!(names.contains(&"x"),      "pre-state symbol missing");
        assert!(names.contains(&"x_post"), "post-state symbol missing");
        assert!(names.contains(&"y"));
        assert!(names.contains(&"y_post"));
        assert!(!names.contains(&"__ok"), "ok pair must be absent when has_ok=false");
    }

    #[test]
    fn obs_to_smt_vars_adds_bool_ok_pair() {
        let obs = ObsSpace::new(
            vec![ObsVar { name: "x".into(), ty: Ty::Int }],
            true,
        );
        let vars = obs_to_smt_vars(&obs);
        let map: std::collections::HashMap<_, _> = vars.into_iter().collect();
        assert_eq!(map.get("__ok"),      Some(&Ty::Bool), "__ok must be Bool");
        assert_eq!(map.get("__ok_post"), Some(&Ty::Bool), "__ok_post must be Bool");
    }

    #[test]
    fn obs_to_smt_vars_deduplicates_on_name() {
        // If the ObsSpace somehow has duplicate names (compilation quirk),
        // the BTreeMap deduplicates — only one entry per (name, ty) pair.
        let obs = ObsSpace::new(
            vec![
                ObsVar { name: "x".into(), ty: Ty::Int },
                ObsVar { name: "x".into(), ty: Ty::Int }, // duplicate
            ],
            false,
        );
        let vars = obs_to_smt_vars(&obs);
        let count_x = vars.iter().filter(|(n, _)| n == "x").count();
        assert_eq!(count_x, 1, "BTreeMap must deduplicate");
    }

    #[test]
    fn primed_var_symbol_matches_post_convention() {
        // enc_expr encodes PrimedVar("x") as the SMT symbol "x_post".
        // obs_to_smt_vars must therefore insert "x_post" so declare_typed
        // can declare it before the assertion references it.
        let obs = int_obs(&["balance"]);
        let vars = obs_to_smt_vars(&obs);
        let names: Vec<&str> = vars.iter().map(|(n, _)| n.as_str()).collect();
        assert!(
            names.contains(&"balance_post"),
            "PrimedVar(\"balance\") encodes to \"balance_post\" — must be declared"
        );
    }

    #[test]
    fn upred_self_refinement_obs_round_trip() {
        // Structural check: a UPred with body x'=x over obs {x} produces
        // the right variable list via obs_to_smt_vars.
        let u = UPred {
            name: "id".into(),
            kind: UPredKind::Design,
            obs: int_obs(&["x"]),
            returns: vec![],
            pred: Pred::Cmp {
                lhs: Expr::PrimedVar("x".into()),
                op: CmpOp::Eq,
                rhs: Expr::Var("x".into()),
            },
            healthiness: vec![],
            design: None,
            machine: None,
            enums: vec![],
            structs: vec![],
        };
        let vars = obs_to_smt_vars(&u.obs);
        let names: Vec<&str> = vars.iter().map(|(n, _)| n.as_str()).collect();
        assert!(names.contains(&"x") && names.contains(&"x_post"));
    }
}
