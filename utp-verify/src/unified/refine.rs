/// Unified refinement checker (v0.7.0).
///
/// UTP refinement P ⊑ Q (Q refines P) holds when every observation
/// satisfying the more concrete Q also satisfies the abstract P:
///
///     P ⊑ Q  ⟺  ∀ obs. Q.semantic(obs) ⇒ P.semantic(obs)
///
/// This matches the legacy design-refinement obligations exactly: pre
/// weakening (spec.pre ⇒ imp.pre) and post strengthening (imp.post ⇒
/// spec.post) are both instances of predicate containment in this
/// direction. Encoded as UNSAT(imp.semantic() ∧ ¬spec.semantic()) and
/// discharged through the SMT backend's `check_impl_typed` path.

use anyhow::Result;
use crate::ir::Ty;
use crate::smt::{SmtChecker, RefinementResult, subst_primed};
use super::{ObsSpace, UPred};

/// Suffix the SMT backend uses for post-state (primed) variables.
const POST: &str = "_post";

// ---------------------------------------------------------------------------
// Public entry-point
// ---------------------------------------------------------------------------

/// Check whether `imp` refines `spec` (i.e. `spec ⊑ imp`).
///
/// The query is a single SMT call:
///     UNSAT(imp.semantic() ∧ ¬spec.semantic())
///
/// When UNSAT, every observation admitted by the implementation also
/// satisfies the specification — the refinement holds.
///
/// Post-state alignment: the impl's primed return variables denote the
/// same values as the spec's primed returns (positional pairing), so they
/// are renamed onto the spec's names first — the same convention the
/// legacy `check_refinement` applies. Without it, two designs whose
/// return variables have different names would always fail spuriously:
/// independent SMT constants can never imply each other.
pub fn check_unified_refinement(
    spec: &UPred,
    imp: &UPred,
    checker: &SmtChecker,
) -> Result<RefinementResult> {
    // Positional primed-return renaming (Design ⊑ Design only).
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

    // Direction: imp ⇒ spec  ⟺  spec ⊑ imp.
    let holds = checker.check_impl_typed(
        &imp_sem,
        &spec_sem,
        &vars,
        &[],  // enums already resolved at compile-to-UPred time
        &[],  // structs same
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
        };
        let vars = obs_to_smt_vars(&u.obs);
        let names: Vec<&str> = vars.iter().map(|(n, _)| n.as_str()).collect();
        assert!(names.contains(&"x") && names.contains(&"x_post"));
    }
}
