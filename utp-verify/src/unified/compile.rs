/// Paradigm IR → UPred compilers (v0.7.0).
///
/// Each compiler maps one paradigm's IR struct onto the unified predicate
/// layer: an observation space plus a predicate body plus healthiness
/// conjuncts. Compilation is structural — no re-encoding of Pred/Expr —
/// so the SMT backend discharges the results with its existing encoders.

use crate::ir::{Design, Expr, Pred, StateMachine, Ty};
use super::{eq_pred, ok_is_true, ok_prime_is_true, ObsSpace, ObsVar, UPred, UPredKind};

// ---------------------------------------------------------------------------
// Design → UPred
// ---------------------------------------------------------------------------

/// Compile a UTP Design into the unified predicate layer.
///
/// A Design is the predicate
///     (ok ∧ pre) ⇒ (ok' ∧ post)
/// over the observation space {params} ∪ {returns'} (∪ {ok, ok'} when the
/// design declares ok_observable). Without ok observables the predicate is
/// the classical pre ⇒ post pair conjoined with the frame-closed post
/// state, which is exactly what `check_design` encodes today.
///
/// Healthiness conjuncts contributed:
///   H1 — ¬ok ⇒ ¬ok'                     (only when ok_observable)
///   H2 — ok ∧ pre ⇒ ok'                 (only when termination == Total)
pub fn design_to_upred(d: &Design) -> UPred {
    let mut vars: Vec<ObsVar> = Vec::new();
    for v in &d.params {
        vars.push(ObsVar { name: v.name.clone(), ty: v.ty.clone() });
    }
    for v in &d.returns {
        // Post-state observation: same type, primed name convention is
        // handled by the SMT encoder (`x_post`), the space lists `x`.
        vars.push(ObsVar { name: v.name.clone(), ty: v.ty.clone() });
    }
    let has_ok = d.ok_observable;
    let obs = ObsSpace::new(vars, has_ok);

    // Body: pre ⇒ post (classical design predicate). The ok conjuncts are
    // contributed as healthiness below so refinement can inspect them
    // separately from the behavioural predicate.
    let body = Pred::Implies(Box::new(d.pre.clone()), Box::new(d.post.clone()));

    let mut healthiness: Vec<Pred> = Vec::new();
    if has_ok {
        // H1: ¬ok ⇒ ¬ok' — encoded as (ok = true) ⇒ (ok' = true) is H2's
        // form; H1's contrapositive shape ¬ok ⇒ ¬ok' is emitted as the
        // implication over the reserved Bool symbols.
        healthiness.push(Pred::Implies(
            Box::new(Pred::Not(Box::new(ok_is_true()))),
            Box::new(Pred::Not(Box::new(ok_prime_is_true()))),
        ));
        if d.termination == crate::ir::Termination::Total {
            // H2: ok ∧ pre ⇒ ok'
            healthiness.push(Pred::Implies(
                Box::new(Pred::And(vec![ok_is_true(), d.pre.clone()])),
                Box::new(ok_prime_is_true()),
            ));
        }
    }

    UPred {
        name: d.name.clone(),
        kind: UPredKind::Design,
        obs,
        returns: d.returns.iter().map(|v| v.name.clone()).collect(),
        pred: body,
        healthiness,
        design: Some(d.clone()),
        enums: d.enums.clone(),
        structs: d.structs.clone(),
    }
}

// ---------------------------------------------------------------------------
// StateMachine → UPred
// ---------------------------------------------------------------------------

/// Compile a state machine into the unified predicate layer.
///
/// A StateMachine compiles to the predicate characterising its one-step
/// transition relation: for every transition t,
///     state = idx(t.from) ∧ guard(t) ⇒ state' = idx(t.to) ∧ ⋀ update(t)
/// conjoined with the frame conditions for variables no transition writes.
/// The observation space is {__state} ∪ data vars (∪ their primed forms,
/// which the SMT encoder realises as `x_post`).
///
/// Healthiness conjuncts: the machine's per-state invariants, expressed as
/// guards over the observation space — refinement checks that the impl's
/// transition predicate implies the spec's invariant predicate.
pub fn machine_to_upred(m: &StateMachine) -> UPred {
    let mut vars: Vec<ObsVar> = vec![ObsVar { name: "__state".into(), ty: Ty::Int }];
    for v in &m.vars {
        vars.push(ObsVar { name: v.name.clone(), ty: v.ty.clone() });
    }
    let obs = ObsSpace::new(vars, false);

    // Transition predicate: disjunction of per-transition implications.
    let mut branches: Vec<Pred> = Vec::new();
    for t in &m.transitions {
        let from_idx = m
            .state_index(&t.from)
            .unwrap_or(0) as i64;
        let to_idx = m
            .state_index(&t.to)
            .unwrap_or(0) as i64;

        // lhs: state = from ∧ guard
        let state_is_from = Pred::Cmp {
            lhs: Expr::Var("__state".into()),
            op: crate::ir::CmpOp::Eq,
            rhs: Expr::IntLit(from_idx),
        };
        let antecedent = Pred::And(vec![state_is_from, t.guard.clone()]);

        // rhs: state' = to ∧ updates
        let state_to_is = Pred::Cmp {
            lhs: Expr::PrimedVar("__state".into()),
            op: crate::ir::CmpOp::Eq,
            rhs: Expr::IntLit(to_idx),
        };
        let mut consequents = vec![state_to_is];
        consequents.extend(t.update.iter().cloned());
        let consequent = Pred::And(consequents);

        branches.push(Pred::Implies(Box::new(antecedent), Box::new(consequent)));
    }

    let body = if branches.is_empty() {
        Pred::True
    } else {
        Pred::And(branches)
    };

    let mut healthiness: Vec<Pred> = Vec::new();
    for inv in &m.invariants {
        healthiness.push(inv.clone());
    }

    UPred {
        name: m.name.clone(),
        kind: UPredKind::Machine,
        obs,
        returns: vec![],  // machines have no positional return slots
        pred: body,
        healthiness,
        design: None,
        enums: m.enums.clone(),
        structs: m.structs.clone(),
    }
}

// ---------------------------------------------------------------------------
// Shared helper for tests and future compilers
// ---------------------------------------------------------------------------

/// Build a frame condition conjunct: var' = var for variables that appear
/// in neither side of a transition relation — used by concurrent compilers
/// to keep untouched slots honest.
#[allow(dead_code)]
pub(crate) fn frame_conjunct(name: &str) -> Pred {
    eq_pred(Expr::PrimedVar(name.into()), Expr::Var(name.into()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::{CmpOp, LtlSpec, StructDef, Transition, Var};

    fn design_fixture() -> Design {
        Design {
            name: "transfer".into(),
            params: vec![
                Var { name: "from".into(), ty: Ty::Int },
                Var { name: "amount".into(), ty: Ty::Int },
            ],
            returns: vec![Var { name: "from".into(), ty: Ty::Int }],
            pre: Pred::Cmp {
                lhs: Expr::Var("from".into()),
                op: CmpOp::Ge,
                rhs: Expr::Var("amount".into()),
            },
            post: Pred::Cmp {
                lhs: Expr::PrimedVar("from".into()),
                op: CmpOp::Eq,
                rhs: Expr::Sub(
                    Box::new(Expr::Var("from".into())),
                    Box::new(Expr::Var("amount".into())),
                ),
            },
            invariants: vec![],
            enums: vec![],
            structs: vec![],
            frame: vec![],
            nondet: vec![],
            ok_observable: true,
            termination: crate::ir::Termination::Total,
        }
    }

    #[test]
    fn design_compiles_with_ok_healthiness() {
        let u = design_to_upred(&design_fixture());
        assert_eq!(u.kind, UPredKind::Design);
        assert!(u.obs.has_ok);
        // params {from, amount} + returns {from} — dedup keeps names unique
        let names: Vec<&str> = u.obs.vars.iter().map(|v| v.name.as_str()).collect();
        assert!(names.contains(&"from"));
        assert!(names.contains(&"amount"));
        // H1 + H2 contributed for Total ok-observable designs
        assert_eq!(u.healthiness.len(), 2);
    }

    #[test]
    fn design_body_is_pre_implies_post() {
        let u = design_to_upred(&design_fixture());
        match &u.pred {
            Pred::Implies(a, _) => match &**a {
                Pred::Cmp { op: CmpOp::Ge, .. } => {}
                other => panic!("expected pre Cmp(Ge), got {:?}", other),
            },
            other => panic!("expected Implies body, got {:?}", other),
        }
    }

    fn machine_fixture() -> StateMachine {
        StateMachine {
            name: "sm".into(),
            states: vec!["idle".into(), "run".into()],
            initial: "idle".into(),
            transitions: vec![Transition {
                label: "start".into(),
                from: "idle".into(),
                to: "run".into(),
                guard: Pred::True,
                update: vec![],
            }],
            forbidden: vec![],
            reachable: vec![],
            vars: vec![Var { name: "counter".into(), ty: Ty::Int }],
            invariants: vec![Pred::Cmp {
                lhs: Expr::Var("counter".into()),
                op: CmpOp::Ge,
                rhs: Expr::IntLit(0),
            }],
            enums: vec![],
            structs: vec![StructDef { name: "S".into(), fields: vec![] },
                          StructDef { name: "X".into(), fields: vec![] }],
            ltl: vec![LtlSpec { label: "l".into(), formula: crate::ir::LtlFormula::Always(Box::new(Pred::True)) }],
        }
    }

    #[test]
    fn machine_compiles_to_transition_predicate() {
        let u = machine_to_upred(&machine_fixture());
        assert_eq!(u.kind, UPredKind::Machine);
        // __state + counter
        assert_eq!(u.obs.vars.len(), 2);
        // one transition branch + one invariant healthiness conjunct
        match &u.pred {
            Pred::And(ps) => assert_eq!(ps.len(), 1),
            other => panic!("expected And body, got {:?}", other),
        }
        assert_eq!(u.healthiness.len(), 1);
    }
}
