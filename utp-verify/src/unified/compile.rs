/// Paradigm IR → UPred compilers (v0.7.0).
///
/// Each compiler maps one paradigm's IR struct onto the unified predicate
/// layer: an observation space plus a predicate body plus healthiness
/// conjuncts. Compilation is structural — no re-encoding of Pred/Expr —
/// so the SMT backend discharges the results with its existing encoders.

use crate::ir::{ConcurrentSystem, Design, Expr, Pred, Protocol, StateMachine, Ty};
use crate::smt::subst_primed_to_var;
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
        machine: None,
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
/// transition relation as a **disjunction of guarded steps**:
///     ⋁_t ( state = idx(t.from) ∧ guard(t) ∧ state' = idx(t.to) ∧ ⋀ update(t) )
/// This is the UTP reactive step-relation reading: each disjunct is one
/// possible step, so restricting a guard (or removing a transition) yields a
/// logically stronger predicate — exactly the subset-of-behaviours ordering
/// refinement needs.  (Encoding the relation as a conjunction of
/// implications instead would treat each implication as a total obligation
/// and would let stricter guards pass vacuously in the wrong direction.)
/// The observation space is {__state} ∪ data vars (∪ their primed forms,
/// which the SMT encoder realises as `x_post`).
///
/// Healthiness conjuncts: the machine's per-state invariants, expressed as
/// guards over the observation space — refinement checks that the impl's
/// transition predicate implies the spec's invariant predicate.
///
/// P0-10: state names must map to SMT integers through ONE canonical order
/// shared by both sides of a refinement. `machine_to_upred` uses the
/// machine's own `states` list; `machine_to_upred_with_order` lets the
/// refinement checker hand in the spec's ordering so that `state = k` means
/// the same NAMED state in both predicates. Comparing raw per-machine
/// indices let a permuted states list break identical machines and let a
/// reversed transition under a permuted list alias the spec's encoding.
pub fn machine_to_upred(m: &StateMachine) -> UPred {
    machine_to_upred_with_order(m, &[])
}

/// Compile a machine with an explicit canonical state ordering (P0-10).
/// Names absent from `state_order` fall back to the machine's own list, so
/// a malformed spec never silently collapses two distinct states onto one
/// index.
pub fn machine_to_upred_with_order(m: &StateMachine, state_order: &[String]) -> UPred {
    let mut vars: Vec<ObsVar> = vec![ObsVar { name: "__state".into(), ty: Ty::Int }];
    for v in &m.vars {
        vars.push(ObsVar { name: v.name.clone(), ty: v.ty.clone() });
    }
    let obs = ObsSpace::new(vars, false);

    // Effective name → index map: caller-supplied canonical order first,
    // then any machine-local names it does not cover.
    let mut effective: Vec<String> = state_order.to_vec();
    for s in &m.states {
        if !effective.iter().any(|x| x == s) {
            effective.push(s.clone());
        }
    }
    let idx_of = |name: &str| -> Option<usize> {
        effective.iter().position(|s| s == name)
    };

    // Step predicate: disjunction of per-transition guarded steps.
    let mut branches: Vec<Pred> = Vec::new();
    for t in &m.transitions {
        let from_idx = idx_of(&t.from).unwrap_or(0) as i64;
        let to_idx   = idx_of(&t.to).unwrap_or(0) as i64;

        // One step: state = from ∧ guard ∧ state' = to ∧ updates.
        let state_is_from = Pred::Cmp {
            lhs: Expr::Var("__state".into()),
            op: crate::ir::CmpOp::Eq,
            rhs: Expr::IntLit(from_idx),
        };
        let state_to_is = Pred::Cmp {
            lhs: Expr::PrimedVar("__state".into()),
            op: crate::ir::CmpOp::Eq,
            rhs: Expr::IntLit(to_idx),
        };
        let mut step_parts = vec![state_is_from, t.guard.clone(), state_to_is];
        step_parts.extend(t.update.iter().cloned());

        branches.push(Pred::And(step_parts));
    }

    let body = match branches.len() {
        0 => Pred::False,      // no transitions ⇒ no steps ⇒ empty behaviour set
        1 => branches.remove(0),
        _ => Pred::Or(branches),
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
        machine: Some(m.clone()),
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

// ---------------------------------------------------------------------------
// ConcurrentSystem → UPred
// ---------------------------------------------------------------------------

/// Compile a concurrent system (interleaving composition of StateMachines)
/// into the unified predicate layer.
///
/// **Observation space** — each component contributes its own state integer
/// variable `__state_<component>` plus the shared data variables in `cs.vars`.
///
/// **Predicate body** — interleaving semantics: exactly one component fires at
/// each step.  For component `c` firing:
///   - `c`'s step predicate holds (the conjunction of its transition implications,
///     rewritten to use `__state_<c>` instead of `__state`).
///   - Every other component's state is unchanged: `__state_<other>' = __state_<other>`.
///
/// **Healthiness** — the system-level joint invariants from `cs.joint_invariants`.
#[allow(dead_code)]
pub fn concurrent_to_upred(cs: &ConcurrentSystem) -> UPred {
    // Build observation space: one __state_<name> per component + shared vars.
    let mut vars: Vec<ObsVar> = Vec::new();
    for comp in &cs.components {
        vars.push(ObsVar {
            name: format!("__state_{}", comp.name),
            ty: Ty::Int,
        });
    }
    for v in &cs.vars {
        if !vars.iter().any(|x| x.name == v.name) {
            vars.push(ObsVar { name: v.name.clone(), ty: v.ty.clone() });
        }
    }
    let obs = ObsSpace::new(vars, false);

    // Build the step predicate for each component and form a disjunction.
    let all_state_names: Vec<String> = cs.components.iter()
        .map(|c| format!("__state_{}", c.name))
        .collect();

    let mut component_steps: Vec<Pred> = Vec::new();
    for (ci, comp) in cs.components.iter().enumerate() {
        let state_var = format!("__state_{}", comp.name);
        let m = &comp.machine;

        // Build the per-transition step predicate with the renamed state var.
        // Uses the same disjunctive-step encoding as machine_to_upred.
        let mut branches: Vec<Pred> = Vec::new();
        for t in &m.transitions {
            let from_idx = m.state_index(&t.from).unwrap_or(0) as i64;
            let to_idx   = m.state_index(&t.to).unwrap_or(0) as i64;

            let state_is_from = Pred::Cmp {
                lhs: Expr::Var(state_var.clone()),
                op: crate::ir::CmpOp::Eq,
                rhs: Expr::IntLit(from_idx),
            };
            let state_to_is = Pred::Cmp {
                lhs: Expr::PrimedVar(state_var.clone()),
                op: crate::ir::CmpOp::Eq,
                rhs: Expr::IntLit(to_idx),
            };
            let mut step_parts = vec![state_is_from, t.guard.clone(), state_to_is];
            step_parts.extend(t.update.iter().cloned());
            branches.push(Pred::And(step_parts));
        }
        let firing_pred = match branches.len() {
            0 => Pred::False,
            1 => branches.remove(0),
            _ => Pred::Or(branches),
        };

        // Stutter conditions: all other components' state vars stay unchanged.
        let mut stutter: Vec<Pred> = Vec::new();
        for (oi, other_state) in all_state_names.iter().enumerate() {
            if oi != ci {
                stutter.push(frame_conjunct(other_state));
            }
        }

        if stutter.is_empty() {
            component_steps.push(firing_pred);
        } else {
            let mut parts = vec![firing_pred];
            parts.extend(stutter);
            component_steps.push(Pred::And(parts));
        }
    }

    let body = match component_steps.len() {
        0 => Pred::True,
        1 => component_steps.remove(0),
        _ => Pred::Or(component_steps),
    };

    let healthiness: Vec<Pred> = cs.joint_invariants.clone();

    // Collect enum/struct definitions from all components.
    let mut all_enums: Vec<crate::ir::EnumDef> = Vec::new();
    let mut all_structs: Vec<crate::ir::StructDef> = Vec::new();
    for comp in &cs.components {
        for e in &comp.machine.enums {
            if !all_enums.iter().any(|x| x.name == e.name) {
                all_enums.push(e.clone());
            }
        }
        for s in &comp.machine.structs {
            if !all_structs.iter().any(|x| x.name == s.name) {
                all_structs.push(s.clone());
            }
        }
    }

    UPred {
        name: cs.name.clone(),
        kind: UPredKind::Concurrent,
        obs,
        returns: vec![],
        pred: body,
        healthiness,
        design: None,
        machine: None,
        enums: all_enums,
        structs: all_structs,
    }
}

// ---------------------------------------------------------------------------
// Protocol → UPred
// ---------------------------------------------------------------------------

/// Compile a two-service Protocol compatibility check into the unified
/// predicate layer.
///
/// **UTP sequential composition compatibility**: producer's postcondition must
/// imply consumer's precondition on the shared interface variables.  Formally:
///     ∀ shared. producer.post(shared) ⇒ consumer.pre(shared)
///
/// We encode this as the implication predicate:
///     `producer.post ⇒ consumer.pre_renamed`
/// where the interface variables' post-state names (from the producer) are
/// renamed to the consumer's pre-state parameter names.
///
/// **Observation space** — union of producer params/returns and consumer
/// params/returns.
///
/// **Healthiness** — empty (compatibility is a single obligation).
#[allow(dead_code)]
pub fn protocol_to_upred(p: &Protocol) -> UPred {
    let mut vars: Vec<ObsVar> = Vec::new();
    for v in &p.producer.params {
        if !vars.iter().any(|x| x.name == v.name) {
            vars.push(ObsVar { name: v.name.clone(), ty: v.ty.clone() });
        }
    }
    for v in &p.producer.returns {
        if !vars.iter().any(|x| x.name == v.name) {
            vars.push(ObsVar { name: v.name.clone(), ty: v.ty.clone() });
        }
    }
    for v in &p.consumer.params {
        if !vars.iter().any(|x| x.name == v.name) {
            vars.push(ObsVar { name: v.name.clone(), ty: v.ty.clone() });
        }
    }
    for v in &p.consumer.returns {
        if !vars.iter().any(|x| x.name == v.name) {
            vars.push(ObsVar { name: v.name.clone(), ty: v.ty.clone() });
        }
    }
    let obs = ObsSpace::new(vars, false);

    // Build a rename map: for each interface variable, map the producer's
    // return name (primed in producer.post) to the corresponding consumer
    // parameter name so the predicate reads consistently.
    // We match by position in p.interface_vars: each entry is a name that
    // appears as a producer return and also as a consumer param.
    let mut rename_map: std::collections::HashMap<String, String> =
        std::collections::HashMap::new();
    for ivar in &p.interface_vars {
        // Producer return named `ivar` → primed → consumer param also `ivar`.
        // If names differ, the caller sets up interface_vars accordingly.
        // Here we simply check if consumer has a param with the same name;
        // if the producer return has a *different* name, we still bind it.
        let prod_ret = p.producer.returns.iter().find(|r| r.name == *ivar);
        let cons_par = p.consumer.params.iter().find(|r| r.name == *ivar);
        if let (Some(pr), Some(cp)) = (prod_ret, cons_par) {
            if pr.name != cp.name {
                rename_map.insert(pr.name.clone(), cp.name.clone());
            }
        }
    }

    // Rename consumer.pre if interface variable names differ.
    let consumer_pre = if rename_map.is_empty() {
        p.consumer.pre.clone()
    } else {
        subst_primed_to_var(&p.consumer.pre, &rename_map)
    };

    // Body: producer.post ⇒ consumer.pre (over the interface vars).
    let body = Pred::Implies(
        Box::new(p.producer.post.clone()),
        Box::new(consumer_pre),
    );

    let all_enums: Vec<crate::ir::EnumDef> = {
        let mut v = p.producer.enums.clone();
        for e in &p.consumer.enums {
            if !v.iter().any(|x| x.name == e.name) { v.push(e.clone()); }
        }
        v
    };
    let all_structs: Vec<crate::ir::StructDef> = {
        let mut v = p.producer.structs.clone();
        for s in &p.consumer.structs {
            if !v.iter().any(|x| x.name == s.name) { v.push(s.clone()); }
        }
        v
    };

    UPred {
        name: p.name.clone(),
        kind: UPredKind::Reactive,
        obs,
        returns: vec![],
        pred: body,
        healthiness: vec![],
        design: None,
        machine: None,
        enums: all_enums,
        structs: all_structs,
    }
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
        // one transition → body is a single And(state_from, guard, state_to, updates)
        // (the disjunctive encoding for a single branch elides the Or wrapper)
        match &u.pred {
            Pred::And(ps) => assert!(ps.len() >= 2,
                "step predicate must have at least state_from + state_to parts"),
            other => panic!("expected And body for single transition, got {:?}", other),
        }
        assert_eq!(u.healthiness.len(), 1);
        // v0.10.0: the machine IR rides along for the strengthened
        // Machine ⊑ Machine initial/forbidden obligations.
        assert!(u.machine.is_some(), "machine_to_upred must carry the machine IR");
    }

    // -----------------------------------------------------------------------
    // ConcurrentSystem → UPred
    // -----------------------------------------------------------------------

    fn concurrent_fixture() -> crate::ir::ConcurrentSystem {
        use crate::ir::{MachineComponent, Transition};
        let comp = |name: &str, states: Vec<&str>, from: &str, to: &str| MachineComponent {
            name: name.into(),
            machine: StateMachine {
                name: format!("{}_sm", name),
                states: states.iter().map(|s| s.to_string()).collect(),
                initial: states[0].into(),
                transitions: vec![Transition {
                    label: "go".into(),
                    from: from.into(),
                    to: to.into(),
                    guard: Pred::True,
                    update: vec![],
                }],
                forbidden: vec![],
                reachable: vec![],
                vars: vec![],
                invariants: vec![],
                enums: vec![],
                structs: vec![],
                ltl: vec![],
            },
        };
        crate::ir::ConcurrentSystem {
            name: "cs".into(),
            components: vec![
                comp("alpha", vec!["a0", "a1"], "a0", "a1"),
                comp("beta",  vec!["b0", "b1"], "b0", "b1"),
            ],
            vars: vec![Var { name: "shared".into(), ty: Ty::Int }],
            joint_invariants: vec![Pred::Cmp {
                lhs: Expr::Var("shared".into()),
                op: CmpOp::Ge,
                rhs: Expr::IntLit(0),
            }],
        }
    }

    #[test]
    fn concurrent_to_upred_obs_space_contains_all_component_states() {
        let u = concurrent_to_upred(&concurrent_fixture());
        assert_eq!(u.kind, UPredKind::Concurrent);
        let names: Vec<&str> = u.obs.vars.iter().map(|v| v.name.as_str()).collect();
        assert!(names.contains(&"__state_alpha"),
            "per-component state var missing: {:?}", names);
        assert!(names.contains(&"__state_beta"),
            "per-component state var missing: {:?}", names);
        assert!(names.contains(&"shared"),
            "shared data var missing: {:?}", names);
        assert!(!names.contains(&"__state"),
            "un-namespaced __state must not leak into the concurrent space");
        assert_eq!(u.obs.vars.len(), 3);
    }

    #[test]
    fn concurrent_to_upred_body_is_or_of_step_predicates() {
        let u = concurrent_to_upred(&concurrent_fixture());
        // Two components ⇒ the interleaving body is a disjunction of the two
        // per-component step predicates (each conjoined with the other's
        // stutter/frame conjunct).
        match &u.pred {
            Pred::Or(disjuncts) => {
                assert_eq!(disjuncts.len(), 2,
                    "two components must yield two interleaving disjuncts");
                for d in disjuncts {
                    // firing predicate ∧ stutter conjunct(s)
                    match d {
                        Pred::And(parts) => assert_eq!(parts.len(), 2,
                            "each disjunct = own step ∧ other's stutter"),
                        other => panic!("expected And disjunct, got {:?}", other),
                    }
                }
            }
            other => panic!("expected Or body, got {:?}", other),
        }
        // joint invariants ride along as healthiness conjuncts
        assert_eq!(u.healthiness.len(), 1);
    }

    // -----------------------------------------------------------------------
    // Protocol → UPred
    // -----------------------------------------------------------------------

    fn protocol_fixture() -> crate::ir::Protocol {
        crate::ir::Protocol {
            name: "proto".into(),
            producer: Design {
                name: "producer".into(),
                params: vec![Var { name: "req".into(), ty: Ty::Int }],
                returns: vec![Var { name: "resp".into(), ty: Ty::Int }],
                pre: Pred::Cmp {
                    lhs: Expr::Var("req".into()),
                    op: CmpOp::Ge,
                    rhs: Expr::IntLit(0),
                },
                post: Pred::Cmp {
                    lhs: Expr::PrimedVar("resp".into()),
                    op: CmpOp::Ge,
                    rhs: Expr::IntLit(1),
                },
                invariants: vec![], enums: vec![], structs: vec![],
                frame: vec![], nondet: vec![],
                ok_observable: false,
                termination: crate::ir::Termination::Total,
            },
            consumer: Design {
                name: "consumer".into(),
                params: vec![Var { name: "resp".into(), ty: Ty::Int }],
                returns: vec![Var { name: "done".into(), ty: Ty::Int }],
                pre: Pred::Cmp {
                    lhs: Expr::Var("resp".into()),
                    op: CmpOp::Ge,
                    rhs: Expr::IntLit(1),
                },
                post: Pred::Cmp {
                    lhs: Expr::PrimedVar("done".into()),
                    op: CmpOp::Eq,
                    rhs: Expr::IntLit(1),
                },
                invariants: vec![], enums: vec![], structs: vec![],
                frame: vec![], nondet: vec![],
                ok_observable: false,
                termination: crate::ir::Termination::Total,
            },
            interface_vars: vec!["resp".into()],
        }
    }

    #[test]
    fn protocol_to_upred_obs_has_producer_and_consumer_vars() {
        let u = protocol_to_upred(&protocol_fixture());
        assert_eq!(u.kind, UPredKind::Reactive);
        let names: Vec<&str> = u.obs.vars.iter().map(|v| v.name.as_str()).collect();
        // producer params/returns: req, resp; consumer params/returns: resp, done
        assert!(names.contains(&"req"),  "producer param missing: {:?}", names);
        assert!(names.contains(&"resp"), "interface var missing: {:?}", names);
        assert!(names.contains(&"done"), "consumer return missing: {:?}", names);
        // deduplicated resp keeps the space at 3 vars
        assert_eq!(u.obs.vars.len(), 3);
        // body: Implies(producer.post, consumer.pre)
        match &u.pred {
            Pred::Implies(_, rhs) => match &**rhs {
                Pred::Cmp { op: CmpOp::Ge, .. } => {}
                other => panic!("expected consumer pre Cmp(Ge), got {:?}", other),
            },
            other => panic!("expected Implies body, got {:?}", other),
        }
        assert!(u.healthiness.is_empty(), "protocol compiles with no healthiness conjuncts");
    }
}
