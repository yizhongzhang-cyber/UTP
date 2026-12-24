/// End-to-end integration tests for the unified predicate layer.
///
/// These tests call Z3 (via SmtChecker) and therefore require the z3
/// binary to be on PATH or at UTP_Z3. They are gated behind a feature
/// flag so `cargo test` in CI can skip them when z3 is unavailable:
///
///   cargo test --features z3_integration
///
/// Run locally (z3 on PATH):
///   cargo test unified_refine_
///
/// Each test encodes a concrete Design or StateMachine, compiles it to
/// UPred, and verifies the refinement direction is semantically correct.

#[cfg(test)]
#[cfg(feature = "z3_integration")]
mod unified_refine_integration {
    use crate::ir::{CmpOp, Design, Expr, Pred, Termination, Ty, Var};
    use crate::smt::SmtChecker;
    use crate::unified::compile::design_to_upred;
    use crate::unified::refine::check_unified_refinement;

    fn checker() -> SmtChecker { SmtChecker::new() }

    fn int_param(n: &str) -> Var { Var { name: n.into(), ty: Ty::Int } }
    fn int_ret(n: &str)   -> Var { Var { name: n.into(), ty: Ty::Int } }

    fn cmp(lhs: Expr, op: CmpOp, rhs: Expr) -> Pred {
        Pred::Cmp { lhs, op, rhs }
    }

    fn var(n: &str)   -> Expr { Expr::Var(n.into()) }
    fn pvar(n: &str)  -> Expr { Expr::PrimedVar(n.into()) }
    fn int(n: i64)    -> Expr { Expr::IntLit(n) }

    // -----------------------------------------------------------------------
    // Fixture: abstract spec — x >= 0 ⊢ r' >= 0
    // -----------------------------------------------------------------------
    fn spec_nonneg() -> Design {
        Design {
            name: "spec_nonneg".into(),
            params: vec![int_param("x")],
            returns: vec![int_ret("r")],
            pre: cmp(var("x"), CmpOp::Ge, int(0)),
            post: cmp(pvar("r"), CmpOp::Ge, int(0)),
            invariants: vec![],
            enums: vec![], structs: vec![], frame: vec![], nondet: vec![],
            ok_observable: false, termination: Termination::Total,
        }
    }

    // -----------------------------------------------------------------------
    // Fixture: concrete impl — x >= 0 ⊢ r' = x  (identity)
    // -----------------------------------------------------------------------
    fn impl_identity() -> Design {
        Design {
            name: "impl_identity".into(),
            params: vec![int_param("x")],
            returns: vec![int_ret("r")],
            pre: cmp(var("x"), CmpOp::Ge, int(0)),
            post: cmp(pvar("r"), CmpOp::Eq, var("x")),
            invariants: vec![],
            enums: vec![], structs: vec![], frame: vec![], nondet: vec![],
            ok_observable: false, termination: Termination::Total,
        }
    }

    // -----------------------------------------------------------------------
    // Fixture: buggy impl — True ⊢ r' = -1  (always negative)
    // -----------------------------------------------------------------------
    fn impl_always_neg() -> Design {
        Design {
            name: "impl_always_neg".into(),
            params: vec![int_param("x")],
            returns: vec![int_ret("r")],
            pre: Pred::True,
            post: cmp(pvar("r"), CmpOp::Eq, int(-1)),
            invariants: vec![],
            enums: vec![], structs: vec![], frame: vec![], nondet: vec![],
            ok_observable: false, termination: Termination::Total,
        }
    }

    // -----------------------------------------------------------------------
    // Fixture: weaker impl — True ⊢ r' >= -1  (weaker post than spec)
    // -----------------------------------------------------------------------
    fn impl_weaker_post() -> Design {
        Design {
            name: "impl_weaker_post".into(),
            params: vec![int_param("x")],
            returns: vec![int_ret("r")],
            pre: Pred::True,
            post: cmp(pvar("r"), CmpOp::Ge, int(-1)),
            invariants: vec![],
            enums: vec![], structs: vec![], frame: vec![], nondet: vec![],
            ok_observable: false, termination: Termination::Total,
        }
    }

    // -----------------------------------------------------------------------
    // Fixture: stronger pre impl — x >= 10 ⊢ r' = x  (pre stronger, ok)
    // -----------------------------------------------------------------------
    fn impl_stronger_pre() -> Design {
        Design {
            name: "impl_stronger_pre".into(),
            params: vec![int_param("x")],
            returns: vec![int_ret("r")],
            pre: cmp(var("x"), CmpOp::Ge, int(10)),
            post: cmp(pvar("r"), CmpOp::Eq, var("x")),
            invariants: vec![],
            enums: vec![], structs: vec![], frame: vec![], nondet: vec![],
            ok_observable: false, termination: Termination::Total,
        }
    }

    // -----------------------------------------------------------------------
    // Test: identity impl refines nonneg spec  → should HOLD
    // -----------------------------------------------------------------------
    #[test]
    fn identity_refines_nonneg_spec() {
        // spec_nonneg ⊑ impl_identity:
        //   impl pre = x>=0 = spec pre  ✓ (spec.pre ⇒ imp.pre)
        //   impl post = r'=x ⇒ r'>=0   ✓ when x>=0
        let c = checker();
        let spec = design_to_upred(&spec_nonneg());
        let imp  = design_to_upred(&impl_identity());
        let r = check_unified_refinement(&spec, &imp, &c).unwrap();
        assert!(r.is_valid(),
            "identity impl (r'=x, x>=0) must refine nonneg spec (r'>=0)");
    }

    // -----------------------------------------------------------------------
    // Test: always-negative impl does NOT refine spec → should FAIL
    // -----------------------------------------------------------------------
    #[test]
    fn always_neg_does_not_refine_nonneg_spec() {
        // impl_always_neg: pre=True, post=r'=-1
        // spec.pre ⇒ imp.pre  holds (x>=0 ⇒ True)
        // but imp.semantic ⇒ spec.semantic fails: r'=-1 does not satisfy r'>=0
        let c = checker();
        let spec = design_to_upred(&spec_nonneg());
        let imp  = design_to_upred(&impl_always_neg());
        let r = check_unified_refinement(&spec, &imp, &c).unwrap();
        assert!(!r.is_valid(),
            "always-negative impl (r'=-1) must NOT refine nonneg spec (r'>=0)");
    }

    // -----------------------------------------------------------------------
    // Test: weaker-post impl does NOT refine spec → should FAIL
    // -----------------------------------------------------------------------
    #[test]
    fn weaker_post_does_not_refine_spec() {
        // impl post = r'>=-1 is weaker than spec post = r'>=0
        let c = checker();
        let spec = design_to_upred(&spec_nonneg());
        let imp  = design_to_upred(&impl_weaker_post());
        let r = check_unified_refinement(&spec, &imp, &c).unwrap();
        assert!(!r.is_valid(),
            "impl with r'>=-1 must NOT refine spec with r'>=0 (weaker post)");
    }

    // -----------------------------------------------------------------------
    // Test: stronger-pre impl DOES refine spec → should HOLD
    // -----------------------------------------------------------------------
    #[test]
    fn stronger_pre_refines_spec() {
        // impl pre = x>=10 is stronger than spec pre = x>=0
        // UTP: spec.pre ⊢ imp.pre  means  x>=0 ⇒ x>=10 — this FAILS
        // So stronger_pre does NOT refine the spec.
        let c = checker();
        let spec = design_to_upred(&spec_nonneg());
        let imp  = design_to_upred(&impl_stronger_pre());
        let r = check_unified_refinement(&spec, &imp, &c).unwrap();
        assert!(!r.is_valid(),
            "impl with pre x>=10 must NOT refine spec with pre x>=0 (pre too strong)");
    }

    // -----------------------------------------------------------------------
    // Test: self-refinement always holds  → should HOLD
    // -----------------------------------------------------------------------
    #[test]
    fn self_refinement_holds() {
        let c = checker();
        let u = design_to_upred(&spec_nonneg());
        let r = check_unified_refinement(&u, &u, &c).unwrap();
        assert!(r.is_valid(), "every spec refines itself");
    }

    // -----------------------------------------------------------------------
    // Test: return variable renaming — same semantics, different names
    // -----------------------------------------------------------------------
    #[test]
    fn return_rename_refinement_holds() {
        // spec returns "r", impl returns "result" — same semantics
        // Without subst_primed alignment these are independent SMT constants
        // and the check would spuriously fail.
        let spec = spec_nonneg(); // returns: r
        let imp = Design {
            name: "impl_renamed".into(),
            params: vec![int_param("x")],
            returns: vec![int_ret("result")], // different name
            pre: cmp(var("x"), CmpOp::Ge, int(0)),
            post: cmp(pvar("result"), CmpOp::Eq, var("x")),
            invariants: vec![],
            enums: vec![], structs: vec![], frame: vec![], nondet: vec![],
            ok_observable: false, termination: Termination::Total,
        };
        let c = checker();
        let su = design_to_upred(&spec);
        let iu = design_to_upred(&imp);
        let r = check_unified_refinement(&su, &iu, &c).unwrap();
        assert!(r.is_valid(),
            "return rename must not break refinement — subst_primed must align them");
    }

    // -----------------------------------------------------------------------
    // Test: ok-observable design self-refines
    // -----------------------------------------------------------------------
    #[test]
    fn ok_observable_self_refinement_holds() {
        let d = Design {
            name: "ok_transfer".into(),
            params: vec![int_param("bal"), int_param("amt")],
            returns: vec![int_ret("bal")],
            pre: Pred::And(vec![
                cmp(var("bal"), CmpOp::Ge, var("amt")),
                cmp(var("amt"), CmpOp::Ge, int(0)),
            ]),
            post: cmp(pvar("bal"), CmpOp::Eq,
                Expr::Sub(Box::new(var("bal")), Box::new(var("amt")))),
            invariants: vec![cmp(pvar("bal"), CmpOp::Ge, int(0))],
            enums: vec![], structs: vec![], frame: vec![], nondet: vec![],
            ok_observable: true, termination: Termination::Total,
        };
        let c = checker();
        let u = design_to_upred(&d);
        let r = check_unified_refinement(&u, &u, &c).unwrap();
        assert!(r.is_valid(),
            "ok-observable design must self-refine");
    }

    // =======================================================================
    // Regression: unified refine must not be weaker than the legacy refine.
    // These mirror examples/transfer_req_spec.json vs the correct/buggy
    // implementation pairs used by the CI acceptance commands.
    // =======================================================================

    fn transfer_spec() -> Design {
        // Mirrors examples/transfer_req_spec.json (invariants included).
        Design {
            name: "transfer".into(),
            params: vec![
                int_param("from_balance"),
                int_param("to_balance"),
                int_param("amount"),
            ],
            returns: vec![int_ret("new_from"), int_ret("new_to")],
            pre: Pred::And(vec![
                cmp(var("from_balance"), CmpOp::Ge, int(0)),
                cmp(var("to_balance"),   CmpOp::Ge, int(0)),
                cmp(var("amount"),       CmpOp::Ge, int(0)),
                cmp(var("amount"),       CmpOp::Le, var("from_balance")),
            ]),
            post: Pred::And(vec![
                cmp(pvar("new_from"), CmpOp::Eq,
                    Expr::Sub(Box::new(var("from_balance")), Box::new(var("amount")))),
                cmp(pvar("new_to"), CmpOp::Eq,
                    Expr::Add(Box::new(var("to_balance")), Box::new(var("amount")))),
                cmp(pvar("new_from"), CmpOp::Ge, int(0)),
                cmp(pvar("new_to"),   CmpOp::Ge, int(0)),
                cmp(Expr::Add(Box::new(pvar("new_from")), Box::new(pvar("new_to"))),
                    CmpOp::Eq,
                    Expr::Add(Box::new(var("from_balance")), Box::new(var("to_balance")))),
            ]),
            invariants: vec![
                cmp(pvar("new_from"), CmpOp::Ge, int(0)),
                cmp(pvar("new_to"),   CmpOp::Ge, int(0)),
                cmp(Expr::Add(Box::new(pvar("new_from")), Box::new(pvar("new_to"))),
                    CmpOp::Eq,
                    Expr::Add(Box::new(var("from_balance")), Box::new(var("to_balance")))),
            ],
            enums: vec![], structs: vec![], frame: vec![], nondet: vec![],
            ok_observable: false, termination: Termination::Total,
        }
    }

    fn transfer_impl_correct() -> Design {
        // Mirrors examples/transfer_impl_correct.json: same guarded post.
        transfer_spec_post_only(true)
    }

    fn transfer_impl_buggy() -> Design {
        // Mirrors examples/transfer_impl_buggy.json: pre = True (missing the
        // balance check) and post keeps only the two assignments.  The legacy
        // refine command rejects this implementation; the unified layer must
        // reject it too.
        transfer_spec_post_only(false)
    }

    fn transfer_spec_post_only(correct: bool) -> Design {
        let pre = if correct {
            Pred::And(vec![
                cmp(var("from_balance"), CmpOp::Ge, int(0)),
                cmp(var("to_balance"),   CmpOp::Ge, int(0)),
                cmp(var("amount"),       CmpOp::Ge, int(0)),
                cmp(var("amount"),       CmpOp::Le, var("from_balance")),
            ])
        } else {
            Pred::True  // buggy: guard dropped
        };
        Design {
            name: if correct { "transfer_impl_correct".into() } else { "transfer_buggy_impl".into() },
            params: vec![
                int_param("from_balance"),
                int_param("to_balance"),
                int_param("amount"),
            ],
            returns: vec![int_ret("new_from"), int_ret("new_to")],
            pre,
            post: Pred::And(vec![
                cmp(pvar("new_from"), CmpOp::Eq,
                    Expr::Sub(Box::new(var("from_balance")), Box::new(var("amount")))),
                cmp(pvar("new_to"), CmpOp::Eq,
                    Expr::Add(Box::new(var("to_balance")), Box::new(var("amount")))),
            ]),
            invariants: vec![],
            enums: vec![], structs: vec![], frame: vec![], nondet: vec![],
            ok_observable: false, termination: Termination::Total,
        }
    }

    #[test]
    fn transfer_correct_refines_req() {
        let c = checker();
        let spec = design_to_upred(&transfer_spec());
        let imp  = design_to_upred(&transfer_impl_correct());
        let r = check_unified_refinement(&spec, &imp, &c).unwrap();
        assert!(r.is_valid(),
            "correct transfer impl must refine the transfer requirement spec");
    }

    #[test]
    fn transfer_buggy_does_not_refine_req() {
        // Missing-guard regression: pre=True drops the balance check.  The
        // unified layer must reject this exactly like the legacy refine.
        let c = checker();
        let spec = design_to_upred(&transfer_spec());
        let imp  = design_to_upred(&transfer_impl_buggy());
        let r = check_unified_refinement(&spec, &imp, &c).unwrap();
        assert!(!r.is_valid(),
            "buggy transfer impl (pre=True, missing balance guard) must NOT refine the spec");
    }

    #[test]
    fn invariant_break_does_not_refine() {
        // Spec carries the sum-conservation invariant; the impl's post
        // satisfies its own constraints but breaks the invariant: it leaks
        // one unit of balance (new_from + new_to = from + to - 1).
        let spec = transfer_spec();
        let imp = Design {
            name: "transfer_leaky".into(),
            params: vec![
                int_param("from_balance"),
                int_param("to_balance"),
                int_param("amount"),
            ],
            returns: vec![int_ret("new_from"), int_ret("new_to")],
            pre: Pred::And(vec![
                cmp(var("from_balance"), CmpOp::Ge, int(0)),                cmp(var("to_balance"),   CmpOp::Ge, int(0)),
                cmp(var("amount"),       CmpOp::Ge, int(0)),
                cmp(var("amount"),       CmpOp::Le, var("from_balance")),
            ]),
            post: Pred::And(vec![
                cmp(pvar("new_from"), CmpOp::Eq,
                    Expr::Sub(
                        Box::new(Expr::Sub(
                            Box::new(var("from_balance")),
                            Box::new(var("amount")))),
                        Box::new(int(1)))),
                cmp(pvar("new_to"), CmpOp::Eq,
                    Expr::Add(Box::new(var("to_balance")), Box::new(var("amount")))),
            ]),
            invariants: vec![],
            enums: vec![], structs: vec![], frame: vec![], nondet: vec![],
            ok_observable: false, termination: Termination::Total,
        };
        let c = checker();
        let su = design_to_upred(&spec);
        let iu = design_to_upred(&imp);
        let r = check_unified_refinement(&su, &iu, &c).unwrap();
        assert!(!r.is_valid(),
            "impl whose post satisfies its own clauses but breaks the spec invariant must NOT refine the spec");
    }

    // =======================================================================
    // B — Enum/Struct: enums must be declared in the SMT script.
    // These tests use the predicate-implication fallback path (they are
    // non-Design ⊑ non-Design via a machine, or they explicitly test the
    // merged enum declaration).  An enum constant in a predicate that is
    // never declared causes Z3 to return an error or a spurious result.
    // =======================================================================

    #[test]
    fn enum_design_self_refines() {
        // A Design whose params/post reference an enum constant must still
        // self-refine; the enum declaration must reach check_refinement.
        use crate::ir::EnumDef;
        let status_enum = EnumDef {
            name: "OrderStatus".into(),
            variants: vec!["Pending".into(), "Paid".into(), "Shipped".into()],
        };
        // param: status : OrderStatus; post: status' = Paid
        let d = Design {
            name: "confirm_order".into(),
            params: vec![Var { name: "status".into(),
                ty: Ty::EnumT { name: "OrderStatus".into() } }],
            returns: vec![Var { name: "status".into(),
                ty: Ty::EnumT { name: "OrderStatus".into() } }],
            pre: cmp(
                Expr::EnumVal { ty: "OrderStatus".into(), variant: "Pending".into() },
                CmpOp::Eq,
                Expr::Var("status".into()),
            ),
            post: cmp(
                Expr::PrimedVar("status".into()),
                CmpOp::Eq,
                Expr::EnumVal { ty: "OrderStatus".into(), variant: "Paid".into() },
            ),
            invariants: vec![],
            enums: vec![status_enum],
            structs: vec![], frame: vec![], nondet: vec![],
            ok_observable: false, termination: Termination::Total,
        };
        let c = checker();
        let u = design_to_upred(&d);
        let r = check_unified_refinement(&u, &u, &c).unwrap();
        assert!(r.is_valid(),
            "enum-typed design must self-refine; enum constants must be declared in the SMT query");
    }

    #[test]
    fn enum_design_wrong_post_does_not_refine() {
        // Spec: pre=Pending, post=status'=Paid
        // Impl: pre=Pending, post=status'=Shipped  — wrong transition
        use crate::ir::{EnumDef};
        let status_enum = || EnumDef {
            name: "OrderStatus".into(),
            variants: vec!["Pending".into(), "Paid".into(), "Shipped".into()],
        };
        fn enum_cmp(lhs: Expr, rhs: Expr) -> Pred {
            Pred::Cmp { lhs, op: CmpOp::Eq, rhs }
        }
        let make = |variant: &str, name: &str| Design {
            name: name.into(),
            params: vec![Var { name: "status".into(),
                ty: Ty::EnumT { name: "OrderStatus".into() } }],
            returns: vec![Var { name: "status".into(),
                ty: Ty::EnumT { name: "OrderStatus".into() } }],
            pre: enum_cmp(
                Expr::EnumVal { ty: "OrderStatus".into(), variant: "Pending".into() },
                Expr::Var("status".into()),
            ),
            post: enum_cmp(
                Expr::PrimedVar("status".into()),
                Expr::EnumVal { ty: "OrderStatus".into(), variant: variant.into() },
            ),
            invariants: vec![],
            enums: vec![status_enum()],
            structs: vec![], frame: vec![], nondet: vec![],
            ok_observable: false, termination: Termination::Total,
        };
        let spec = make("Paid", "confirm_spec");
        let imp  = make("Shipped", "confirm_wrong");
        let c = checker();
        let su = design_to_upred(&spec);
        let iu = design_to_upred(&imp);
        let r = check_unified_refinement(&su, &iu, &c).unwrap();
        assert!(!r.is_valid(),
            "impl transitioning to Shipped must NOT refine spec that requires Paid");
    }

    // =======================================================================
    // A — Machine ⊑ Machine: strengthened initial/forbidden checks
    // =======================================================================

    fn simple_machine(name: &str, initial: &str, forbidden: Vec<&str>) -> crate::ir::StateMachine {
        use crate::ir::{Transition, Var};
        crate::ir::StateMachine {
            name: name.into(),
            states: vec!["s0".into(), "s1".into(), "s2".into()],
            initial: initial.into(),
            transitions: vec![Transition {
                label: "step".into(),
                from: "s0".into(),
                to: "s1".into(),
                guard: Pred::True,
                update: vec![],
            }],
            forbidden: forbidden.into_iter().map(|s| s.to_string()).collect(),
            reachable: vec![],
            vars: vec![Var { name: "x".into(), ty: Ty::Int }],
            invariants: vec![],
            enums: vec![],
            structs: vec![],
            ltl: vec![],
        }
    }

    fn strict_guard_machine(name: &str) -> crate::ir::StateMachine {
        use crate::ir::{Transition, Var};
        // Stricter guard on the s0 → s1 transition: x >= 0
        crate::ir::StateMachine {
            name: name.into(),
            states: vec!["s0".into(), "s1".into(), "s2".into()],
            initial: "s0".into(),
            transitions: vec![Transition {
                label: "step".into(),
                from: "s0".into(),
                to: "s1".into(),
                guard: Pred::Cmp {
                    lhs: Expr::Var("x".into()),
                    op: CmpOp::Ge,
                    rhs: Expr::IntLit(0),
                },
                update: vec![],
            }],
            forbidden: vec!["s2".into()],
            reachable: vec![],
            vars: vec![Var { name: "x".into(), ty: Ty::Int }],
            invariants: vec![],
            enums: vec![],
            structs: vec![],
            ltl: vec![],
        }
    }

    // -----------------------------------------------------------------------
    // Test: machine self-refines → HOLD
    // -----------------------------------------------------------------------
    #[test]
    fn machine_self_refines() {
        let c = checker();
        let m  = simple_machine("m", "s0", vec!["s2"]);
        let mu = crate::unified::compile::machine_to_upred(&m);
        let r  = check_unified_refinement(&mu, &mu, &c).unwrap();
        assert!(r.is_valid(), "every machine must refine itself");
    }

    // -----------------------------------------------------------------------
    // Test: different initial state → FAIL
    // -----------------------------------------------------------------------
    #[test]
    fn machine_different_initial_does_not_refine() {
        let c    = checker();
        let spec = simple_machine("spec", "s0", vec![]);
        let imp  = simple_machine("imp",  "s1", vec![]); // different initial
        let su   = crate::unified::compile::machine_to_upred(&spec);
        let iu   = crate::unified::compile::machine_to_upred(&imp);
        let r    = check_unified_refinement(&su, &iu, &c).unwrap();
        assert!(!r.is_valid(),
            "machine with different initial state must NOT refine the spec");
        assert!(
            r.healthiness_notes.iter().any(|n| n.contains("initial")),
            "must report initial-state mismatch in healthiness notes: {:?}",
            r.healthiness_notes,
        );
    }

    // -----------------------------------------------------------------------
    // Test: impl missing a spec-forbidden state → FAIL
    // -----------------------------------------------------------------------
    #[test]
    fn machine_missing_forbidden_does_not_refine() {
        let c    = checker();
        let spec = simple_machine("spec", "s0", vec!["s2"]); // s2 is forbidden
        let imp  = simple_machine("imp",  "s0", vec![]);     // imp allows s2
        let su   = crate::unified::compile::machine_to_upred(&spec);
        let iu   = crate::unified::compile::machine_to_upred(&imp);
        let r    = check_unified_refinement(&su, &iu, &c).unwrap();
        assert!(!r.is_valid(),
            "impl that does not forbid spec-forbidden state s2 must NOT refine the spec");
        assert!(
            r.healthiness_notes.iter().any(|n| n.contains("forbidden")),
            "must report forbidden-state violation in healthiness notes: {:?}",
            r.healthiness_notes,
        );
    }

    // -----------------------------------------------------------------------
    // Test: impl with stricter guard on a transition → HOLD
    // -----------------------------------------------------------------------
    #[test]
    fn machine_stricter_guard_refines() {
        // spec: s0 →(True)→ s1; forbidden: s2
        // imp : s0 →(x>=0)→ s1; forbidden: s2 (same or more)
        // Stricter guard means imp fires fewer transitions ⊆ spec's behaviours:
        // imp's step predicate implies spec's step predicate.
        let c    = checker();
        let spec = simple_machine("spec", "s0", vec!["s2"]);
        let imp  = strict_guard_machine("imp");
        let su   = crate::unified::compile::machine_to_upred(&spec);
        let iu   = crate::unified::compile::machine_to_upred(&imp);
        let r    = check_unified_refinement(&su, &iu, &c).unwrap();
        assert!(r.is_valid(),
            "machine with strictly guarded transition (x>=0) and same forbidden set \
             must refine the spec (True-guarded, same forbidden)");
    }

    // =======================================================================
    // D1 regression: ok-observable pairs must NOT get a vacuous unified
    // refinement query. The legacy unified block encoded obligations as
    // UNSAT(conj ∧ ¬True) — trivially unsat, so any impl passed.
    // =======================================================================

    fn ok_design(name: &str, post_rhs: i64) -> Design {
        Design {
            name: name.into(),
            params: vec![int_param("x")],
            returns: vec![int_ret("r")],
            pre: cmp(var("x"), CmpOp::Ge, int(0)),
            post: cmp(pvar("r"), CmpOp::Eq, int(post_rhs)),
            invariants: vec![],
            enums: vec![], structs: vec![], frame: vec![], nondet: vec![],
            ok_observable: true, termination: Termination::Total,
        }
    }

    #[test]
    fn ok_observable_wrong_post_does_not_refine() {
        // D1 repro: both sides ok_observable=true. spec post r'=1,
        // impl post r'=2 under the same pre — must NOT refine. The vacuous
        // unified query previously let this pass.
        let c    = checker();
        let spec = design_to_upred(&ok_design("s", 1));
        let imp  = design_to_upred(&ok_design("i", 2));
        let r    = check_unified_refinement(&spec, &imp, &c).unwrap();
        assert!(!r.is_valid(),
            "impl with r'=2 must NOT refine spec with r'=1 when both declare ok_observable (D1)");
    }

    #[test]
    fn ok_observable_missing_guard_does_not_refine() {
        // D1 repro (transfer form): both sides ok_observable=true; the impl
        // drops the balance guard. The vacuous unified query previously
        // masked the failing invariant obligation.
        let mut spec = transfer_spec();
        spec.ok_observable = true;
        let mut imp = transfer_impl_buggy();
        imp.ok_observable = true;
        let c  = checker();
        let su = design_to_upred(&spec);
        let iu = design_to_upred(&imp);
        let r  = check_unified_refinement(&su, &iu, &c).unwrap();
        assert!(!r.is_valid(),
            "guard-dropping impl must NOT refine the transfer spec when both declare ok_observable (D1)");
    }

    #[test]
    fn ok_observable_correct_impl_refines() {
        // Positive control alongside the D1 regressions: a genuinely correct
        // ok-observable impl must still refine the ok-observable spec.
        // (Restored 2026-12-24: this test was accidentally dropped from the
        // tail of the file when the P0-10 machine tests were appended.)
        let mut spec = transfer_spec();
        spec.ok_observable = true;
        let mut imp = transfer_impl_correct();
        imp.ok_observable = true;
        let c  = checker();
        let su = design_to_upred(&spec);
        let iu = design_to_upred(&imp);
        let r  = check_unified_refinement(&su, &iu, &c).unwrap();
        assert!(r.is_valid(),
            "correct transfer impl must refine the spec when both declare ok_observable");
    }

    // =======================================================================
    // P0-10: machine refinement must match states BY NAME, not by index.
    // spec: pay → ship (Idle→WaitPayment→Shipped)
    // impl "ship first": Idle→Shipped→WaitPayment (reversed transition order)
    //   must FAIL — semantically wrong regardless of list order.
    // impl "reordered states list": same transitions, states just permuted
    //   must PASS — identical semantics, different list ordering.
    // =======================================================================

    fn payment_spec_machine(name: &str, state_order: &[&str]) -> crate::ir::StateMachine {
        // Spec: Idle --(pay)--> WaitPayment --(ship)--> Shipped
        // The spec's canonical business logic: pay BEFORE ship.
        use crate::ir::Transition;
        crate::ir::StateMachine {
            name: name.into(),
            states: state_order.iter().map(|s| s.to_string()).collect(),
            initial: "Idle".into(),
            transitions: vec![
                Transition {
                    label: "pay".into(),
                    from: "Idle".into(),
                    to: "WaitPayment".into(),
                    guard: Pred::True,
                    update: vec![],
                },
                Transition {
                    label: "ship".into(),
                    from: "WaitPayment".into(),
                    to: "Shipped".into(),
                    guard: Pred::True,
                    update: vec![],
                },
            ],
            forbidden: vec![],
            reachable: vec![],
            vars: vec![],
            invariants: vec![],
            enums: vec![],
            structs: vec![],
            ltl: vec![],
        }
    }

    fn ship_first_machine(name: &str) -> crate::ir::StateMachine {
        // Impl "ship before pay": Idle --(ship)--> WaitPayment --(pay)--> Shipped
        // This reverses the economic logic: goods leave before payment arrives.
        use crate::ir::Transition;
        crate::ir::StateMachine {
            name: name.into(),
            states: vec!["Idle".into(), "WaitPayment".into(), "Shipped".into()],
            initial: "Idle".into(),
            transitions: vec![
                Transition {
                    label: "ship".into(),
                    from: "Idle".into(),
                    to: "Shipped".into(),
                    guard: Pred::True,
                    update: vec![],
                },
                Transition {
                    label: "pay".into(),
                    from: "WaitPayment".into(),
                    to: "Shipped".into(),
                    guard: Pred::True,
                    update: vec![],
                },
            ],
            forbidden: vec![],
            reachable: vec![],
            vars: vec![],
            invariants: vec![],
            enums: vec![],
            structs: vec![],
            ltl: vec![],
        }
    }

    // -----------------------------------------------------------------------
    // P0-10 test 1: "ship before pay" impl must FAIL to refine "pay before ship" spec
    // -----------------------------------------------------------------------
    #[test]
    fn p10_ship_before_pay_does_not_refine_spec() {
        let c    = checker();
        let spec = payment_spec_machine("spec", &["Idle", "WaitPayment", "Shipped"]);
        let imp  = ship_first_machine("ship_first");
        let su   = crate::unified::compile::machine_to_upred(&spec);
        let iu   = crate::unified::compile::machine_to_upred(&imp);
        let r    = check_unified_refinement(&su, &iu, &c).unwrap();
        assert!(!r.is_valid(),
            "impl that ships before receiving payment must NOT refine the pay-before-ship spec");
    }

    // -----------------------------------------------------------------------
    // P0-10 test 2: same spec with its states list reordered must still PASS
    // The semantics (transitions) are identical; only the list ordering differs.
    // -----------------------------------------------------------------------
    #[test]
    fn p10_reordered_states_list_still_refines() {
        let c    = checker();
        let spec = payment_spec_machine("spec",         &["Idle", "WaitPayment", "Shipped"]);
        let imp  = payment_spec_machine("impl_reorder", &["Shipped", "Idle", "WaitPayment"]);
        let su   = crate::unified::compile::machine_to_upred(&spec);
        let iu   = crate::unified::compile::machine_to_upred(&imp);
        let r    = check_unified_refinement(&su, &iu, &c).unwrap();
        assert!(r.is_valid(),
            "same machine with states list reordered must still refine the spec (P0-10)");
    }
}
