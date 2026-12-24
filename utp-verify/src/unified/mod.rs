/// Unified predicate layer (v0.7.0).
///
/// Every UTP paradigm — Designs, state machines, concurrent systems, CSP
/// processes — is, in the theory, a predicate over an observation space.
/// This module defines that shared space and its predicate language so
/// refinement can be stated uniformly.
///
/// UTP refinement P ⊑ Q (read: "Q refines P", Q is more concrete) is the
/// predicate ordering: Q implies P as a predicate, i.e. Q's behaviours are
/// a subset of P's:
///
///     P ⊑ Q  ⟺  ∀ obs. Q.semantic(obs) ⇒ P.semantic(obs)
///
/// This matches the design calculus: [P] ⊑ [Q] iff pre_P ⊢ pre_Q (impl
/// weakens the precondition) and pre_P ∧ post_Q ⊢ post_P (impl strengthens
/// the postcondition). Paradigm IRs compile into `UPred` (see `compile.rs`);
/// `refine.rs` discharges the implication above through the SMT backend.

pub mod compile;
pub mod refine;
#[cfg(test)]
#[cfg(feature = "z3_integration")]
pub mod integration_tests;

use crate::ir::{Expr, Pred, Ty};

// ---------------------------------------------------------------------------
// Observation space
// ---------------------------------------------------------------------------

/// One observation variable in the unified space.
///
/// A `ObsVar` is the predicate-layer analogue of an SMT constant: designs
/// contribute their params/returns, machines contribute per-step state and
/// data variables, and every compiled predicate gains the UTP healthiness
/// observables ok / ok' when the source paradigm declares termination.
#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct ObsVar {
    pub name: String,
    pub ty: Ty,
}

/// The unified observation space of one verification unit.
///
/// `vars` carries the paradigm variables (pre/post or per-step) and
/// `has_ok` records whether the compiling paradigm declared the ok/ok'
/// healthiness observables. `ok`/`ok'` are implicit members when `has_ok`
/// is set: they are Bool-sorted and never clash with user variables
/// because the IR forbids that identifier.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct ObsSpace {
    pub vars: Vec<ObsVar>,
    pub has_ok: bool,
}

impl ObsSpace {
    pub fn new(vars: Vec<ObsVar>, has_ok: bool) -> Self {
        ObsSpace { vars, has_ok }
    }

    /// Merge two spaces (used for refinement: impl space ∪ spec space).
    /// `has_ok` uses OR: if either side declared ok observables the merged
    /// query space includes them, so a refinement involving an ok-aware spec
    /// is always checked in the full ok-observable space.
    pub fn merge(&self, other: &ObsSpace) -> ObsSpace {
        let mut vars = self.vars.clone();
        for v in &other.vars {
            if !vars.iter().any(|x| x.name == v.name) {
                vars.push(v.clone());
            }
        }
        ObsSpace { vars, has_ok: self.has_ok || other.has_ok }
    }

    /// SMT name for one variable (pre-state name passes through; the ok
    /// observables use reserved names `__ok` / `__ok_post`).
    pub fn smt_names(&self) -> Vec<String> {
        let mut names: Vec<String> = self.vars.iter().map(|v| v.name.clone()).collect();
        if self.has_ok {
            names.push("__ok".into());
            names.push("__ok_post".into());
        }
        names
    }
}

// ---------------------------------------------------------------------------
// Unified predicate
// ---------------------------------------------------------------------------

/// A predicate over an `ObsSpace`.
///
/// `UPred` deliberately reuses the IR's `Pred`/`Expr` language: every
/// paradigm IR already speaks it, so compilation is a structural mapping
/// rather than a re-encoding. What the layer adds is the uniform frame —
/// the observation space the predicate ranges over — plus the healthiness
/// conjuncts the compiling paradigm contributes.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct UPred {
    /// Name of the verification unit (design / machine / process).
    pub name: String,
    /// Paradigm this predicate was compiled from.
    pub kind: UPredKind,
    /// The observation space the predicate ranges over.
    pub obs: ObsSpace,
    /// Names of the post-state observation slots (Design returns).
    /// Used for positional primed-return alignment at refinement time;
    /// machines keep this empty — their post-state slots are data vars.
    #[serde(default)]
    pub returns: Vec<String>,
    /// The predicate body over the observation variables.
    pub pred: Pred,
    /// Healthiness conjuncts (H1/H2 for Designs; R1–R3 for reactive —
    /// contributed by the compiling paradigm, checked by `refine.rs`).
    pub healthiness: Vec<Pred>,
    /// Original Design IR when this UPred was compiled from a Design.
    /// Design ⊑ Design refinement delegates to the legacy obligation set
    /// (`smt::check_refinement`) so the unified layer is never weaker than
    /// the classical refine command; cross-paradigm pairs fall back to the
    /// predicate-implication check on `pred`/`healthiness`.
    #[serde(skip)]
    pub design: Option<crate::ir::Design>,
    /// Original StateMachine IR when this UPred was compiled from a Machine.
    /// Machine ⊑ Machine refinement checks initial-state and forbidden-state
    /// obligations beyond the step-relation predicate implication.
    #[serde(skip)]
    pub machine: Option<crate::ir::StateMachine>,
    /// Enum definitions the predicate's expressions reference. Merged into
    /// the SMT script by `refine.rs`'s implication path so enum constants
    /// (`<ty>_<variant>`) are declared before use.
    #[serde(default)]
    pub enums: Vec<crate::ir::EnumDef>,
    /// Struct definitions the observation variables use. Needed by
    /// `declare_typed` to flatten StructT variables into per-field symbols.
    #[serde(default)]
    pub structs: Vec<crate::ir::StructDef>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum UPredKind {
    Design,
    Machine,
    Concurrent,
    Reactive,
}

impl UPred {
    /// The full semantics of this unit: body ∧ ⋀ healthiness conjuncts.
    pub fn semantic(&self) -> Pred {
        let mut parts = vec![self.pred.clone()];
        parts.extend(self.healthiness.iter().cloned());
        Pred::And(parts)
    }
}

// ---------------------------------------------------------------------------
// Helper: build an Eq conjunct between two expressions
// ---------------------------------------------------------------------------

/// Convenience constructor used by the compilers: `lhs = rhs` as a Pred.
pub(crate) fn eq_pred(lhs: Expr, rhs: Expr) -> Pred {
    Pred::Cmp {
        lhs,
        op: crate::ir::CmpOp::Eq,
        rhs,
    }
}

/// Convenience constructor: references the implicit ok' observable.
/// Only valid in spaces with `has_ok = true`; the SMT layer declares the
/// reserved symbols, so the predicate references them as free Bool vars.
pub(crate) fn ok_prime_is_true() -> Pred {
    Pred::Cmp {
        lhs: Expr::Var("__ok_post".into()),
        op: crate::ir::CmpOp::Eq,
        rhs: Expr::BoolLit(true),
    }
}

pub(crate) fn ok_is_true() -> Pred {
    Pred::Cmp {
        lhs: Expr::Var("__ok".into()),
        op: crate::ir::CmpOp::Eq,
        rhs: Expr::BoolLit(true),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ivar(n: &str) -> ObsVar {
        ObsVar { name: n.into(), ty: Ty::Int }
    }

    #[test]
    fn merge_dedups_by_name_and_conjoins_ok() {
        let a = ObsSpace::new(vec![ivar("x"), ivar("y")], true);
        let b = ObsSpace::new(vec![ivar("y"), ivar("z")], false);
        let m = a.merge(&b);
        assert_eq!(m.vars.len(), 3, "x, y, z deduplicated");
        assert!(m.has_ok, "ok observables kept when either side has them");
    }

    #[test]
    fn smt_names_include_ok_pair_when_present() {
        let s = ObsSpace::new(vec![ivar("x")], true);
        let names = s.smt_names();
        assert!(names.contains(&"__ok".to_string()));
        assert!(names.contains(&"__ok_post".to_string()));
        let s2 = ObsSpace::new(vec![ivar("x")], false);
        assert!(!s2.smt_names().contains(&"__ok".to_string()));
    }

    #[test]
    fn semantic_conjoins_healthiness() {
        let u = UPred {
            name: "u".into(),
            kind: UPredKind::Design,
            obs: ObsSpace::new(vec![], false),
            returns: vec![],
            pred: Pred::True,
            healthiness: vec![ok_prime_is_true()],
            design: None,
            machine: None,
            enums: vec![],
            structs: vec![],
        };
        match u.semantic() {
            Pred::And(ps) => assert_eq!(ps.len(), 2),
            _ => panic!("semantic must be a conjunction"),
        }
    }
}
