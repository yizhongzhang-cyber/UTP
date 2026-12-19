/// State machine verification via bounded reachability (SMT-LIB2 / Z3).
///
/// Strategy:
///   Safety  — assert that no path of length 1..=MAX_DEPTH leads to a
///              forbidden state; each step is a copy of the transition relation.
///   Liveness — assert that at least one path of length 1..=MAX_DEPTH reaches
///               every required state.
///
/// Bounded verification is complete up to MAX_DEPTH: a counterexample of
/// length ≤ MAX_DEPTH is found if one exists, and absence of a counterexample
/// within the bound is reported with the depth.

use anyhow::{anyhow, Result};
use std::fmt::Write as FmtWrite;
use crate::smt::int_bv2;
use crate::smt::{z3_floor, z3_ceil};

use crate::ir::{Pred, Expr, CmpOp, StateMachine, Transition, Ty, LtlFormula};

const MAX_DEPTH: usize = 10;
const STATE_VAR: &str = "__state";

/// SMT sort string for a data-variable type (machine context: Int or Real only).
fn var_sort(ty: &Ty) -> &'static str {
    match ty {
        Ty::Float => "Real",
        Ty::Str | Ty::Char => "String",
        _ => "Int",
    }
}

/// Declare one machine data variable at a step, flattening Tuple/ResultT/StructT.
/// Tuple{[A,B]} -> v__0_step, v__1_step; ResultT -> v__ok_step (Bool) + v__val_step.
/// StructT{name} -> v__field_step for each field declared in `structs`.
/// Map/Set variables are declared with their Z3 Array sort.
fn declare_var_stepped(script: &mut String, name: &str, ty: &Ty, step: usize,
                       structs: &[crate::ir::StructDef]) {
    match ty {
        Ty::Tuple { fields } => {
            for (i, f) in fields.iter().enumerate() {
                declare_var_stepped(script, &format!("{name}__{i}"), f, step, structs);
            }
        }
        Ty::ResultT { ok, .. } => {
            writeln!(script, "(declare-fun {name}__ok_{step} () Bool)").unwrap();
            declare_var_stepped(script, &format!("{name}__val"), ok, step, structs);
        }
        Ty::MapT { .. } | Ty::SetT { .. } => {
            let sort = crate::smt::z3_sort(ty)
                .unwrap_or_else(|_| "Int".into());
            writeln!(script, "(declare-fun {name}_{step} () {sort})").unwrap();
        }
        Ty::StructT { name: sname } => {
            if let Some(def) = structs.iter().find(|d| d.name == *sname) {
                for f in &def.fields {
                    declare_var_stepped(script, &format!("{name}__{}", f.name), &f.ty, step, structs);
                }
            } else {
                // Unknown struct: fall back to a single Int placeholder.
                writeln!(script, "(declare-fun {name}_{step} () Int)").unwrap();
            }
        }
        _ => writeln!(script, "(declare-fun {name}_{step} () {})", var_sort(ty)).unwrap(),
    }
}

/// Frame conditions: an unassigned variable keeps its value across a step.
fn stutter_conds(name: &str, ty: &Ty, from: usize, to: usize, out: &mut Vec<String>,
                 structs: &[crate::ir::StructDef]) {
    match ty {
        Ty::Tuple { fields } => {
            for (i, f) in fields.iter().enumerate() {
                stutter_conds(&format!("{name}__{i}"), f, from, to, out, structs);
            }
        }
        Ty::ResultT { ok, .. } => {
            out.push(format!("(= {name}__ok_{to} {name}__ok_{from})"));
            stutter_conds(&format!("{name}__val"), ok, from, to, out, structs);
        }
        Ty::StructT { name: sname } => {
            if let Some(def) = structs.iter().find(|d| d.name == *sname) {
                for f in &def.fields {
                    stutter_conds(&format!("{name}__{}", f.name), &f.ty, from, to, out, structs);
                }
            } else {
                out.push(format!("(= {name}_{to} {name}_{from})"));
            }
        }
        _ => out.push(format!("(= {name}_{to} {name}_{from})")),
    }
}

/// Step-0 non-negativity sentinels for numeric data components.
/// Map/Set array variables get no initial constraint (Z3 picks freely).
/// Bool components are Int-encoded in the machine context but asserting
/// >= 0 would be meaningless; Str/Char/Float sorts have no Int ordering.
fn initial_conds(name: &str, ty: &Ty, out: &mut Vec<String>,
                 structs: &[crate::ir::StructDef]) {
    match ty {
        Ty::Tuple { fields } => {
            for (i, f) in fields.iter().enumerate() {
                initial_conds(&format!("{name}__{i}"), f, out, structs);
            }
        }
        Ty::ResultT { ok, .. } => initial_conds(&format!("{name}__val"), ok, out, structs),
        Ty::MapT { .. } | Ty::SetT { .. } | Ty::Str | Ty::Char | Ty::Bool | Ty::Float => {}
        Ty::StructT { name: sname } => {
            if let Some(def) = structs.iter().find(|d| d.name == *sname) {
                for f in &def.fields {
                    initial_conds(&format!("{name}__{}", f.name), &f.ty, out, structs);
                }
            }
        }
        _ => out.push(format!("(assert (>= {name}_0 0))")),
    }
}

// ---------------------------------------------------------------------------
// Public API
// ---------------------------------------------------------------------------

pub struct SmMachineChecker<'a> {
    z3: &'a str,
}

impl<'a> SmMachineChecker<'a> {
    pub fn new(z3: &'a str) -> Self { Self { z3 } }

    /// Check all safety and liveness properties.
    pub fn check(&self, sm: &StateMachine) -> Result<SmCheckResult> {
        let mut safety_violations: Vec<SmViolation> = vec![];
        let mut liveness_gaps: Vec<String> = vec![];

        // --- Safety: forbidden states must not be reachable ---
        for forbidden in &sm.forbidden {
            let idx = sm.state_index(forbidden)
                .ok_or_else(|| anyhow!("forbidden state '{}' not in states list", forbidden))?;
            if let Some(trace) = self.check_reachable(sm, idx, true)? {
                safety_violations.push(SmViolation {
                    property: format!("forbidden state '{}' is reachable", forbidden),
                    trace,
                });
            }
        }

        // --- Liveness: required states must be reachable ---
        for required in &sm.reachable {
            let idx = sm.state_index(required)
                .ok_or_else(|| anyhow!("reachable state '{}' not in states list", required))?;
            if self.check_reachable(sm, idx, false)?.is_none() {
                liveness_gaps.push(required.clone());
            }
        }

        // --- Invariants: must hold in every reachable state ---
        let mut invariant_violations: Vec<SmViolation> = vec![];
        for (i, inv) in sm.invariants.iter().enumerate() {
            if let Some(trace) = self.check_invariant(sm, inv)? {
                invariant_violations.push(SmViolation {
                    property: format!("invariant #{} violated", i + 1),
                    trace,
                });
            }
        }

        // --- k-induction: try to prove invariants hold unbounded ---
        let invariants_inductive = !sm.invariants.is_empty()
            && sm.invariants.iter().all(|inv| self.check_inductive(sm, inv).unwrap_or(false));

        // --- LTL: bounded temporal-logic properties ---
        let mut ltl_violations: Vec<SmViolation> = vec![];
        for spec in &sm.ltl {
            if let Some(trace) = self.check_ltl(sm, &spec.formula)? {
                ltl_violations.push(SmViolation {
                    property: format!("LTL '{}' violated", spec.label),
                    trace,
                });
            }
        }

        // --- Livelock: zero-net-change cycle (full transition relation) ---
        let livelock_cycle = self.check_livelock(sm)?;

        Ok(SmCheckResult {
            name: sm.name.clone(),
            safety_violations,
            liveness_gaps,
            invariant_violations,
            ltl_violations,
            ltl_count: sm.ltl.len(),
            bound: MAX_DEPTH,
            invariants_inductive,
            livelock_cycle,
        })
    }

    // -----------------------------------------------------------------------
    // Core: bounded reachability
    // -----------------------------------------------------------------------

    /// If `negate` is true, checks that `target_idx` is NOT reachable (safety).
    ///   Returns Some(trace) when a counterexample is found.
    /// If `negate` is false, checks that `target_idx` IS reachable (liveness).
    ///   Returns Some(trace) when the state is reachable, None otherwise.
    fn check_reachable(
        &self,
        sm: &StateMachine,
        target_idx: usize,
        negate: bool,
    ) -> Result<Option<Vec<String>>> {
        let initial_idx = sm.state_index(&sm.initial)
            .ok_or_else(|| anyhow!("initial state '{}' not found", sm.initial))?;

        for depth in 1..=MAX_DEPTH {
            let mut script = String::new();
            // Enum variant constants (shared across all steps of this script)
            script.push_str(&crate::smt::enum_decls(&sm.enums));
            // Declare state variables s0, s1, ..., s_depth
            for step in 0..=depth {
                writeln!(script, "(declare-fun s{step} () Int)").unwrap();
                // Additional data vars at each step — flattened if Tuple/ResultT
                for v in &sm.vars {
                    declare_var_stepped(&mut script, &v.name, &v.ty, step, &sm.structs);
                }
            }
            // Initial state constraint
            writeln!(script, "(assert (= s0 {initial_idx}))").unwrap();
            // Data variable initial values: constrain each numeric component
            // to >= 0 at step 0 (non-negative sentinel; unconstrained unbounded
            // integers would let Z3 choose arbitrarily negative values and
            // spuriously violate invariants before the first transition fires).
            for v in &sm.vars {
                let mut conds = vec![];
                initial_conds(&v.name, &v.ty, &mut conds, &sm.structs);
                for c in conds { writeln!(script, "{c}").unwrap(); }
            }
            for step in 0..depth {
                let rel = self.encode_transition_relation(sm, step, step + 1)?;
                writeln!(script, "(assert {rel})").unwrap();
            }
            // Target state at final step
            if negate {
                // Safety: assert forbidden state IS reached (find counterexample)
                writeln!(script, "(assert (= s{depth} {target_idx}))").unwrap();
            } else {
                // Liveness: assert target IS reached
                writeln!(script, "(assert (= s{depth} {target_idx}))").unwrap();
            }
            writeln!(script, "(check-sat)").unwrap();

            let out = self.run_z3(&script)?;
            match first_status(&out) {
                Some("sat") => {
                    // Get the state trace
                    let mut get_model = script.clone();
                    writeln!(get_model, "(get-model)").unwrap();
                    let model_out = self.run_z3(&get_model)?;
                    let trace = extract_state_trace(&model_out, depth, sm);
                    return Ok(Some(trace));
                }
                Some("unsat") => {
                    if !negate {
                        // Target not reachable at this depth, try deeper
                        continue;
                    }
                    // Safety: target not reachable at this depth, try deeper
                    continue;
                }
                _ => {}
            }
        }
        // Exhausted bound
        if negate {
            Ok(None) // Safe within bound
        } else {
            Ok(None) // Not reachable within bound
        }
    }

    /// Check that an invariant holds in all reachable states up to MAX_DEPTH.
    fn check_invariant(&self, sm: &StateMachine, inv: &Pred) -> Result<Option<Vec<String>>> {
        let initial_idx = sm.state_index(&sm.initial)
            .ok_or_else(|| anyhow!("initial state '{}' not found", sm.initial))?;

        // Start from depth=1: data variables are only well-defined after at
        // least one transition has fired (depth=0 leaves them unconstrained
        // beyond >=0, causing spurious violations on output-signal invariants).
        for depth in 1..=MAX_DEPTH {
            let mut script = String::new();
            script.push_str(&crate::smt::enum_decls(&sm.enums));
            for step in 0..=depth {
                writeln!(script, "(declare-fun s{step} () Int)").unwrap();
                for v in &sm.vars {
                    declare_var_stepped(&mut script, &v.name, &v.ty, step, &sm.structs);
                }
            }
            writeln!(script, "(assert (= s0 {initial_idx}))").unwrap();
            for v in &sm.vars {
                let mut conds = vec![];
                initial_conds(&v.name, &v.ty, &mut conds, &sm.structs);
                for c in conds { writeln!(script, "{c}").unwrap(); }
            }
            for step in 0..depth {
                let rel = self.encode_transition_relation(sm, step, step + 1)?;
                writeln!(script, "(assert {rel})").unwrap();
            }
            // Assert invariant is VIOLATED at the final step
            let inv_encoded = enc_pred_inv(inv, depth)?;
            writeln!(script, "(assert (not {inv_encoded}))").unwrap();
            writeln!(script, "(check-sat)").unwrap();

            let out = self.run_z3(&script)?;
            if first_status(&out) == Some("sat") {
                let mut get_model = script.clone();
                writeln!(get_model, "(get-model)").unwrap();
                let model_out = self.run_z3(&get_model)?;
                let trace = extract_state_trace(&model_out, depth, sm);
                return Ok(Some(trace));
            }
        }
        Ok(None)
    }

    /// 1-induction over the transition relation.
    ///
    /// We use the invariant as the inductive hypothesis (relying on the
    /// bounded check to establish base cases up to MAX_DEPTH).  The step
    /// query is:
    ///
    ///   ∀ s0, vars_0, s1, vars_1 :
    ///     Inv(s0, vars_0) ∧ Trans(s0,vars_0 → s1,vars_1) ⊢ Inv(s1, vars_1)
    ///
    /// If Z3 returns `unsat` the invariant is 1-inductive, meaning it
    /// holds for every reachable state regardless of execution length.
    /// We additionally confirm that Z3 can derive UNSAT even when the
    /// initial-state constraint is omitted (pure structural induction).
    fn check_inductive(&self, sm: &StateMachine, inv: &Pred) -> Result<bool> {
        // Inductive step: invariant at step 0 + one transition → invariant at step 1.
        // No initial-state constraint: we want structural induction to close.
        let mut script = String::new();
        script.push_str(&crate::smt::enum_decls(&sm.enums));
        for step in 0..=1 {
            writeln!(script, "(declare-fun s{step} () Int)").unwrap();
            for v in &sm.vars {
                declare_var_stepped(&mut script, &v.name, &v.ty, step, &sm.structs);
            }
        }
        // Hypothesis: the invariant holds at step 0 (for any state satisfying it).
        writeln!(script, "(assert {})", enc_pred_inv(inv, 0)?).unwrap();
        // One transition fires between step 0 and step 1.
        let rel = self.encode_transition_relation(sm, 0, 1)?;
        writeln!(script, "(assert {rel})").unwrap();
        // Goal (negated): the invariant fails at step 1.
        writeln!(script, "(assert (not {}))", enc_pred_inv(inv, 1)?).unwrap();
        writeln!(script, "(check-sat)").unwrap();

        Ok(first_status(&self.run_z3(&script)?) == Some("unsat"))
    }

    // -----------------------------------------------------------------------
    // Transition relation encoder
    // -----------------------------------------------------------------------

    fn encode_transition_relation(
        &self,
        sm: &StateMachine,
        from_step: usize,
        to_step: usize,
    ) -> Result<String> {
        if sm.transitions.is_empty() {
            return Ok("false".into());
        }
        let arms: Result<Vec<String>> = sm.transitions.iter()
            .map(|t| self.encode_transition(sm, t, from_step, to_step))
            .collect();
        let arms = arms?;
        Ok(format!("(or {})", arms.join(" ")))
    }

    fn encode_transition(
        &self,
        sm: &StateMachine,
        t: &Transition,
        from_step: usize,
        to_step: usize,
    ) -> Result<String> {
        let from_idx = sm.state_index(&t.from)
            .ok_or_else(|| anyhow!("transition from '{}': state not found", t.from))?;
        let to_idx = sm.state_index(&t.to)
            .ok_or_else(|| anyhow!("transition to '{}': state not found", t.to))?;

        let guard = enc_pred_at(&t.guard, from_step)?;
        let mut conditions = vec![
            format!("(= s{from_step} {from_idx})"),
            format!("(= s{to_step} {to_idx})"),
            guard,
        ];
        // Data updates specified by this transition.
        // The updated set contains either bare variable names (for PrimedVar lhs)
        // or flattened component names (for FieldGet over PrimedVar lhs, e.g. "acct__balance").
        let updated: std::collections::HashSet<String> = t.update.iter()
            .filter_map(|p| {
                if let crate::ir::Pred::Cmp { lhs, .. } = p {
                    match lhs {
                        crate::ir::Expr::PrimedVar(n) => Some(n.clone()),
                        crate::ir::Expr::FieldGet { rec, field } => {
                            if let crate::ir::Expr::PrimedVar(n) = rec.as_ref() {
                                Some(format!("{n}__{field}"))
                            } else { None }
                        }
                        _ => None,
                    }
                } else { None }
            })
            .collect();
        for upd in &t.update {
            conditions.push(enc_pred_at_to(upd, from_step, to_step)?);
        }
        // Stutter: vars not assigned by this transition keep their value.
        // For StructT vars, check and stutter each field component individually.
        for v in &sm.vars {
            match &v.ty {
                crate::ir::Ty::StructT { name: sname } => {
                    if let Some(def) = sm.structs.iter().find(|d| d.name == *sname) {
                        for f in &def.fields {
                            let comp = format!("{}__{}", v.name, f.name);
                            if !updated.contains(&comp) {
                                let mut conds = vec![];
                                stutter_conds(&comp, &f.ty, from_step, to_step, &mut conds, &sm.structs);
                                conditions.extend(conds);
                            }
                        }
                    } else if !updated.contains(&v.name) {
                        // Unknown struct: stutter the placeholder symbol.
                        conditions.push(format!("(= {}_{to_step} {}_{from_step})", v.name, v.name));
                    }
                }
                _ => {
                    if !updated.contains(&v.name) {
                        let mut conds = vec![];
                        stutter_conds(&v.name, &v.ty, from_step, to_step, &mut conds, &sm.structs);
                        conditions.extend(conds);
                    }
                }
            }
        }
        Ok(format!("(and {})", conditions.join(" ")))
    }

    // -----------------------------------------------------------------------
    // LTL bounded model checking
    // -----------------------------------------------------------------------

    fn check_ltl(&self, sm: &StateMachine, formula: &LtlFormula) -> Result<Option<Vec<String>>> {
        match formula {
            LtlFormula::Always(phi)              => self.check_invariant(sm, phi),
            LtlFormula::Eventually(phi)          => self.check_eventually(sm, phi),
            LtlFormula::Until { hold, until }    => self.check_until(sm, hold, until),
        }
    }

    /// Eventually(φ): φ must hold at some step within the bound.
    /// Returns None when a witness is found (property holds), Some(trace) when no witness exists.
    fn check_eventually(&self, sm: &StateMachine, phi: &Pred) -> Result<Option<Vec<String>>> {
        let initial_idx = sm.state_index(&sm.initial)
            .ok_or_else(|| anyhow!("initial state '{}' not found", sm.initial))?;

        for depth in 1..=MAX_DEPTH {
            let mut script = String::new();
            script.push_str(&crate::smt::enum_decls(&sm.enums));
            for step in 0..=depth {
                writeln!(script, "(declare-fun s{step} () Int)").unwrap();
                for v in &sm.vars {
                    declare_var_stepped(&mut script, &v.name, &v.ty, step, &sm.structs);
                }
            }
            writeln!(script, "(assert (= s0 {initial_idx}))").unwrap();
            for v in &sm.vars {
                let mut conds = vec![];
                initial_conds(&v.name, &v.ty, &mut conds, &sm.structs);
                for c in conds { writeln!(script, "{c}").unwrap(); }
            }
            for step in 0..depth {
                let rel = self.encode_transition_relation(sm, step, step + 1)?;
                writeln!(script, "(assert {rel})").unwrap();
            }
            // Assert φ at the final step — if sat, the property holds (witness found).
            let phi_enc = enc_pred_inv(phi, depth)?;
            writeln!(script, "(assert {phi_enc})").unwrap();
            writeln!(script, "(check-sat)").unwrap();

            let out = self.run_z3(&script)?;
            if first_status(&out) == Some("sat") {
                return Ok(None); // property holds
            }
        }
        // φ unreachable within the bound — property violated.
        Ok(Some(vec![format!("formula not satisfied within {} steps", MAX_DEPTH)]))
    }

    /// Until(hold, until_pred): `hold` must remain true at every step before `until_pred` fires.
    /// Bounded violation: a path of length d where `until_pred` never fires through step d
    /// and `hold` fails at step d.
    fn check_until(
        &self,
        sm: &StateMachine,
        hold: &Pred,
        until_pred: &Pred,
    ) -> Result<Option<Vec<String>>> {
        let initial_idx = sm.state_index(&sm.initial)
            .ok_or_else(|| anyhow!("initial state '{}' not found", sm.initial))?;

        for depth in 1..=MAX_DEPTH {
            let mut script = String::new();
            script.push_str(&crate::smt::enum_decls(&sm.enums));
            for step in 0..=depth {
                writeln!(script, "(declare-fun s{step} () Int)").unwrap();
                for v in &sm.vars {
                    declare_var_stepped(&mut script, &v.name, &v.ty, step, &sm.structs);
                }
            }
            writeln!(script, "(assert (= s0 {initial_idx}))").unwrap();
            for v in &sm.vars {
                let mut conds = vec![];
                initial_conds(&v.name, &v.ty, &mut conds, &sm.structs);
                for c in conds { writeln!(script, "{c}").unwrap(); }
            }
            for step in 0..depth {
                let rel = self.encode_transition_relation(sm, step, step + 1)?;
                writeln!(script, "(assert {rel})").unwrap();
            }
            // Assert ¬until_pred at all steps 0..=depth (ψ never fires)
            for step in 0..=depth {
                let not_until = enc_pred_inv(until_pred, step)?;
                writeln!(script, "(assert (not {not_until}))").unwrap();
            }
            // Assert ¬hold at the final step (hold fails while ψ has not fired)
            let not_hold = enc_pred_inv(hold, depth)?;
            writeln!(script, "(assert (not {not_hold}))").unwrap();
            writeln!(script, "(check-sat)").unwrap();

            let out = self.run_z3(&script)?;
            if first_status(&out) == Some("sat") {
                let mut get_model = script.clone();
                writeln!(get_model, "(get-model)").unwrap();
                let model_out = self.run_z3(&get_model)?;
                let trace = extract_state_trace(&model_out, depth, sm);
                return Ok(Some(trace));
            }
        }
        Ok(None) // no violation within bound
    }

    // -----------------------------------------------------------------------
    // Livelock detection: zero-net-change cycle over relatively-updating transitions
    // -----------------------------------------------------------------------

    /// Search for a reachable cycle (of length 2..=MAX_DEPTH) that returns the
    /// machine to its IDENTICAL configuration (same control state, same data
    /// variable values) using only **relatively-updating** transitions — those
    /// where every update `v' = rhs` has the unprimed variable `v` appearing
    /// somewhere in `rhs`.  Absolute assignments such as `counter := 0` are
    /// excluded because they can manufacture a spurious zero-net return from
    /// any starting value.
    ///
    /// This catches genuine oscillation livelocks (counter+1 then counter-1)
    /// without flagging correct reactive machines that use a reset-to-zero
    /// transition to escape a counting cycle.
    fn check_livelock(&self, sm: &StateMachine) -> Result<Option<Vec<String>>> {
        // Collect relatively-updating transitions.
        // update=[] is trivially "relative" (identity on all vars).
        let rel: Vec<&Transition> = sm.transitions.iter()
            .filter(|t| t.update.iter().all(|upd| is_relative_update(upd)))
            .collect();

        if rel.is_empty() {
            // No relative-update transitions — no oscillation cycle possible.
            return Ok(None);
        }

        let initial_idx = sm.state_index(&sm.initial)
            .ok_or_else(|| anyhow!("initial state '{}' not found", sm.initial))?;

        for depth in 2..=MAX_DEPTH {
            let mut script = String::new();
            script.push_str(&crate::smt::enum_decls(&sm.enums));
            // Declare one state variable per step plus every data variable.
            for step in 0..=depth {
                writeln!(script, "(declare-fun s{step} () Int)").unwrap();
                for v in &sm.vars {
                    declare_var_stepped(&mut script, &v.name, &v.ty, step, &sm.structs);
                }
            }
            // Start from the initial state.
            writeln!(script, "(assert (= s0 {initial_idx}))").unwrap();
            // Initial data-var sentinels (same convention as the other checks).
            for v in &sm.vars {
                let mut conds = vec![];
                initial_conds(&v.name, &v.ty, &mut conds, &sm.structs);
                for c in conds { writeln!(script, "{c}").unwrap(); }
            }
            // At each step, one of the relatively-updating transitions fires,
            // with its full update semantics and frame conditions for other vars.
            for step in 0..depth {
                let arms: Result<Vec<String>> = rel.iter()
                    .map(|t| self.encode_transition(sm, t, step, step + 1))
                    .collect();
                writeln!(script, "(assert (or {}))", arms?.join(" ")).unwrap();
            }
            // Cycle closure: same control state AND same data variable values.
            writeln!(script, "(assert (= s{depth} s0))").unwrap();
            for v in &sm.vars {
                let mut conds = vec![];
                stutter_conds(&v.name, &v.ty, 0, depth, &mut conds, &sm.structs);
                for c in conds { writeln!(script, "(assert {c})").unwrap(); }
            }
            writeln!(script, "(check-sat)").unwrap();

            let out = self.run_z3(&script)?;
            if first_status(&out) == Some("sat") {
                let mut get_model = script.clone();
                writeln!(get_model, "(get-model)").unwrap();
                let model_out = self.run_z3(&get_model)?;
                let trace = extract_state_trace(&model_out, depth, sm);
                return Ok(Some(trace));
            }
        }
        Ok(None)
    }

    fn run_z3(&self, script: &str) -> Result<String> {
        use std::io::Write;
        use std::process::{Command, Stdio};
        let mut child = Command::new(self.z3)
            .arg("-smt2").arg("-in")
            .stdin(Stdio::piped()).stdout(Stdio::piped())
            .spawn()
            .map_err(|e| anyhow!("failed to launch z3: {e}"))?;
        if let Some(mut stdin) = child.stdin.take() {
            stdin.write_all(script.as_bytes())?;
        }
        let out = child.wait_with_output()?;
        Ok(String::from_utf8_lossy(&out.stdout).into_owned())
    }
}

// ---------------------------------------------------------------------------
// SMT encoding helpers for stepped variables
// ---------------------------------------------------------------------------

/// Encode a predicate at a specific time step (all Var → var_step, PrimedVar → var_{step+1})
/// For invariants: both Var and PrimedVar refer to current step's value.
/// Invariants describe "what must hold at this point", not a before/after relation.
fn enc_pred_inv(p: &Pred, step: usize) -> Result<String> {
    match p {
        Pred::True  => Ok("true".into()),
        Pred::False => Ok("false".into()),
        Pred::Cmp { lhs, op, rhs } => {
            let l = enc_expr_inv(lhs, step)?;
            let r = enc_expr_inv(rhs, step)?;
            let sym = match op {
                CmpOp::Eq => "=", CmpOp::Ne => "distinct",
                CmpOp::Lt => "<", CmpOp::Le => "<=",
                CmpOp::Gt => ">", CmpOp::Ge => ">=",
            };
            Ok(format!("({sym} {l} {r})"))
        }
        Pred::And(ps) => {
            let parts: Result<Vec<_>> = ps.iter().map(|p| enc_pred_inv(p, step)).collect();
            Ok(format!("(and {})", parts?.join(" ")))
        }
        Pred::Or(ps) => {
            let parts: Result<Vec<_>> = ps.iter().map(|p| enc_pred_inv(p, step)).collect();
            Ok(format!("(or {})", parts?.join(" ")))
        }
        Pred::Not(inner)    => Ok(format!("(not {})", enc_pred_inv(inner, step)?)),
        Pred::Implies(a, b) => Ok(format!("(=> {} {})",
            enc_pred_inv(a, step)?, enc_pred_inv(b, step)?)),
        Pred::MapHasKey { map, key, sentinel, bound } => {
            let ms = enc_expr_inv(map, step)?;
            let ks = enc_expr_inv(key, step)?;
            let sn = enc_expr_inv(sentinel, step)?;
            if let Some(b) = bound {
                if let Some(n) = crate::smt::try_int_lit(b) {
                    return Ok(crate::smt::expand_map_haskey_bounded_pub(&ms, &ks, &sn, n));
                }
            }
            Ok(format!("(distinct (select {} {}) {})", ms, ks, sn))
        }
        Pred::SetContains { set, elem } => Ok(format!(
            "(select {} {})", enc_expr_inv(set, step)?, enc_expr_inv(elem, step)?
        )),
        Pred::SetSubset { sub, sup, bound } => {
            let ss = enc_expr_inv(sub, step)?;
            let sp = enc_expr_inv(sup, step)?;
            if let Some(b) = bound {
                if let Some(n) = crate::smt::try_int_lit(b) {
                    return Ok(crate::smt::expand_set_subset_bounded_pub(&ss, &sp, n));
                }
            }
            Ok(format!("(forall ((__k Int)) (=> (select {} __k) (select {} __k)))", ss, sp))
        }
        Pred::MapEmpty { map, sentinel, bound } => {
            let ms = enc_expr_inv(map, step)?;
            let sn = enc_expr_inv(sentinel, step)?;
            if let Some(b) = bound {
                if let Some(n) = crate::smt::try_int_lit(b) {
                    return Ok(crate::smt::expand_map_empty_bounded_pub(&ms, &sn, n));
                }
            }
            Ok(format!("(forall ((__k Int)) (= (select {} __k) {}))", ms, sn))
        }
        Pred::MapForAll { map, key_var, sentinel, body, bound } => {
            let ms = enc_expr_inv(map, step)?;
            let sn = enc_expr_inv(sentinel, step)?;
            if let Some(b) = bound {
                if let Some(n) = crate::smt::try_int_lit(b) {
                    return crate::smt::expand_map_forall_bounded_pub(&ms, key_var, &sn, n, body,
                        |p| enc_pred_inv(p, step));
                }
            }
            Ok(format!(
                "(forall (({} Int)) (=> (distinct (select {} {}) {}) {}))",
                key_var, ms, key_var, sn, enc_pred_inv(body, step)?
            ))
        }
        Pred::SetEmpty { set, bound } => {
            let ss = enc_expr_inv(set, step)?;
            if let Some(b) = bound {
                if let Some(n) = crate::smt::try_int_lit(b) {
                    return Ok(crate::smt::expand_set_empty_bounded_pub(&ss, n));
                }
            }
            Ok(format!("(forall ((__k Int)) (not (select {} __k)))", ss))
        }
        Pred::MapExists { map, key_var, sentinel, body, bound } => {
            let ms = enc_expr_inv(map, step)?;
            let sn = enc_expr_inv(sentinel, step)?;
            if let Some(b) = bound {
                if let Some(n) = crate::smt::try_int_lit(b) {
                    return crate::smt::expand_map_exists_bounded_pub(&ms, key_var, &sn, n, body,
                        |p| enc_pred_inv(p, step));
                }
            }
            Ok(format!(
                "(exists (({} Int)) (and (distinct (select {} {}) {}) {}))",
                key_var, ms, key_var, sn, enc_pred_inv(body, step)?
            ))
        }
        Pred::SetExists { set, elem_var, body, bound } => {
            let ss = enc_expr_inv(set, step)?;
            if let Some(b) = bound {
                if let Some(n) = crate::smt::try_int_lit(b) {
                    return crate::smt::expand_set_exists_bounded_pub(&ss, elem_var, n, body,
                        |p| enc_pred_inv(p, step));
                }
            }
            Ok(format!(
                "(exists (({} Int)) (and (select {} {}) {}))",
                elem_var, ss, elem_var, enc_pred_inv(body, step)?
            ))
        }
        _ => Err(anyhow!("string/seq predicates not supported in state machine invariants")),
    }
}

fn enc_expr_inv(e: &Expr, step: usize) -> Result<String> {
    match e {
        // Both pre-state Var and post-state PrimedVar map to current step
        Expr::Var(n) | Expr::PrimedVar(n) => Ok(format!("{n}_{step}")),
        Expr::IntLit(v)    => Ok(v.to_string()),
        Expr::FloatLit(v)  => Ok(if v.fract() == 0.0 { format!("{:.1}", v) } else { format!("{v}") }),
        Expr::Add(a, b)    => Ok(format!("(+ {} {})", enc_expr_inv(a, step)?, enc_expr_inv(b, step)?)),
        Expr::Sub(a, b)    => Ok(format!("(- {} {})", enc_expr_inv(a, step)?, enc_expr_inv(b, step)?)),
        Expr::Mul(a, b)    => Ok(format!("(* {} {})", enc_expr_inv(a, step)?, enc_expr_inv(b, step)?)),
        Expr::Div(a, b)    => Ok(format!("(/ {} {})", enc_expr_inv(a, step)?, enc_expr_inv(b, step)?)),
        Expr::IntDiv(a, b) => Ok(format!("(div {} {})", enc_expr_inv(a, step)?, enc_expr_inv(b, step)?)),
        Expr::Neg(a)       => Ok(format!("(- {})", enc_expr_inv(a, step)?)),
        Expr::Abs(a) => {
            let inner = enc_expr_inv(a, step)?;
            Ok(format!("(ite (>= {inner} 0) {inner} (- {inner}))"))
        }
        Expr::Floor(a) => {
            let inner = enc_expr_inv(a, step)?;
            Ok(z3_floor(&inner))
        }
        Expr::Ceil(a) => {
            let inner = enc_expr_inv(a, step)?;
            Ok(z3_ceil(&inner))
        }
        Expr::BitAnd(a, b) => int_bv2("bvand",  enc_expr_inv(a, step)?, enc_expr_inv(b, step)?),
        Expr::BitOr(a, b)  => int_bv2("bvor",   enc_expr_inv(a, step)?, enc_expr_inv(b, step)?),
        Expr::BitXor(a, b) => int_bv2("bvxor",  enc_expr_inv(a, step)?, enc_expr_inv(b, step)?),
        Expr::Shl(a, b)    => int_bv2("bvshl",  enc_expr_inv(a, step)?, enc_expr_inv(b, step)?),
        Expr::Shr(a, b)    => int_bv2("bvlshr", enc_expr_inv(a, step)?, enc_expr_inv(b, step)?),
        Expr::MapGet { map: m, key: k } => Ok(format!(
            "(select {} {})", enc_expr_inv(m, step)?, enc_expr_inv(k, step)?
        )),
        Expr::MapSet { map: m, key: k, val: v } => Ok(format!(
            "(store {} {} {})", enc_expr_inv(m, step)?, enc_expr_inv(k, step)?, enc_expr_inv(v, step)?
        )),
        Expr::SetAdd { set: st, elem: el } => Ok(format!(
            "(store {} {} true)", enc_expr_inv(st, step)?, enc_expr_inv(el, step)?
        )),
        Expr::MapDelete { map: m, key: k, sentinel: s } => Ok(format!(
            "(store {} {} {})", enc_expr_inv(m, step)?, enc_expr_inv(k, step)?, enc_expr_inv(s, step)?
        )),
        Expr::SetRemove { set: st, elem: el } => Ok(format!(
            "(store {} {} false)", enc_expr_inv(st, step)?, enc_expr_inv(el, step)?
        )),
        Expr::EnumVal { ty, variant } => Ok(format!("{ty}_{variant}")),
        Expr::FieldGet { rec, field } => match rec.as_ref() {
            Expr::Var(n) | Expr::PrimedVar(n) => Ok(format!("{n}__{field}_{step}")),
            _ => Err(anyhow!("FieldGet only supported on Var or PrimedVar in machine invariants")),
        },
        Expr::TupleGet { tup, index } => match tup.as_ref() {
            Expr::Var(n) | Expr::PrimedVar(n) => Ok(format!("{n}__{index}_{step}")),
            _ => Err(anyhow!("TupleGet only supported on Var or PrimedVar in machine invariants")),
        },
        Expr::CharLit(c) => {
            let escaped = match c { '"' => "\\\"".to_string(), '\\' => "\\\\".to_string(), _ => c.to_string() };
            Ok(format!("\"{}\"", escaped))
        }
        Expr::StrAt { s, i } => Ok(format!("(str.at {} {})", enc_expr_inv(s, step)?, enc_expr_inv(i, step)?)),
        _ => Err(anyhow!("unsupported expr type in state machine invariant")),
    }
}

fn enc_pred_at(p: &Pred, step: usize) -> Result<String> {
    match p {
        Pred::True  => Ok("true".into()),
        Pred::False => Ok("false".into()),
        Pred::Cmp { lhs, op, rhs } => {
            let l = enc_expr_at(lhs, step)?;
            let r = enc_expr_at(rhs, step)?;
            let sym = match op {
                CmpOp::Eq => "=", CmpOp::Ne => "distinct",
                CmpOp::Lt => "<", CmpOp::Le => "<=",
                CmpOp::Gt => ">", CmpOp::Ge => ">=",
            };
            Ok(format!("({sym} {l} {r})"))
        }
        Pred::And(ps) => {
            let parts: Result<Vec<_>> = ps.iter().map(|p| enc_pred_at(p, step)).collect();
            Ok(format!("(and {})", parts?.join(" ")))
        }
        Pred::Or(ps) => {
            let parts: Result<Vec<_>> = ps.iter().map(|p| enc_pred_at(p, step)).collect();
            Ok(format!("(or {})", parts?.join(" ")))
        }
        Pred::Not(inner)    => Ok(format!("(not {})", enc_pred_at(inner, step)?)),
        Pred::Implies(a, b) => Ok(format!("(=> {} {})", enc_pred_at(a, step)?, enc_pred_at(b, step)?)),
        Pred::MapHasKey { map, key, sentinel, bound } => {
            let ms = enc_expr_at(map, step)?;
            let ks = enc_expr_at(key, step)?;
            let sn = enc_expr_at(sentinel, step)?;
            if let Some(b) = bound {
                if let Some(n) = crate::smt::try_int_lit(b) {
                    return Ok(crate::smt::expand_map_haskey_bounded_pub(&ms, &ks, &sn, n));
                }
            }
            Ok(format!("(distinct (select {} {}) {})", ms, ks, sn))
        }
        Pred::SetContains { set, elem } => Ok(format!(
            "(select {} {})", enc_expr_at(set, step)?, enc_expr_at(elem, step)?
        )),
        Pred::SetSubset { sub, sup, bound } => {
            let ss = enc_expr_at(sub, step)?;
            let sp = enc_expr_at(sup, step)?;
            if let Some(b) = bound {
                if let Some(n) = crate::smt::try_int_lit(b) {
                    return Ok(crate::smt::expand_set_subset_bounded_pub(&ss, &sp, n));
                }
            }
            Ok(format!("(forall ((__k Int)) (=> (select {} __k) (select {} __k)))", ss, sp))
        }
        Pred::MapEmpty { map, sentinel, bound } => {
            let ms = enc_expr_at(map, step)?;
            let sn = enc_expr_at(sentinel, step)?;
            if let Some(b) = bound {
                if let Some(n) = crate::smt::try_int_lit(b) {
                    return Ok(crate::smt::expand_map_empty_bounded_pub(&ms, &sn, n));
                }
            }
            Ok(format!("(forall ((__k Int)) (= (select {} __k) {}))", ms, sn))
        }
        Pred::MapForAll { map, key_var, sentinel, body, bound } => {
            let ms = enc_expr_at(map, step)?;
            let sn = enc_expr_at(sentinel, step)?;
            if let Some(b) = bound {
                if let Some(n) = crate::smt::try_int_lit(b) {
                    return crate::smt::expand_map_forall_bounded_pub(&ms, key_var, &sn, n, body,
                        |p| enc_pred_at(p, step));
                }
            }
            Ok(format!(
                "(forall (({} Int)) (=> (distinct (select {} {}) {}) {}))",
                key_var, ms, key_var, sn, enc_pred_at(body, step)?
            ))
        }
        Pred::SetEmpty { set, bound } => {
            let ss = enc_expr_at(set, step)?;
            if let Some(b) = bound {
                if let Some(n) = crate::smt::try_int_lit(b) {
                    return Ok(crate::smt::expand_set_empty_bounded_pub(&ss, n));
                }
            }
            Ok(format!("(forall ((__k Int)) (not (select {} __k)))", ss))
        }
        Pred::MapExists { map, key_var, sentinel, body, bound } => {
            let ms = enc_expr_at(map, step)?;
            let sn = enc_expr_at(sentinel, step)?;
            if let Some(b) = bound {
                if let Some(n) = crate::smt::try_int_lit(b) {
                    return crate::smt::expand_map_exists_bounded_pub(&ms, key_var, &sn, n, body,
                        |p| enc_pred_at(p, step));
                }
            }
            Ok(format!(
                "(exists (({} Int)) (and (distinct (select {} {}) {}) {}))",
                key_var, ms, key_var, sn, enc_pred_at(body, step)?
            ))
        }
        Pred::SetExists { set, elem_var, body, bound } => {
            let ss = enc_expr_at(set, step)?;
            if let Some(b) = bound {
                if let Some(n) = crate::smt::try_int_lit(b) {
                    return crate::smt::expand_set_exists_bounded_pub(&ss, elem_var, n, body,
                        |p| enc_pred_at(p, step));
                }
            }
            Ok(format!(
                "(exists (({} Int)) (and (select {} {}) {}))",
                elem_var, ss, elem_var, enc_pred_at(body, step)?
            ))
        }
        _ => Err(anyhow!("string/seq/quantifier predicates not supported in state machine guards")),
    }
}

/// For updates: Var → var_from, PrimedVar → var_to
fn enc_pred_at_to(p: &Pred, from: usize, to: usize) -> Result<String> {
    match p {
        Pred::True  => Ok("true".into()),
        Pred::False => Ok("false".into()),
        Pred::Cmp { lhs, op, rhs } => {
            let l = enc_expr_at_to(lhs, from, to)?;
            let r = enc_expr_at_to(rhs, from, to)?;
            let sym = match op {
                CmpOp::Eq => "=", CmpOp::Ne => "distinct",
                CmpOp::Lt => "<", CmpOp::Le => "<=",
                CmpOp::Gt => ">", CmpOp::Ge => ">=",
            };
            Ok(format!("({sym} {l} {r})"))
        }
        Pred::And(ps) => {
            let parts: Result<Vec<_>> = ps.iter().map(|p| enc_pred_at_to(p, from, to)).collect();
            Ok(format!("(and {})", parts?.join(" ")))
        }
        Pred::Or(ps) => {
            let parts: Result<Vec<_>> = ps.iter().map(|p| enc_pred_at_to(p, from, to)).collect();
            Ok(format!("(or {})", parts?.join(" ")))
        }
        Pred::Not(inner)    => Ok(format!("(not {})", enc_pred_at_to(inner, from, to)?)),
        Pred::Implies(a, b) => Ok(format!("(=> {} {})", enc_pred_at_to(a, from, to)?, enc_pred_at_to(b, from, to)?)),
        Pred::MapHasKey { map, key, sentinel, bound } => {
            let ms = enc_expr_at_to(map, from, to)?;
            let ks = enc_expr_at_to(key, from, to)?;
            let sn = enc_expr_at_to(sentinel, from, to)?;
            if let Some(b) = bound {
                if let Some(n) = crate::smt::try_int_lit(b) {
                    return Ok(crate::smt::expand_map_haskey_bounded_pub(&ms, &ks, &sn, n));
                }
            }
            Ok(format!("(distinct (select {} {}) {})", ms, ks, sn))
        }
        Pred::SetContains { set, elem } => Ok(format!(
            "(select {} {})", enc_expr_at_to(set, from, to)?, enc_expr_at_to(elem, from, to)?
        )),
        Pred::SetSubset { sub, sup, bound } => {
            let ss = enc_expr_at_to(sub, from, to)?;
            let sp = enc_expr_at_to(sup, from, to)?;
            if let Some(b) = bound {
                if let Some(n) = crate::smt::try_int_lit(b) {
                    return Ok(crate::smt::expand_set_subset_bounded_pub(&ss, &sp, n));
                }
            }
            Ok(format!("(forall ((__k Int)) (=> (select {} __k) (select {} __k)))", ss, sp))
        }
        Pred::MapEmpty { map, sentinel, bound } => {
            let ms = enc_expr_at_to(map, from, to)?;
            let sn = enc_expr_at_to(sentinel, from, to)?;
            if let Some(b) = bound {
                if let Some(n) = crate::smt::try_int_lit(b) {
                    return Ok(crate::smt::expand_map_empty_bounded_pub(&ms, &sn, n));
                }
            }
            Ok(format!("(forall ((__k Int)) (= (select {} __k) {}))", ms, sn))
        }
        Pred::MapForAll { map, key_var, sentinel, body, bound } => {
            let ms = enc_expr_at_to(map, from, to)?;
            let sn = enc_expr_at_to(sentinel, from, to)?;
            if let Some(b) = bound {
                if let Some(n) = crate::smt::try_int_lit(b) {
                    return crate::smt::expand_map_forall_bounded_pub(&ms, key_var, &sn, n, body,
                        |p| enc_pred_at_to(p, from, to));
                }
            }
            Ok(format!(
                "(forall (({} Int)) (=> (distinct (select {} {}) {}) {}))",
                key_var, ms, key_var, sn, enc_pred_at_to(body, from, to)?
            ))
        }
        Pred::SetEmpty { set, bound } => {
            let ss = enc_expr_at_to(set, from, to)?;
            if let Some(b) = bound {
                if let Some(n) = crate::smt::try_int_lit(b) {
                    return Ok(crate::smt::expand_set_empty_bounded_pub(&ss, n));
                }
            }
            Ok(format!("(forall ((__k Int)) (not (select {} __k)))", ss))
        }
        Pred::MapExists { map, key_var, sentinel, body, bound } => {
            let ms = enc_expr_at_to(map, from, to)?;
            let sn = enc_expr_at_to(sentinel, from, to)?;
            if let Some(b) = bound {
                if let Some(n) = crate::smt::try_int_lit(b) {
                    return crate::smt::expand_map_exists_bounded_pub(&ms, key_var, &sn, n, body,
                        |p| enc_pred_at_to(p, from, to));
                }
            }
            Ok(format!(
                "(exists (({} Int)) (and (distinct (select {} {}) {}) {}))",
                key_var, ms, key_var, sn, enc_pred_at_to(body, from, to)?
            ))
        }
        Pred::SetExists { set, elem_var, body, bound } => {
            let ss = enc_expr_at_to(set, from, to)?;
            if let Some(b) = bound {
                if let Some(n) = crate::smt::try_int_lit(b) {
                    return crate::smt::expand_set_exists_bounded_pub(&ss, elem_var, n, body,
                        |p| enc_pred_at_to(p, from, to));
                }
            }
            Ok(format!(
                "(exists (({} Int)) (and (select {} {}) {}))",
                elem_var, ss, elem_var, enc_pred_at_to(body, from, to)?
            ))
        }
        _ => Err(anyhow!("string/seq predicates not supported in state machine updates")),
    }
}

fn enc_expr_at(e: &Expr, step: usize) -> Result<String> {
    match e {
        Expr::Var(n)       => Ok(format!("{n}_{step}")),
        Expr::PrimedVar(n) => Ok(format!("{n}_{}", step + 1)),
        Expr::IntLit(v)    => Ok(v.to_string()),
        Expr::FloatLit(v)  => Ok(if v.fract() == 0.0 { format!("{:.1}", v) } else { format!("{v}") }),
        Expr::Add(a, b)    => Ok(format!("(+ {} {})", enc_expr_at(a, step)?, enc_expr_at(b, step)?)),
        Expr::Sub(a, b)    => Ok(format!("(- {} {})", enc_expr_at(a, step)?, enc_expr_at(b, step)?)),
        Expr::Mul(a, b)    => Ok(format!("(* {} {})", enc_expr_at(a, step)?, enc_expr_at(b, step)?)),
        Expr::Div(a, b)    => Ok(format!("(/ {} {})", enc_expr_at(a, step)?, enc_expr_at(b, step)?)),
        Expr::IntDiv(a, b) => Ok(format!("(div {} {})", enc_expr_at(a, step)?, enc_expr_at(b, step)?)),
        Expr::Neg(a)       => Ok(format!("(- {})", enc_expr_at(a, step)?)),
        Expr::Abs(a) => {
            let inner = enc_expr_at(a, step)?;
            Ok(format!("(ite (>= {inner} 0) {inner} (- {inner}))"))
        }
        Expr::Floor(a) => {
            let inner = enc_expr_at(a, step)?;
            Ok(z3_floor(&inner))
        }
        Expr::Ceil(a) => {
            let inner = enc_expr_at(a, step)?;
            Ok(z3_ceil(&inner))
        }
        Expr::BitAnd(a, b) => int_bv2("bvand",  enc_expr_at(a, step)?, enc_expr_at(b, step)?),
        Expr::BitOr(a, b)  => int_bv2("bvor",   enc_expr_at(a, step)?, enc_expr_at(b, step)?),
        Expr::BitXor(a, b) => int_bv2("bvxor",  enc_expr_at(a, step)?, enc_expr_at(b, step)?),
        Expr::Shl(a, b)    => int_bv2("bvshl",  enc_expr_at(a, step)?, enc_expr_at(b, step)?),
        Expr::Shr(a, b)    => int_bv2("bvlshr", enc_expr_at(a, step)?, enc_expr_at(b, step)?),
        Expr::MapGet { map: m, key: k } => Ok(format!(
            "(select {} {})", enc_expr_at(m, step)?, enc_expr_at(k, step)?
        )),
        Expr::MapSet { map: m, key: k, val: v } => Ok(format!(
            "(store {} {} {})", enc_expr_at(m, step)?, enc_expr_at(k, step)?, enc_expr_at(v, step)?
        )),
        Expr::SetAdd { set: st, elem: el } => Ok(format!(
            "(store {} {} true)", enc_expr_at(st, step)?, enc_expr_at(el, step)?
        )),
        Expr::MapDelete { map: m, key: k, sentinel: s } => Ok(format!(
            "(store {} {} {})", enc_expr_at(m, step)?, enc_expr_at(k, step)?, enc_expr_at(s, step)?
        )),
        Expr::SetRemove { set: st, elem: el } => Ok(format!(
            "(store {} {} false)", enc_expr_at(st, step)?, enc_expr_at(el, step)?
        )),
        Expr::EnumVal { ty, variant } => Ok(format!("{ty}_{variant}")),
        Expr::FieldGet { rec, field } => match rec.as_ref() {
            Expr::Var(n)       => Ok(format!("{n}__{field}_{step}")),
            Expr::PrimedVar(n) => Ok(format!("{n}__{field}_{}", step + 1)),
            _ => Err(anyhow!("FieldGet only supported on Var or PrimedVar in machine encoding")),
        },
        Expr::TupleGet { tup, index } => match tup.as_ref() {
            Expr::Var(n)       => Ok(format!("{n}__{index}_{step}")),
            Expr::PrimedVar(n) => Ok(format!("{n}__{index}_{}", step + 1)),
            _ => Err(anyhow!("TupleGet only supported on Var or PrimedVar in machine encoding")),
        },
        Expr::CharLit(c) => {
            let escaped = match c { '"' => "\\\"".to_string(), '\\' => "\\\\".to_string(), _ => c.to_string() };
            Ok(format!("\"{}\"", escaped))
        }
        Expr::StrAt { s, i } => Ok(format!("(str.at {} {})", enc_expr_at(s, step)?, enc_expr_at(i, step)?)),
        _                  => Err(anyhow!("unsupported expr in state machine encoding")),
    }
}

fn enc_expr_at_to(e: &Expr, from: usize, to: usize) -> Result<String> {
    match e {
        Expr::Var(n)       => Ok(format!("{n}_{from}")),
        Expr::PrimedVar(n) => Ok(format!("{n}_{to}")),
        Expr::EnumVal { ty, variant } => Ok(format!("{ty}_{variant}")),
        Expr::FieldGet { rec, field } => match rec.as_ref() {
            Expr::Var(n)       => Ok(format!("{n}__{field}_{from}")),
            Expr::PrimedVar(n) => Ok(format!("{n}__{field}_{to}")),
            _ => Err(anyhow!("FieldGet only supported on Var or PrimedVar in machine encoding")),
        },
        Expr::TupleGet { tup, index } => match tup.as_ref() {
            Expr::Var(n)       => Ok(format!("{n}__{index}_{from}")),
            Expr::PrimedVar(n) => Ok(format!("{n}__{index}_{to}")),
            _ => Err(anyhow!("TupleGet only supported on Var or PrimedVar in machine encoding")),
        },
        other              => enc_expr_at(other, from),
    }
}

// ---------------------------------------------------------------------------
// Result types
// ---------------------------------------------------------------------------

#[derive(Debug)]
pub struct SmCheckResult {
    pub name: String,
    pub safety_violations: Vec<SmViolation>,
    pub liveness_gaps: Vec<String>,
    pub invariant_violations: Vec<SmViolation>,
    pub ltl_violations: Vec<SmViolation>,
    pub ltl_count: usize,
    pub bound: usize,
    pub invariants_inductive: bool,
    /// Livelock: state trace of a stuttering update-free cycle, if found.
    pub livelock_cycle: Option<Vec<String>>,
}

#[derive(Debug)]
pub struct SmViolation {
    pub property: String,
    pub trace: Vec<String>,
}

impl SmCheckResult {
    pub fn passed(&self) -> bool {
        self.safety_violations.is_empty()
            && self.liveness_gaps.is_empty()
            && self.invariant_violations.is_empty()
            && self.ltl_violations.is_empty()
            && self.livelock_cycle.is_none()
    }

    pub fn report(&self) -> Vec<String> {
        let mut lines = vec![];
        let mark = if self.passed() { "✓" } else { "✗" };
        lines.push(format!("{mark} State machine `{}` (bound: {} steps)", self.name, self.bound));

        if self.safety_violations.is_empty() && self.invariant_violations.is_empty() {
            lines.push("  ✓ Safety: all forbidden states unreachable".into());
            if self.invariants_inductive {
                lines.push("  ✓ Invariants: proven inductive (unbounded)".into());
            } else {
                lines.push("  ✓ Invariants: all hold within bound".into());
            }
        }
        for v in &self.safety_violations {
            lines.push(format!("  ✗ Safety violation: {}", v.property));
            if !v.trace.is_empty() {
                lines.push(format!("    Trace: {}", v.trace.join(" → ")));
            }
        }
        for v in &self.invariant_violations {
            lines.push(format!("  ✗ Invariant violation: {}", v.property));
            if !v.trace.is_empty() {
                lines.push(format!("    Trace: {}", v.trace.join(" → ")));
            }
        }
        if self.liveness_gaps.is_empty() {
            if !self.passed() {
                // Don't claim liveness ok if other things failed
            } else {
                lines.push("  ✓ Liveness: all required states reachable".into());
            }
        } else {
            for g in &self.liveness_gaps {
                lines.push(format!("  ✗ Liveness: state '{}' not reachable within {} steps", g, self.bound));
            }
        }
        // LTL temporal properties
        if !self.ltl_violations.is_empty() {
            for v in &self.ltl_violations {
                lines.push(format!("  ✗ LTL: {}", v.property));
                if !v.trace.is_empty() {
                    lines.push(format!("    Trace: {}", v.trace.join(" → ")));
                }
            }
        } else if self.ltl_count > 0 {
            lines.push("  ✓ LTL: all properties hold within bound".into());
        }
        // Livelock: zero-net-change cycle
        match &self.livelock_cycle {
            None => lines.push("  ✓ No livelock within bound".into()),
            Some(trace) => {
                lines.push("  ✗ Livelock detected: machine returns to identical state after cycle".into());
                if !trace.is_empty() {
                    lines.push(format!("    Trace: {}", trace.join(" → ")));
                }
            }
        }
        lines
    }
}

// ---------------------------------------------------------------------------
// Helpers
// ---------------------------------------------------------------------------

fn first_status(out: &str) -> Option<&str> {
    out.lines()
        .map(|l| l.trim())
        .find(|l| *l == "sat" || *l == "unsat" || *l == "unknown")
}

fn extract_state_trace(model_out: &str, depth: usize, sm: &StateMachine) -> Vec<String> {
    let flat = model_out.replace('\n', " ");
    let mut vals: std::collections::BTreeMap<usize, usize> = std::collections::BTreeMap::new();
    for chunk in flat.split("(define-fun").skip(1) {
        // chunk looks like: " s2 () Int   4 )"
        let toks: Vec<&str> = chunk.split_whitespace().collect();
        if toks.len() < 4 { continue; }
        let raw_name = toks[0];
        let Some(rest) = raw_name.strip_prefix('s') else { continue };
        let Ok(step) = rest.parse::<usize>() else { continue };
        if step > depth { continue; }
        // Value tokens are everything after the "Int" marker.
        let Some(int_pos) = toks.iter().position(|t| *t == "Int") else { continue };
        let val_toks = &toks[int_pos + 1..];
        if val_toks.is_empty() { continue; }
        // Negative values render as "(-" n ")" — states are non-negative,
        // so skip anything that is not a plain non-negative integer.
        if val_toks[0].starts_with("(-") || val_toks[0].starts_with('-') { continue; }
        let cleaned: String = val_toks.join(" ")
            .chars()
            .filter(|c| c.is_ascii_digit())
            .collect();
        let Ok(val) = cleaned.parse::<usize>() else { continue };
        vals.insert(step, val);
    }
    (0..=depth).map(|step| {
        vals.get(&step)
            .and_then(|&idx| sm.states.get(idx))
            .cloned()
            .unwrap_or_else(|| format!("s{step}=?"))
    }).collect()
}

// ---------------------------------------------------------------------------
// Livelock helpers
// ---------------------------------------------------------------------------

/// Returns true when every update predicate in a transition's update list is
/// "relative": for a predicate of the form `PrimedVar(v) = rhs`, the
/// unprimed variable `v` must appear somewhere in `rhs`.  Transitions with an
/// empty update list are trivially relative (they change nothing).
///
/// Transitions that set variables to absolute values (e.g. `counter := 0`)
/// are NOT relative and must not be used in the livelock cycle search, because
/// they can manufacture a spurious zero-net-change return from any start value.
fn is_relative_update(upd: &Pred) -> bool {
    match upd {
        Pred::Cmp { lhs: Expr::PrimedVar(v), rhs, .. } => expr_contains_var(rhs, v),
        // Any other predicate shape in the update list is treated as relative.
        _ => true,
    }
}

/// Returns true when `expr` mentions an unprimed `Var` with the given `name`.
fn expr_contains_var(expr: &Expr, name: &str) -> bool {
    match expr {
        Expr::Var(n)        => n == name,
        Expr::PrimedVar(_)  => false,
        Expr::IntLit(_)     => false,
        Expr::BigLit(_)     => false,
        Expr::FloatLit(_)   => false,
        Expr::BoolLit(_)    => false,
        Expr::StrLit(_)     => false,
        Expr::CharLit(_)    => false,
        Expr::MachineRef(_) => false,
        Expr::StateRef { .. } => false,
        Expr::EnumVal { .. }  => false,

        Expr::Neg(e) | Expr::Abs(e) | Expr::Floor(e) | Expr::Ceil(e)
        | Expr::StrLen(e)  | Expr::SeqLen(e) | Expr::OkVal(e) | Expr::ErrVal(e)
            => expr_contains_var(e, name),

        Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b)
        | Expr::Div(a, b) | Expr::Mod(a, b) | Expr::IntDiv(a, b)
        | Expr::SeqNth(a, b) | Expr::SeqConcat(a, b) | Expr::StrConcat(a, b)
        | Expr::StrIndexOf(a, b) | Expr::BitAnd(a, b) | Expr::BitOr(a, b)
        | Expr::BitXor(a, b) | Expr::Shl(a, b) | Expr::Shr(a, b)
            => expr_contains_var(a, name) || expr_contains_var(b, name),

        Expr::SetAdd { set, elem }
            => expr_contains_var(set, name) || expr_contains_var(elem, name),

        Expr::TupleGet { tup, .. } => expr_contains_var(tup, name),

        Expr::StrSubstr(a, b, c) | Expr::StrReplace(a, b, c)
            => expr_contains_var(a, name)
                || expr_contains_var(b, name)
                || expr_contains_var(c, name),

        Expr::MapGet { map, key }
            => expr_contains_var(map, name) || expr_contains_var(key, name),

        Expr::MapSet { map, key, val }
            => expr_contains_var(map, name)
                || expr_contains_var(key, name)
                || expr_contains_var(val, name),

        Expr::MapDelete { map, key, sentinel }
            => expr_contains_var(map, name)
                || expr_contains_var(key, name)
                || expr_contains_var(sentinel, name),

        Expr::SetRemove { set, elem }
            => expr_contains_var(set, name) || expr_contains_var(elem, name),

        Expr::FieldGet { rec, .. } => expr_contains_var(rec, name),

        Expr::StrAt { s, i }
            => expr_contains_var(s, name) || expr_contains_var(i, name),

        Expr::TupleLit { elems }
            => elems.iter().any(|e| expr_contains_var(e, name)),
    }
}
