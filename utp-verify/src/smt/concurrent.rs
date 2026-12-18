/// Concurrent system verification via bounded interleaving (SMT-LIB2 / Z3).
///
/// Step semantics: at each discrete step exactly ONE component fires
/// one of its enabled transitions; all other components stutter (state
/// unchanged, shared vars unchanged by them).  Shared integer variables
/// are carried across all steps.
///
/// Safety:  no reachable interleaving (up to MAX_DEPTH steps) leads to
///          a joint-invariant violation or a forbidden state combination.
/// Deadlock: at every reachable step at least one transition is enabled.

use anyhow::{anyhow, Result};
use std::fmt::Write as FmtWrite;

use crate::ir::{ConcurrentSystem, CmpOp, Expr, Pred, StateMachine, Transition};
use crate::smt::int_bv2;

const MAX_DEPTH: usize = 12;

// ---------------------------------------------------------------------------
// Public API
// ---------------------------------------------------------------------------

pub struct ConcurrentChecker<'a> {
    z3: &'a str,
}

impl<'a> ConcurrentChecker<'a> {
    pub fn new(z3: &'a str) -> Self { Self { z3 } }

    pub fn check(&self, sys: &ConcurrentSystem) -> Result<ConcurrentResult> {
        let mut inv_violations: Vec<ConcurrentViolation> = vec![];
        let mut deadlock_at: Option<usize> = None;

        // Resolve state indices up front for every component
        let resolutions: Vec<_> = sys.components.iter()
            .map(|c| (&c.name, &c.machine))
            .collect();

        for depth in 1..=MAX_DEPTH {
            // --- Joint invariant check ---
            for (i, inv) in sys.joint_invariants.iter().enumerate() {
                if inv_violations.iter().any(|v| v.inv_index == i) {
                    continue; // already found
                }
                if let Some(trace) = self.check_inv_violation(sys, inv, depth, &resolutions)? {
                    inv_violations.push(ConcurrentViolation {
                        inv_index: i,
                        depth,
                        trace,
                    });
                }
            }

            // --- Deadlock check ---
            if deadlock_at.is_none() {
                if self.check_deadlock(sys, depth, &resolutions)? {
                    deadlock_at = Some(depth);
                }
            }
        }

        Ok(ConcurrentResult {
            name: sys.name.clone(),
            bound: MAX_DEPTH,
            inv_violations,
            deadlock_at,
        })
    }

    // -----------------------------------------------------------------------
    // Invariant violation search
    // -----------------------------------------------------------------------

    fn check_inv_violation(
        &self,
        sys: &ConcurrentSystem,
        inv: &Pred,
        depth: usize,
        res: &[(&String, &StateMachine)],
    ) -> Result<Option<Vec<String>>> {
        let mut s = String::new();
        self.declare_vars(&mut s, sys, depth);
        self.assert_initial(&mut s, sys);
        for step in 0..depth {
            self.assert_step(&mut s, sys, step, res)?;
        }
        // Negate invariant at final step
        let inv_enc = enc_pred_concurrent(inv, depth, sys, res)?;
        writeln!(s, "(assert (not {inv_enc}))").unwrap();
        writeln!(s, "(check-sat)").unwrap();

        let out = self.run(&s)?;
        if first_status(&out) == Some("sat") {
            let mut ms = s.clone();
            writeln!(ms, "(get-model)").unwrap();
            let model = self.run(&ms)?;
            return Ok(Some(extract_trace(&model, depth, sys)));
        }
        Ok(None)
    }

    // -----------------------------------------------------------------------
    // Deadlock search
    // -----------------------------------------------------------------------

    fn check_deadlock(
        &self,
        sys: &ConcurrentSystem,
        depth: usize,
        res: &[(&String, &StateMachine)],
    ) -> Result<bool> {
        let mut s = String::new();
        self.declare_vars(&mut s, sys, depth);
        self.assert_initial(&mut s, sys);
        for step in 0..depth - 1 {
            self.assert_step(&mut s, sys, step, res)?;
        }
        // At the final step no transition is enabled from any component
        let arms: Result<Vec<String>> = sys.components.iter()
            .flat_map(|c| c.machine.transitions.iter().map(move |t| (c, t)))
            .map(|(c, t)| {
                let from_idx = c.machine.state_index(&t.from)
                    .ok_or_else(|| anyhow!("state '{}' not found in '{}'", t.from, c.name))?;
                let guard = enc_pred_concurrent(&t.guard, depth - 1, sys, res)?;
                Ok(format!(
                    "(and (= {comp}_{} {from_idx}) {guard})",
                    depth - 1,
                    comp = comp_state_var(&c.name),
                ))
            })
            .collect();
        let arms = arms?;
        if arms.is_empty() { return Ok(false); }
        // Deadlock iff none of the arms are satisfiable
        writeln!(s, "(assert (not (or {})))", arms.join(" ")).unwrap();
        writeln!(s, "(check-sat)").unwrap();
        let out = self.run(&s)?;
        Ok(first_status(&out) == Some("sat"))
    }

    // -----------------------------------------------------------------------
    // Script builders
    // -----------------------------------------------------------------------

    fn declare_vars(&self, s: &mut String, sys: &ConcurrentSystem, depth: usize) {
        // Emit enum constants from all component machines (deduplicated by name).
        let mut seen_enums: std::collections::HashSet<String> = std::collections::HashSet::new();
        for c in &sys.components {
            for e in &c.machine.enums {
                if seen_enums.insert(e.name.clone()) {
                    s.push_str(&crate::smt::enum_decls(std::slice::from_ref(e)));
                }
            }
        }
        for step in 0..=depth {
            // One Int per component representing its current state index
            for c in &sys.components {
                writeln!(s, "(declare-fun {} () Int)", comp_state_var_at(&c.name, step)).unwrap();
            }
            // Shared data variables — sort depends on var type
            // (Float → Real, Map/Set → Z3 Array sort, default Int)
            for v in &sys.vars {
                let sort = match &v.ty {
                    crate::ir::Ty::Float => "Real".to_string(),
                    crate::ir::Ty::MapT { .. } | crate::ir::Ty::SetT { .. } =>
                        crate::smt::z3_sort(&v.ty).unwrap_or_else(|_| "Int".to_string()),
                    _ => "Int".to_string(),
                };
                writeln!(s, "(declare-fun {}_{step} () {sort})", v.name).unwrap();
            }
        }
        // Selector variable: at each step which component fired (0..n)
        for step in 0..depth {
            writeln!(s, "(declare-fun __sel_{step} () Int)").unwrap();
        }
    }

    fn assert_initial(&self, s: &mut String, sys: &ConcurrentSystem) {
        for c in &sys.components {
            let idx = c.machine.state_index(&c.machine.initial).unwrap_or(0);
            writeln!(s, "(assert (= {} {idx}))", comp_state_var_at(&c.name, 0)).unwrap();
        }
        for v in &sys.vars {
            match &v.ty {
                // Array-sorted vars: no initial value constraint (Z3 chooses freely)
                crate::ir::Ty::MapT { .. } | crate::ir::Ty::SetT { .. } => {}
                _ => writeln!(s, "(assert (= {}_0 0))", v.name).unwrap(),
            }
        }
    }

    fn assert_step(
        &self,
        s: &mut String,
        sys: &ConcurrentSystem,
        step: usize,
        res: &[(&String, &StateMachine)],
    ) -> Result<()> {
        // Selector bounded
        writeln!(s, "(assert (>= __sel_{step} 0))").unwrap();
        writeln!(s, "(assert (< __sel_{step} {}))", sys.components.len()).unwrap();

        // For each component i: if sel==i then exactly that component fires;
        // otherwise component i stutters.
        for (ci, comp) in sys.components.iter().enumerate() {
            let fires = self.encode_component_fires(sys, comp, step, res)?;
            let stutters = self.encode_component_stutters(comp, step);
            writeln!(
                s,
                "(assert (ite (= __sel_{step} {ci}) {fires} {stutters}))"
            ).unwrap();
        }
        // Shared vars not touched by firing component also stutter — handled
        // inside encode_component_fires via explicit equalities for vars not
        // in the transition's update.
        Ok(())
    }

    fn encode_component_fires(
        &self,
        sys: &ConcurrentSystem,
        comp: &crate::ir::MachineComponent,
        step: usize,
        res: &[(&String, &StateMachine)],
    ) -> Result<String> {
        if comp.machine.transitions.is_empty() {
            return Ok("false".into());
        }
        let arms: Result<Vec<String>> = comp.machine.transitions.iter().map(|t| {
            let from_idx = comp.machine.state_index(&t.from)
                .ok_or_else(|| anyhow!("state '{}' not found", t.from))?;
            let to_idx = comp.machine.state_index(&t.to)
                .ok_or_else(|| anyhow!("state '{}' not found", t.to))?;
            let guard = enc_pred_concurrent(&t.guard, step, sys, res)?;
            let mut conds = vec![
                format!("(= {} {from_idx})", comp_state_var_at(&comp.name, step)),
                format!("(= {} {to_idx})", comp_state_var_at(&comp.name, step + 1)),
                guard,
            ];
            // Data variable updates
            let updated_vars: std::collections::HashSet<String> = t.update.iter()
                .filter_map(|p| extract_primed_var_name(p))
                .collect();
            for upd in &t.update {
                conds.push(enc_pred_concurrent_update(upd, step, sys, res)?);
            }
            // Stutter all shared vars not updated
            for v in &sys.vars {
                if !updated_vars.contains(&v.name) {
                    conds.push(format!("(= {}_{} {}_{})", v.name, step + 1, v.name, step));
                }
            }
            Ok(format!("(and {})", conds.join(" ")))
        }).collect();
        Ok(format!("(or {})", arms?.join(" ")))
    }

    fn encode_component_stutters(
        &self,
        comp: &crate::ir::MachineComponent,
        step: usize,
    ) -> String {
        format!(
            "(= {} {})",
            comp_state_var_at(&comp.name, step + 1),
            comp_state_var_at(&comp.name, step),
        )
    }

    fn run(&self, script: &str) -> Result<String> {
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
        Ok(String::from_utf8_lossy(&child.wait_with_output()?.stdout).into_owned())
    }
}

// ---------------------------------------------------------------------------
// Naming helpers
// ---------------------------------------------------------------------------

fn comp_state_var(comp: &str) -> String { format!("__s_{comp}") }
fn comp_state_var_at(comp: &str, step: usize) -> String { format!("__s_{comp}_{step}") }

// ---------------------------------------------------------------------------
// Predicate encoder for concurrent context
// ---------------------------------------------------------------------------

fn enc_pred_concurrent(
    p: &Pred,
    step: usize,
    sys: &ConcurrentSystem,
    res: &[(&String, &StateMachine)],
) -> Result<String> {
    match p {
        Pred::True  => Ok("true".into()),
        Pred::False => Ok("false".into()),
        Pred::Cmp { lhs, op, rhs } => {
            let l = enc_expr_concurrent(lhs, step, sys, res)?;
            let r = enc_expr_concurrent(rhs, step, sys, res)?;
            let sym = match op {
                CmpOp::Eq => "=", CmpOp::Ne => "distinct",
                CmpOp::Lt => "<", CmpOp::Le => "<=",
                CmpOp::Gt => ">", CmpOp::Ge => ">=",
            };
            Ok(format!("({sym} {l} {r})"))
        }
        Pred::And(ps) => {
            let v: Result<Vec<_>> = ps.iter().map(|p| enc_pred_concurrent(p, step, sys, res)).collect();
            Ok(format!("(and {})", v?.join(" ")))
        }
        Pred::Or(ps) => {
            let v: Result<Vec<_>> = ps.iter().map(|p| enc_pred_concurrent(p, step, sys, res)).collect();
            Ok(format!("(or {})", v?.join(" ")))
        }
        Pred::Not(inner) => Ok(format!("(not {})", enc_pred_concurrent(inner, step, sys, res)?)),
        Pred::Implies(a, b) => Ok(format!(
            "(=> {} {})",
            enc_pred_concurrent(a, step, sys, res)?,
            enc_pred_concurrent(b, step, sys, res)?,
        )),
        Pred::MapHasKey { map, key, sentinel } => Ok(format!(
            "(distinct (select {} {}) {})",
            enc_expr_concurrent(map, step, sys, res)?,
            enc_expr_concurrent(key, step, sys, res)?,
            enc_expr_concurrent(sentinel, step, sys, res)?
        )),
        Pred::SetContains { set, elem } => Ok(format!(
            "(select {} {})",
            enc_expr_concurrent(set, step, sys, res)?,
            enc_expr_concurrent(elem, step, sys, res)?
        )),
        Pred::SetSubset { .. } => Err(anyhow!("SetSubset not yet supported")),
        _ => Err(anyhow!("string/seq/quantifier predicates not supported in concurrent guards")),
    }
}

/// For transition updates: PrimedVar refers to step+1
fn enc_pred_concurrent_update(
    p: &Pred,
    step: usize,
    sys: &ConcurrentSystem,
    res: &[(&String, &StateMachine)],
) -> Result<String> {
    match p {
        Pred::Cmp { lhs, op, rhs } => {
            let l = enc_expr_concurrent_update(lhs, step)?;
            let r = enc_expr_concurrent_update(rhs, step)?;
            let sym = match op {
                CmpOp::Eq => "=", CmpOp::Ne => "distinct",
                CmpOp::Lt => "<", CmpOp::Le => "<=",
                CmpOp::Gt => ">", CmpOp::Ge => ">=",
            };
            Ok(format!("({sym} {l} {r})"))
        }
        Pred::And(ps) => {
            let v: Result<Vec<_>> = ps.iter()
                .map(|p| enc_pred_concurrent_update(p, step, sys, res))
                .collect();
            Ok(format!("(and {})", v?.join(" ")))
        }
        Pred::Or(ps) => {
            let v: Result<Vec<_>> = ps.iter()
                .map(|p| enc_pred_concurrent_update(p, step, sys, res))
                .collect();
            Ok(format!("(or {})", v?.join(" ")))
        }
        Pred::MapHasKey { map, key, sentinel } => Ok(format!(
            "(distinct (select {} {}) {})",
            enc_expr_concurrent_update(map, step)?,
            enc_expr_concurrent_update(key, step)?,
            enc_expr_concurrent_update(sentinel, step)?
        )),
        Pred::SetContains { set, elem } => Ok(format!(
            "(select {} {})",
            enc_expr_concurrent_update(set, step)?,
            enc_expr_concurrent_update(elem, step)?
        )),
        Pred::SetSubset { .. } => Err(anyhow!("SetSubset not yet supported")),
        _ => enc_pred_concurrent(p, step, sys, res),
    }
}

fn enc_expr_concurrent(
    e: &Expr,
    step: usize,
    sys: &ConcurrentSystem,
    res: &[(&String, &StateMachine)],
) -> Result<String> {
    match e {
        Expr::Var(n)       => Ok(format!("{n}_{step}")),
        Expr::PrimedVar(n) => Ok(format!("{n}_{}", step + 1)),
        Expr::IntLit(v)    => Ok(v.to_string()),
        Expr::FloatLit(v)  => Ok(if v.fract() == 0.0 { format!("{:.1}", v) } else { format!("{v}") }),
        Expr::Add(a, b)    => Ok(format!("(+ {} {})",
            enc_expr_concurrent(a, step, sys, res)?,
            enc_expr_concurrent(b, step, sys, res)?)),
        Expr::Sub(a, b)    => Ok(format!("(- {} {})",
            enc_expr_concurrent(a, step, sys, res)?,
            enc_expr_concurrent(b, step, sys, res)?)),
        Expr::Mul(a, b)    => Ok(format!("(* {} {})",
            enc_expr_concurrent(a, step, sys, res)?,
            enc_expr_concurrent(b, step, sys, res)?)),
        Expr::Div(a, b)    => Ok(format!("(/ {} {})",
            enc_expr_concurrent(a, step, sys, res)?,
            enc_expr_concurrent(b, step, sys, res)?)),
        Expr::Neg(a)       => Ok(format!("(- {})",
            enc_expr_concurrent(a, step, sys, res)?)),
        Expr::Abs(a) => {
            let inner = enc_expr_concurrent(a, step, sys, res)?;
            Ok(format!("(ite (>= {inner} 0.0) {inner} (- 0.0 {inner}))"))
        }
        Expr::Floor(a) => {
            let inner = enc_expr_concurrent(a, step, sys, res)?;
            Ok(format!("(to_real (to_int {inner}))"))
        }
        Expr::Ceil(a) => {
            let inner = enc_expr_concurrent(a, step, sys, res)?;
            Ok(format!("(- 0.0 (to_real (to_int (- 0.0 {inner}))))"))
        }
        Expr::BitAnd(a, b) => int_bv2("bvand",
            enc_expr_concurrent(a, step, sys, res)?,
            enc_expr_concurrent(b, step, sys, res)?),
        Expr::BitOr(a, b)  => int_bv2("bvor",
            enc_expr_concurrent(a, step, sys, res)?,
            enc_expr_concurrent(b, step, sys, res)?),
        Expr::BitXor(a, b) => int_bv2("bvxor",
            enc_expr_concurrent(a, step, sys, res)?,
            enc_expr_concurrent(b, step, sys, res)?),
        Expr::Shl(a, b)   => int_bv2("bvshl",
            enc_expr_concurrent(a, step, sys, res)?,
            enc_expr_concurrent(b, step, sys, res)?),
        Expr::Shr(a, b)   => int_bv2("bvlshr",
            enc_expr_concurrent(a, step, sys, res)?,
            enc_expr_concurrent(b, step, sys, res)?),
        Expr::MachineRef(comp) => Ok(comp_state_var_at(comp, step)),
        Expr::StateRef { machine, state } => {
            let sm = res.iter()
                .find(|(n, _)| n.as_str() == machine.as_str())
                .map(|(_, m)| m)
                .ok_or_else(|| anyhow!("machine '{}' not found in system", machine))?;
            let idx = sm.state_index(state)
                .ok_or_else(|| anyhow!("state '{}' not found in '{}'", state, machine))?;
            Ok(idx.to_string())
        }
        Expr::MapGet { map: m, key: k } => Ok(format!(
            "(select {} {})",
            enc_expr_concurrent(m, step, sys, res)?,
            enc_expr_concurrent(k, step, sys, res)?
        )),
        Expr::MapSet { map: m, key: k, val: v } => Ok(format!(
            "(store {} {} {})",
            enc_expr_concurrent(m, step, sys, res)?,
            enc_expr_concurrent(k, step, sys, res)?,
            enc_expr_concurrent(v, step, sys, res)?
        )),
        Expr::SetAdd { set: st, elem: el } => Ok(format!(
            "(store {} {} true)",
            enc_expr_concurrent(st, step, sys, res)?,
            enc_expr_concurrent(el, step, sys, res)?
        )),
        Expr::EnumVal { ty, variant } => Ok(format!("{ty}_{variant}")),
        Expr::FieldGet { rec, field } => match rec.as_ref() {
            Expr::Var(n)       => Ok(format!("{n}__{field}_{step}")),
            Expr::PrimedVar(n) => Ok(format!("{n}__{field}_{}", step + 1)),
            _ => Err(anyhow!("FieldGet only supported on Var or PrimedVar in concurrent encoding")),
        },
        _ => Err(anyhow!("unsupported expr in concurrent encoding")),
    }
}

fn enc_expr_concurrent_update(e: &Expr, step: usize) -> Result<String> {
    match e {
        Expr::Var(n)       => Ok(format!("{n}_{step}")),
        Expr::PrimedVar(n) => Ok(format!("{n}_{}", step + 1)),
        Expr::IntLit(v)    => Ok(v.to_string()),
        Expr::FloatLit(v)  => Ok(if v.fract() == 0.0 { format!("{:.1}", v) } else { format!("{v}") }),
        Expr::Add(a, b)    => Ok(format!("(+ {} {})",
            enc_expr_concurrent_update(a, step)?,
            enc_expr_concurrent_update(b, step)?)),
        Expr::Sub(a, b)    => Ok(format!("(- {} {})",
            enc_expr_concurrent_update(a, step)?,
            enc_expr_concurrent_update(b, step)?)),
        Expr::Mul(a, b)    => Ok(format!("(* {} {})",
            enc_expr_concurrent_update(a, step)?,
            enc_expr_concurrent_update(b, step)?)),
        Expr::Div(a, b)    => Ok(format!("(/ {} {})",
            enc_expr_concurrent_update(a, step)?,
            enc_expr_concurrent_update(b, step)?)),
        Expr::Neg(a)       => Ok(format!("(- {})",
            enc_expr_concurrent_update(a, step)?)),
        Expr::Abs(a) => {
            let inner = enc_expr_concurrent_update(a, step)?;
            Ok(format!("(ite (>= {inner} 0.0) {inner} (- 0.0 {inner}))"))
        }
        Expr::Floor(a) => {
            let inner = enc_expr_concurrent_update(a, step)?;
            Ok(format!("(to_real (to_int {inner}))"))
        }
        Expr::Ceil(a) => {
            let inner = enc_expr_concurrent_update(a, step)?;
            Ok(format!("(- 0.0 (to_real (to_int (- 0.0 {inner}))))"))
        }
        Expr::BitAnd(a, b) => int_bv2("bvand",
            enc_expr_concurrent_update(a, step)?,
            enc_expr_concurrent_update(b, step)?),
        Expr::BitOr(a, b)  => int_bv2("bvor",
            enc_expr_concurrent_update(a, step)?,
            enc_expr_concurrent_update(b, step)?),
        Expr::BitXor(a, b) => int_bv2("bvxor",
            enc_expr_concurrent_update(a, step)?,
            enc_expr_concurrent_update(b, step)?),
        Expr::Shl(a, b)    => int_bv2("bvshl",
            enc_expr_concurrent_update(a, step)?,
            enc_expr_concurrent_update(b, step)?),
        Expr::Shr(a, b)    => int_bv2("bvlshr",
            enc_expr_concurrent_update(a, step)?,
            enc_expr_concurrent_update(b, step)?),
        Expr::MachineRef(comp) => Ok(comp_state_var_at(comp, step + 1)),
        Expr::MapGet { map: m, key: k } => Ok(format!(
            "(select {} {})",
            enc_expr_concurrent_update(m, step)?,
            enc_expr_concurrent_update(k, step)?
        )),
        Expr::MapSet { map: m, key: k, val: v } => Ok(format!(
            "(store {} {} {})",
            enc_expr_concurrent_update(m, step)?,
            enc_expr_concurrent_update(k, step)?,
            enc_expr_concurrent_update(v, step)?
        )),
        Expr::SetAdd { set: st, elem: el } => Ok(format!(
            "(store {} {} true)",
            enc_expr_concurrent_update(st, step)?,
            enc_expr_concurrent_update(el, step)?
        )),
        Expr::EnumVal { ty, variant } => Ok(format!("{ty}_{variant}")),
        Expr::FieldGet { rec, field } => match rec.as_ref() {
            Expr::Var(n)       => Ok(format!("{n}__{field}_{step}")),
            Expr::PrimedVar(n) => Ok(format!("{n}__{field}_{}", step + 1)),
            _ => Err(anyhow!("FieldGet only supported on Var or PrimedVar in concurrent update encoding")),
        },
        _ => Err(anyhow!("unsupported expr in update encoding")),
    }
}

fn extract_primed_var_name(p: &Pred) -> Option<String> {
    if let Pred::Cmp { lhs: Expr::PrimedVar(n), .. } = p {
        return Some(n.clone());
    }
    None
}

// ---------------------------------------------------------------------------
// Result types
// ---------------------------------------------------------------------------

#[derive(Debug)]
pub struct ConcurrentViolation {
    pub inv_index: usize,
    pub depth: usize,
    pub trace: Vec<String>,
}

#[derive(Debug)]
pub struct ConcurrentResult {
    pub name: String,
    pub bound: usize,
    pub inv_violations: Vec<ConcurrentViolation>,
    pub deadlock_at: Option<usize>,
}

impl ConcurrentResult {
    pub fn passed(&self) -> bool {
        self.inv_violations.is_empty() && self.deadlock_at.is_none()
    }

    pub fn report(&self) -> Vec<String> {
        let mut lines = vec![];
        let mark = if self.passed() { "✓" } else { "✗" };
        lines.push(format!("{mark} Concurrent system `{}` (bound: {} steps)", self.name, self.bound));
        if self.inv_violations.is_empty() {
            lines.push("  ✓ All joint invariants hold within bound".into());
        }
        for v in &self.inv_violations {
            lines.push(format!("  ✗ Joint invariant #{} violated at depth {}", v.inv_index + 1, v.depth));
            if !v.trace.is_empty() {
                lines.push(format!("    Trace: {}", v.trace.join(" → ")));
            }
        }
        match self.deadlock_at {
            None => lines.push("  ✓ No deadlock within bound".into()),
            Some(d) => lines.push(format!("  ✗ Deadlock reachable at depth {d}")),
        }
        lines
    }
}

// ---------------------------------------------------------------------------
// Helpers
// ---------------------------------------------------------------------------

fn first_status(out: &str) -> Option<&str> {
    out.lines().map(|l| l.trim())
        .find(|l| *l == "sat" || *l == "unsat" || *l == "unknown")
}

fn extract_trace(model_out: &str, depth: usize, sys: &ConcurrentSystem) -> Vec<String> {
    let flat = model_out.replace('\n', " ");
    // For each step build: "CompA=stateX, CompB=stateY, var=N"
    (0..=depth).map(|step| {
        let mut parts = vec![];
        for comp in &sys.components {
            let var = comp_state_var_at(&comp.name, step);
            // Find value in model
            for chunk in flat.split("(define-fun").skip(1) {
                let toks: Vec<&str> = chunk.split_whitespace().collect();
                if toks.first() != Some(&var.as_str()) { continue; }
                if let Some(int_pos) = toks.iter().position(|t| *t == "Int") {
                    if let Some(val_tok) = toks.get(int_pos + 1) {
                        let n: String = val_tok.chars().filter(|c| c.is_ascii_digit()).collect();
                        if let Ok(idx) = n.parse::<usize>() {
                            if let Some(sname) = comp.machine.states.get(idx) {
                                parts.push(format!("{}={}", comp.name, sname));
                            }
                        }
                    }
                }
                break;
            }
        }
        parts.join(", ")
    }).collect()
}
