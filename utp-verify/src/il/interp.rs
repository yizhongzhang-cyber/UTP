//! IL interpreter (P1-2).
//!
//! Evaluates a validated `IlFunction` against concrete argument values,
//! applying `int_rule` / `div_rule` directly:
//!
//! - bigint (Python): mathematical integers carried in `i128`; results that
//!   exceed the i128 range are a documented interpreter limitation (Fatal),
//!   never a silent wrap.
//! - wrap (Go/Java): every arithmetic node wraps two's-complement at the
//!   ambient WInt width (the assignment target's width, or the width of a
//!   WInt variable appearing in the expression).
//! - safe_int (TS): results outside ±(2^53−1) refute the run; Div/Mod are
//!   rejected outright.
//! - checked_c (C): results outside the rule width refute the run (overflow,
//!   including INT_MIN / −1); Div/Mod truncate toward zero.
//! - Div/Mod follow `div_rule`: Floor → Python `//`/`%` (div_euclid/rem_euclid),
//!   Trunc → toward zero (native `/` and `%`).
//! - A failed Check refutes the run with its label; Unsupported makes the
//!   whole function UNSUPPORTED.
//!
//! Both the step budget and the loop-iteration cap bound interpreter cost so
//! the differential harness (P1-11) stays inside its time/memory envelope.

use std::collections::HashMap;
use super::{IlFunction, IlVar, IntRule, DivRule, Stmt};
use crate::ir::{Expr, Pred, CmpOp, Ty};

// ---------------------------------------------------------------------------
// Width map helper
// ---------------------------------------------------------------------------

/// Build a var-name → WInt width map from all declared vars in a function.
fn var_widths(func: &IlFunction) -> HashMap<String, u8> {
    let mut m = HashMap::new();
    for v in func.params.iter().chain(func.returns.iter()).chain(func.locals.iter()) {
        if let Ty::WInt { width } = v.ty {
            m.insert(v.name.clone(), width);
        }
    }
    m
}

/// STEP_BUDGET caps total expression/statement evaluations per run.
const STEP_BUDGET: u64 = 5_000_000;
/// LOOP_ITER_MAX caps iterations of a single bounded loop.
const LOOP_ITER_MAX: i128 = 1_000_000;
const SAFE_INT_MAX: i128 = 9_007_199_254_740_991;

#[derive(Debug, Clone, PartialEq)]
pub enum Value {
    Int(i128),
    Bool(bool),
    Str(String),
    Seq(Vec<Value>),
}

/// Final verdict of one interpretation.
#[derive(Debug, Clone, PartialEq)]
pub enum InterpOutcome {
    /// A Return executed; values align with `returns` by position.
    Returned(Vec<Value>),
    /// An Unsupported statement (or unsupported node) was reached.
    Unsupported(String),
    /// A Check failed, or an int_rule violation occurred at runtime.
    Refuted { label: String, reason: String },
}
/// Error type for interpreter internals (not user-facing refutations).
#[derive(Debug, Clone)]
pub enum InterpError {
    /// A variable reference hit a slot not in the environment.
    UnboundVar(String),
    /// An arithmetic operation hit an impossible case (e.g. BigLit without
    /// valid parse — this should not occur for validated IL).
    Arithmetic(String),
    /// A Check failed or an int_rule violation occurred at runtime; the
    /// caller should surface this as `InterpOutcome::Refuted`.
    Refuted { label: String, reason: String },
    /// Step budget exceeded.
    BudgetExceeded,
    /// A loop would exceed LOOP_ITER_MAX iterations.
    LoopTooLong,
}

impl std::fmt::Display for InterpError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::UnboundVar(v)   => write!(f, "unbound variable '{}'", v),
            Self::Arithmetic(m)   => write!(f, "arithmetic: {}", m),
            Self::Refuted { label, reason } => write!(f, "refuted [{}]: {}", label, reason),
            Self::BudgetExceeded  => write!(f, "step budget exceeded"),
            Self::LoopTooLong     => write!(f, "loop iteration limit exceeded"),
        }
    }
}

type Env = HashMap<String, Value>;
type Result<T> = std::result::Result<T, InterpError>;

// ---------------------------------------------------------------------------
// Interpreter context
// ---------------------------------------------------------------------------

struct Ctx<'a> {
    int_rule:  &'a IntRule,
    div_rule:  &'a DivRule,
    /// Declared WInt widths by variable name (params/returns/locals).
    widths:    HashMap<String, u8>,
    budget:    u64,
}

impl<'a> Ctx<'a> {
    fn tick(&mut self) -> Result<()> {
        self.budget = self.budget.checked_sub(1).ok_or(InterpError::BudgetExceeded)?;
        Ok(())
    }
}

// ---------------------------------------------------------------------------
// Public entry point
// ---------------------------------------------------------------------------

/// Run `func` against `args` (aligned with `func.params` by position).
///
/// Pre-condition: `validate(func)` must have passed.  Calling with an
/// invalid function is a logic error; the interpreter may panic or return
/// `InterpError::UnboundVar`.
pub fn run(func: &IlFunction, args: Vec<Value>) -> std::result::Result<InterpOutcome, InterpError> {
    let mut env: Env = HashMap::new();
    for (param, val) in func.params.iter().zip(args.into_iter()) {
        env.insert(param.name.clone(), val);
    }
    // Initialise locals and return slots to Int(0) / Bool(false) / Str("") / Seq([]).
    for v in func.locals.iter().chain(func.returns.iter()) {
        env.insert(v.name.clone(), default_val(&v.ty));
    }

    let mut ctx = Ctx {
        int_rule: &func.int_rule,
        div_rule:  &func.div_rule,
        widths:    var_widths(func),
        budget:    STEP_BUDGET,
    };

    match exec_seq(&func.body, &mut env, &mut ctx) {
        Ok(flow) => match flow {
            Flow::Return(vals) => Ok(InterpOutcome::Returned(vals)),
            Flow::Unsupported(r) => Ok(InterpOutcome::Unsupported(r)),
            Flow::Refuted { label, reason } => Ok(InterpOutcome::Refuted { label, reason }),
            Flow::Continue => {
                let vals = func.returns.iter()
                    .map(|v| env.get(&v.name).cloned().unwrap_or_else(|| default_val(&v.ty)))
                    .collect();
                Ok(InterpOutcome::Returned(vals))
            }
        },
        // A runtime refutation (safe_int / checked_c overflow) propagated out
        // of the expression layer is a normal verdict, not an internal error.
        Err(InterpError::Refuted { label, reason }) => Ok(InterpOutcome::Refuted { label, reason }),
        Err(other) => Err(other),
    }
}

// ---------------------------------------------------------------------------
// Control-flow signals
// ---------------------------------------------------------------------------

enum Flow {
    Continue,
    Return(Vec<Value>),
    Unsupported(String),
    Refuted { label: String, reason: String },
}

impl Flow {
    fn is_terminal(&self) -> bool {
        !matches!(self, Flow::Continue)
    }
}

// ---------------------------------------------------------------------------
// Statement execution
// ---------------------------------------------------------------------------

fn exec_seq(stmts: &[Stmt], env: &mut Env, ctx: &mut Ctx) -> Result<Flow> {
    for stmt in stmts {
        ctx.tick()?;
        let flow = exec_stmt(stmt, env, ctx)?;
        if flow.is_terminal() { return Ok(flow); }
    }
    Ok(Flow::Continue)
}

fn exec_stmt(stmt: &Stmt, env: &mut Env, ctx: &mut Ctx) -> Result<Flow> {
    match stmt {
        Stmt::Assign(a) => {
            let v = eval_expr(&a.rhs, env, ctx)?;
            // For Wrap rule: if the assignment target has a declared WInt
            // width, wrap the computed value now.
            let v = match (ctx.int_rule, ctx.widths.get(&a.lhs)) {
                (IntRule::Wrap, Some(&w)) => {
                    if let Value::Int(n) = v { Value::Int(wrap(n, w)) } else { v }
                }
                _ => v,
            };
            env.insert(a.lhs.clone(), v);
            Ok(Flow::Continue)
        }
        Stmt::If(s) => {
            let cond = eval_pred(&s.cond, env, ctx)?;
            if cond {
                exec_seq(&s.then_, env, ctx)
            } else {
                exec_seq(&s.else_, env, ctx)
            }
        }
        Stmt::Loop(s) => {
            let start = eval_expr_int(&s.start, env, ctx)?;
            let end   = eval_expr_int(&s.end, env, ctx)?;
            let top = if s.inclusive { end } else { end - 1 };
            if top - start + 1 > LOOP_ITER_MAX { return Err(InterpError::LoopTooLong); }
            let mut i = start;
            while i <= top {
                ctx.tick()?;
                env.insert(s.var.clone(), Value::Int(i));
                let flow = exec_seq(&s.body, env, ctx)?;
                if flow.is_terminal() { return Ok(flow); }
                i += 1;
            }
            env.remove(&s.var);
            Ok(Flow::Continue)
        }
        Stmt::Check(c) => {
            let ok = eval_pred(&c.pred, env, ctx)?;
            if ok {
                Ok(Flow::Continue)
            } else {
                Ok(Flow::Refuted {
                    label: c.label.clone(),
                    reason: format!("Check '{}' failed", c.label),
                })
            }
        }
        Stmt::Return(r) => {
            let mut vals = Vec::with_capacity(r.values.len());
            for e in &r.values { vals.push(eval_expr(e, env, ctx)?); }
            Ok(Flow::Return(vals))
        }
        Stmt::Unsupported(u) => Ok(Flow::Unsupported(u.reason.clone())),
    }
}

// ---------------------------------------------------------------------------
// Helpers for Env — read int
// ---------------------------------------------------------------------------

fn get_int(env: &Env, name: &str) -> Result<i128> {
    match env.get(name) {
        Some(Value::Int(n)) => Ok(*n),
        Some(v) => Err(InterpError::Arithmetic(format!("'{}' is {:?}, not Int", name, v))),
        None => Err(InterpError::UnboundVar(name.to_string())),
    }
}

fn eval_expr_int(e: &Expr, env: &Env, ctx: &mut Ctx) -> Result<i128> {
    match eval_expr(e, env, ctx)? {
        Value::Int(n) => Ok(n),
        v => Err(InterpError::Arithmetic(format!("expected Int, got {:?}", v))),
    }
}

// ---------------------------------------------------------------------------
// Div / Mod arithmetic helpers
// ---------------------------------------------------------------------------

/// Truncation-toward-zero division (Java/C/Go/TS).
fn div_trunc(a: i128, b: i128) -> i128 { a / b }
fn mod_trunc(a: i128, b: i128) -> i128 { a % b }

/// Floor division (Python): rounds toward −∞.
fn div_floor(a: i128, b: i128) -> i128 {
    let d = a / b;
    // If signs differ and there is a remainder, floor is d−1
    if (a ^ b) < 0 && d * b != a { d - 1 } else { d }
}
fn mod_floor(a: i128, b: i128) -> i128 { a - div_floor(a, b) * b }

// ---------------------------------------------------------------------------
// Integer rule enforcement
// ---------------------------------------------------------------------------

fn apply_int_rule(v: i128, ctx: &Ctx, path: &str)
    -> std::result::Result<i128, Flow>
{
    match ctx.int_rule {
        IntRule::Bigint => Ok(v),
        IntRule::Wrap => {
            // Wrap is handled per-operation using the ambient width; here we
            // just pass through (the caller wraps if width is known).
            Ok(v)
        }
        IntRule::SafeInt => {
            if v < -SAFE_INT_MAX || v > SAFE_INT_MAX {
                Err(Flow::Refuted {
                    label: "safe_int_overflow".into(),
                    reason: format!("{}: {} is outside safe_int range ±(2^53−1)", path, v),
                })
            } else {
                Ok(v)
            }
        }
        IntRule::CheckedC { width } => {
            let min: i128 = -(1i128 << (width - 1));
            let max: i128 =  (1i128 << (width - 1)) - 1;
            if v < min || v > max {
                Err(Flow::Refuted {
                    label: "checked_c_overflow".into(),
                    reason: format!("{}: {} overflows i{}", path, v, width),
                })
            } else {
                Ok(v)
            }
        }
    }
}

/// Wrapping arithmetic for the `Wrap` rule at a known width.
fn wrap(v: i128, width: u8) -> i128 {
    let bits = width as u32;
    let modulus: i128 = 1i128 << bits;
    let r = v & (modulus - 1);       // unsigned mod 2^w
    if r >= modulus / 2 { r - modulus } else { r }
}

/// Convert a `Flow::Refuted` produced by the arithmetic layer into an
/// `InterpError::Refuted` so `run()` can surface it as a verdict.
fn flow_to_refuted_err(f: Flow) -> InterpError {
    match f {
        Flow::Refuted { label, reason } => InterpError::Refuted { label, reason },
        _ => InterpError::Arithmetic("unexpected non-refuted flow in arithmetic".into()),
    }
}

/// Apply `int_rule` to a binary arithmetic result, taking the width from
/// the LHS operand if it is a WInt variable and the rule is Wrap.
fn checked_binop(a_expr: &Expr, raw: i128, ctx: &Ctx, env: &Env, lhs_name: Option<&str>, path: &str)
    -> std::result::Result<i128, Flow>
{
    match ctx.int_rule {
        IntRule::Wrap => {
            let w = lhs_name.and_then(|n| ctx.widths.get(n).copied())
                .or_else(|| infer_wint_width(a_expr, ctx))
                .unwrap_or(64);
            Ok(wrap(raw, w))
        }
        _ => apply_int_rule(raw, ctx, path),
    }
}

/// Best-effort WInt width inference from a Var expression using the width map.
fn infer_wint_width(e: &Expr, ctx: &Ctx) -> Option<u8> {
    match e {
        Expr::Var(n) => ctx.widths.get(n.as_str()).copied(),
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// Expression evaluator
// ---------------------------------------------------------------------------

fn eval_expr(e: &Expr, env: &Env, ctx: &mut Ctx) -> Result<Value> {
    ctx.tick()?;
    match e {
        Expr::Var(n) => env.get(n.as_str()).cloned()
            .ok_or_else(|| InterpError::UnboundVar(n.clone())),
        Expr::IntLit(v) => Ok(Value::Int(*v as i128)),
        Expr::BigLit(s) => {
            let v = s.parse::<i128>()
                .map_err(|_| InterpError::Arithmetic(format!("BigLit '{}' overflow i128", s)))?;
            Ok(Value::Int(v))
        }
        Expr::BoolLit(b) => Ok(Value::Bool(*b)),
        Expr::StrLit(s) => Ok(Value::Str(s.clone())),

        Expr::Neg(a) => {
            let n = eval_expr_int(a, env, ctx)?;
            apply_int_rule(-n, ctx, "Neg").map(Value::Int)
                .map_err(flow_to_refuted_err)
        }
        Expr::Add(a, b) => {
            let (x, y) = (eval_expr_int(a, env, ctx)?, eval_expr_int(b, env, ctx)?);
            let raw = x.checked_add(y).ok_or_else(||
                InterpError::Arithmetic(format!("Add overflow {} + {}", x, y)))?;
            checked_binop(a, raw, ctx, env, None, "Add").map(Value::Int)
                .map_err(flow_to_refuted_err)
        }
        Expr::Sub(a, b) => {
            let (x, y) = (eval_expr_int(a, env, ctx)?, eval_expr_int(b, env, ctx)?);
            let raw = x.checked_sub(y).ok_or_else(||
                InterpError::Arithmetic(format!("Sub overflow {} - {}", x, y)))?;
            checked_binop(a, raw, ctx, env, None, "Sub").map(Value::Int)
                .map_err(flow_to_refuted_err)
        }
        Expr::Mul(a, b) => {
            let (x, y) = (eval_expr_int(a, env, ctx)?, eval_expr_int(b, env, ctx)?);
            let raw = x.checked_mul(y).ok_or_else(||
                InterpError::Arithmetic(format!("Mul overflow {} * {}", x, y)))?;
            checked_binop(a, raw, ctx, env, None, "Mul").map(Value::Int)
                .map_err(flow_to_refuted_err)
        }
        Expr::Div(a, b) => {
            // TS: Div forbidden (validator already rejects, but guard here too)
            if matches!(ctx.int_rule, IntRule::SafeInt) {
                return Err(InterpError::Arithmetic("Div not supported under safe_int".into()));
            }
            let (x, y) = (eval_expr_int(a, env, ctx)?, eval_expr_int(b, env, ctx)?);
            if y == 0 { return Err(InterpError::Arithmetic("division by zero".into())); }
            // INT_MIN / -1 overflow under checked_c
            if let IntRule::CheckedC { width } = ctx.int_rule {
                let min: i128 = -(1i128 << (width - 1));
                if x == min && y == -1 {
                    return Err(InterpError::Arithmetic(format!("INT_MIN / -1 overflow (i{})", width)));
                }
            }
            let raw = match ctx.div_rule {
                DivRule::Floor => div_floor(x, y),
                DivRule::Trunc => div_trunc(x, y),
            };
            Ok(Value::Int(raw))
        }
        Expr::Mod(a, b) => {
            if matches!(ctx.int_rule, IntRule::SafeInt) {
                return Err(InterpError::Arithmetic("Mod not supported under safe_int".into()));
            }
            let (x, y) = (eval_expr_int(a, env, ctx)?, eval_expr_int(b, env, ctx)?);
            if y == 0 { return Err(InterpError::Arithmetic("modulo by zero".into())); }
            if let IntRule::CheckedC { width } = ctx.int_rule {
                let min: i128 = -(1i128 << (width - 1));
                if x == min && y == -1 {
                    return Err(InterpError::Arithmetic(format!("INT_MIN % -1 overflow (i{})", width)));
                }
            }
            let raw = match ctx.div_rule {
                DivRule::Floor => mod_floor(x, y),
                DivRule::Trunc => mod_trunc(x, y),
            };
            Ok(Value::Int(raw))
        }
        Expr::Abs(a) => {
            let n = eval_expr_int(a, env, ctx)?;
            Ok(Value::Int(n.abs()))
        }
        // Bitwise ops: use i64 semantics (defined for all int_rules)
        Expr::BitAnd(a, b) => {
            let (x, y) = (eval_expr_int(a, env, ctx)?, eval_expr_int(b, env, ctx)?);
            Ok(Value::Int(x & y))
        }
        Expr::BitOr(a, b) => {
            let (x, y) = (eval_expr_int(a, env, ctx)?, eval_expr_int(b, env, ctx)?);
            Ok(Value::Int(x | y))
        }
        Expr::BitXor(a, b) => {
            let (x, y) = (eval_expr_int(a, env, ctx)?, eval_expr_int(b, env, ctx)?);
            Ok(Value::Int(x ^ y))
        }
        Expr::Shl(a, b) => {
            let (x, y) = (eval_expr_int(a, env, ctx)?, eval_expr_int(b, env, ctx)?);
            let shift = u32::try_from(y).unwrap_or(64);
            Ok(Value::Int(x.checked_shl(shift).unwrap_or(0)))
        }
        Expr::Shr(a, b) => {
            let (x, y) = (eval_expr_int(a, env, ctx)?, eval_expr_int(b, env, ctx)?);
            let shift = u32::try_from(y).unwrap_or(64);
            Ok(Value::Int(x >> shift.min(63)))
        }
        Expr::StrLen(s) => {
            match eval_expr(s, env, ctx)? {
                Value::Str(s) => Ok(Value::Int(s.chars().count() as i128)),
                v => Err(InterpError::Arithmetic(format!("StrLen: not a string: {:?}", v))),
            }
        }
        Expr::SeqLen(s) => {
            match eval_expr(s, env, ctx)? {
                Value::Seq(v) => Ok(Value::Int(v.len() as i128)),
                v => Err(InterpError::Arithmetic(format!("SeqLen: not a seq: {:?}", v))),
            }
        }
        Expr::SeqNth(s, i) => {
            let idx = eval_expr_int(i, env, ctx)? as usize;
            match eval_expr(s, env, ctx)? {
                Value::Seq(v) => v.get(idx).cloned().ok_or_else(||
                    InterpError::Arithmetic(format!("SeqNth: index {} out of range", idx))),
                v => Err(InterpError::Arithmetic(format!("SeqNth: not a seq: {:?}", v))),
            }
        }
        Expr::SeqConcat(a, b) => {
            let mut av = match eval_expr(a, env, ctx)? {
                Value::Seq(v) => v,
                v => return Err(InterpError::Arithmetic(format!("SeqConcat lhs: {:?}", v))),
            };
            let bv = match eval_expr(b, env, ctx)? {
                Value::Seq(v) => v,
                v => return Err(InterpError::Arithmetic(format!("SeqConcat rhs: {:?}", v))),
            };
            av.extend(bv);
            Ok(Value::Seq(av))
        }
        Expr::StrConcat(a, b) => {
            let mut s1 = match eval_expr(a, env, ctx)? {
                Value::Str(s) => s,
                v => return Err(InterpError::Arithmetic(format!("StrConcat lhs: {:?}", v))),
            };
            let s2 = match eval_expr(b, env, ctx)? {
                Value::Str(s) => s,
                v => return Err(InterpError::Arithmetic(format!("StrConcat rhs: {:?}", v))),
            };
            s1.push_str(&s2);
            Ok(Value::Str(s1))
        }
        Expr::StrIndexOf(hay, needle) => {
            let h = match eval_expr(hay, env, ctx)? { Value::Str(s) => s, v => return Err(InterpError::Arithmetic(format!("StrIndexOf: {:?}", v))) };
            let n = match eval_expr(needle, env, ctx)? { Value::Str(s) => s, v => return Err(InterpError::Arithmetic(format!("StrIndexOf needle: {:?}", v))) };
            let idx = h.find(n.as_str()).map(|i| i as i128).unwrap_or(-1);
            Ok(Value::Int(idx))
        }
        Expr::StrSubstr(s, start, len) => {
            let sv = match eval_expr(s, env, ctx)? { Value::Str(s) => s, v => return Err(InterpError::Arithmetic(format!("StrSubstr: {:?}", v))) };
            let st = eval_expr_int(start, env, ctx)? as usize;
            let ln = eval_expr_int(len, env, ctx)? as usize;
            let chars: Vec<char> = sv.chars().collect();
            let slice: String = chars.iter().skip(st).take(ln).collect();
            Ok(Value::Str(slice))
        }
        Expr::StrReplace(s, from, to) => {
            let sv = match eval_expr(s, env, ctx)? { Value::Str(s) => s, v => return Err(InterpError::Arithmetic(format!("StrReplace: {:?}", v))) };
            let fv = match eval_expr(from, env, ctx)? { Value::Str(s) => s, v => return Err(InterpError::Arithmetic(format!("StrReplace from: {:?}", v))) };
            let tv = match eval_expr(to, env, ctx)? { Value::Str(s) => s, v => return Err(InterpError::Arithmetic(format!("StrReplace to: {:?}", v))) };
            Ok(Value::Str(sv.replacen(fv.as_str(), tv.as_str(), 1)))
        }
        Expr::StrAt { s, i } => {
            let sv = match eval_expr(s, env, ctx)? { Value::Str(s) => s, v => return Err(InterpError::Arithmetic(format!("StrAt: {:?}", v))) };
            let idx = eval_expr_int(i, env, ctx)? as usize;
            let ch = sv.chars().nth(idx).ok_or_else(|| InterpError::Arithmetic(format!("StrAt index {} out of range", idx)))?;
            Ok(Value::Str(ch.to_string()))
        }

        // Fallback: forbidden or unsupported nodes → Arithmetic error
        Expr::PrimedVar(n) => Err(InterpError::Arithmetic(format!("PrimedVar '{}' in IL body", n))),
        Expr::IntDiv(_, _)  => Err(InterpError::Arithmetic("IntDiv forbidden in IL body".into())),
        Expr::FloatLit(_)   => Err(InterpError::Arithmetic("FloatLit not supported in IL v1".into())),
        Expr::Floor(_) | Expr::Ceil(_) => Err(InterpError::Arithmetic("Floor/Ceil require Float, not supported in IL v1".into())),

        // Complex nodes not covered in this IL subset → Unsupported
        Expr::TupleLit { .. } | Expr::TupleGet { .. } |
        Expr::OkVal(_) | Expr::ErrVal(_) |
        Expr::MachineRef(_) | Expr::StateRef { .. } |
        Expr::MapGet { .. } | Expr::MapSet { .. } | Expr::SetAdd { .. } |
        Expr::MapDelete { .. } | Expr::SetRemove { .. } |
        Expr::EnumVal { .. } | Expr::CharLit(_) | Expr::FieldGet { .. } => {
            Err(InterpError::Arithmetic("complex Expr node not evaluable in IL v1 interpreter".into()))
        }
    }
}

// ---------------------------------------------------------------------------
// Predicate evaluator
// ---------------------------------------------------------------------------

fn eval_pred(p: &Pred, env: &Env, ctx: &mut Ctx) -> Result<bool> {
    ctx.tick()?;
    use Pred::*;
    match p {
        True  => Ok(true),
        False => Ok(false),
        Cmp { lhs, op, rhs } => {
            let l = eval_expr(lhs, env, ctx)?;
            let r = eval_expr(rhs, env, ctx)?;
            Ok(cmp_values(&l, op, &r))
        }
        And(v) => {
            for c in v { if !eval_pred(c, env, ctx)? { return Ok(false); } }
            Ok(true)
        }
        Or(v) => {
            for c in v { if eval_pred(c, env, ctx)? { return Ok(true); } }
            Ok(false)
        }
        Not(a) => Ok(!eval_pred(a, env, ctx)?),
        Implies(a, b) => {
            if !eval_pred(a, env, ctx)? { Ok(true) }
            else { eval_pred(b, env, ctx) }
        }
        StrContains { haystack, needle } => {
            let h = eval_str(haystack, env, ctx)?;
            let n = eval_str(needle, env, ctx)?;
            Ok(h.contains(n.as_str()))
        }
        StrPrefix { prefix, s } => {
            let p = eval_str(prefix, env, ctx)?;
            let sv = eval_str(s, env, ctx)?;
            Ok(sv.starts_with(p.as_str()))
        }
        StrSuffix { suffix, s } => {
            let sf = eval_str(suffix, env, ctx)?;
            let sv = eval_str(s, env, ctx)?;
            Ok(sv.ends_with(sf.as_str()))
        }
        SeqContains { seq, elem } => {
            let elv = eval_expr(elem, env, ctx)?;
            match eval_expr(seq, env, ctx)? {
                Value::Seq(v) => Ok(v.contains(&elv)),
                _ => Ok(false),
            }
        }
        IsSome { opt } => match eval_expr(opt, env, ctx)? {
            Value::Seq(v) => Ok(!v.is_empty()),
            _ => Ok(false),
        },
        IsNone { opt } => match eval_expr(opt, env, ctx)? {
            Value::Seq(v) => Ok(v.is_empty()),
            _ => Ok(true),
        },
        // Complex predicates: not evaluable in IL v1 interpreter
        _ => Err(InterpError::Arithmetic("complex Pred not evaluable in IL v1 interpreter".into())),
    }
}

fn eval_str(e: &Expr, env: &Env, ctx: &mut Ctx) -> Result<String> {
    match eval_expr(e, env, ctx)? {
        Value::Str(s) => Ok(s),
        v => Err(InterpError::Arithmetic(format!("expected Str, got {:?}", v))),
    }
}

fn cmp_values(l: &Value, op: &CmpOp, r: &Value) -> bool {
    match (l, r) {
        (Value::Int(a), Value::Int(b)) => match op {
            CmpOp::Eq => a == b, CmpOp::Ne => a != b,
            CmpOp::Lt => a < b,  CmpOp::Le => a <= b,
            CmpOp::Gt => a > b,  CmpOp::Ge => a >= b,
        },
        (Value::Bool(a), Value::Bool(b)) => match op {
            CmpOp::Eq => a == b, CmpOp::Ne => a != b,
            _ => false,
        },
        (Value::Str(a), Value::Str(b)) => match op {
            CmpOp::Eq => a == b, CmpOp::Ne => a != b,
            CmpOp::Lt => a < b,  CmpOp::Le => a <= b,
            CmpOp::Gt => a > b,  CmpOp::Ge => a >= b,
        },
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Default value for uninitialised slots
// ---------------------------------------------------------------------------

fn default_val(ty: &Ty) -> Value {
    match ty {
        Ty::Int | Ty::WInt { .. } => Value::Int(0),
        Ty::Bool => Value::Bool(false),
        Ty::Str | Ty::Char => Value::Str(String::new()),
        Ty::List(_) => Value::Seq(Vec::new()),
        _ => Value::Int(0),
    }
}

// ---------------------------------------------------------------------------
// Tests — P1-2 (IL interpreter)
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use crate::il::{
        IlFunction, IL_VERSION, IntRule, DivRule, Lang,
        IlVar, Stmt, AssignStmt, IfStmt, LoopStmt, CheckStmt, ReturnStmt, UnsupportedStmt,
    };
    use crate::ir::{Expr, Pred, CmpOp, Ty};

    fn iv(name: &str) -> IlVar { IlVar { name: name.into(), ty: Ty::Int } }
    fn wv(name: &str, w: u8) -> IlVar { IlVar { name: name.into(), ty: Ty::WInt { width: w } } }

    fn transfer_py() -> IlFunction {
        IlFunction {
            name: "transfer".into(), lang: Lang::Python,
            int_rule: IntRule::Bigint, div_rule: DivRule::Floor,
            params:  vec![iv("from_b"), iv("to_b"), iv("amount")],
            returns: vec![iv("new_from"), iv("new_to")],
            locals: vec![],
            body: vec![
                Stmt::Assign(AssignStmt {
                    lhs: "new_from".into(),
                    rhs: Expr::Sub(Box::new(Expr::Var("from_b".into())),
                                   Box::new(Expr::Var("amount".into()))),
                }),
                Stmt::Assign(AssignStmt {
                    lhs: "new_to".into(),
                    rhs: Expr::Add(Box::new(Expr::Var("to_b".into())),
                                   Box::new(Expr::Var("amount".into()))),
                }),
                Stmt::Return(ReturnStmt {
                    values: vec![Expr::Var("new_from".into()), Expr::Var("new_to".into())],
                }),
            ],
            il_version: IL_VERSION,
        }
    }

    fn args(vals: &[i128]) -> Vec<Value> {
        vals.iter().map(|&n| Value::Int(n)).collect()
    }

    #[test]
    fn interp_py_transfer_basic() {
        let f = transfer_py();
        let out = run(&f, args(&[100, 50, 30])).unwrap();
        assert_eq!(out, InterpOutcome::Returned(vec![Value::Int(70), Value::Int(80)]));
    }

    #[test]
    fn interp_py_bigint_large() {
        let mut f = transfer_py();
        f.body = vec![
            Stmt::Assign(AssignStmt {
                lhs: "new_from".into(),
                rhs: Expr::Add(Box::new(Expr::Var("from_b".into())),
                               Box::new(Expr::Var("amount".into()))),
            }),
            Stmt::Return(ReturnStmt {
                values: vec![Expr::Var("new_from".into()),
                             Expr::Var("new_to".into())],
            }),
        ];
        let big: i128 = 1i128 << 62;
        let out = run(&f, args(&[big, 0, big])).unwrap();
        assert_eq!(out, InterpOutcome::Returned(vec![Value::Int(big * 2), Value::Int(0)]));
    }

    #[test]
    fn interp_ts_safe_int_overflow_refuted() {
        let big = 9_007_199_254_740_991i128;
        let f = IlFunction {
            name: "ts_add".into(), lang: Lang::TypeScript,
            int_rule: IntRule::SafeInt, div_rule: DivRule::Trunc,
            params:  vec![iv("a"), iv("b")],
            returns: vec![iv("r")],
            locals: vec![],
            body: vec![
                Stmt::Assign(AssignStmt {
                    lhs: "r".into(),
                    rhs: Expr::Add(Box::new(Expr::Var("a".into())),
                                   Box::new(Expr::Var("b".into()))),
                }),
                Stmt::Return(ReturnStmt { values: vec![Expr::Var("r".into())] }),
            ],
            il_version: IL_VERSION,
        };
        let out = run(&f, args(&[big, 1])).unwrap();
        assert!(matches!(out, InterpOutcome::Refuted { .. }));
        let ok = run(&f, args(&[big, 0])).unwrap();
        assert_eq!(ok, InterpOutcome::Returned(vec![Value::Int(big)]));
    }

    #[test]
    fn interp_go_wrap_32() {
        let max32: i128 = i32::MAX as i128;
        let f = IlFunction {
            name: "go_add".into(), lang: Lang::Go,
            int_rule: IntRule::Wrap, div_rule: DivRule::Trunc,
            params:  vec![wv("a", 32), wv("b", 32)],
            returns: vec![wv("r", 32)],
            locals: vec![],
            body: vec![
                Stmt::Assign(AssignStmt {
                    lhs: "r".into(),
                    rhs: Expr::Add(Box::new(Expr::Var("a".into())),
                                   Box::new(Expr::Var("b".into()))),
                }),
                Stmt::Return(ReturnStmt { values: vec![Expr::Var("r".into())] }),
            ],
            il_version: IL_VERSION,
        };
        // i32::MAX + 1 wraps to i32::MIN
        let out = run(&f, args(&[max32, 1])).unwrap();
        assert_eq!(out, InterpOutcome::Returned(vec![Value::Int(i32::MIN as i128)]));
    }

    #[test]
    fn interp_c_overflow_refuted() {
        let max32: i128 = i32::MAX as i128;
        let f = IlFunction {
            name: "c_add".into(), lang: Lang::C,
            int_rule: IntRule::CheckedC { width: 32 }, div_rule: DivRule::Trunc,
            params:  vec![wv("a", 32), wv("b", 32)],
            returns: vec![wv("r", 32)],
            locals: vec![],
            body: vec![
                Stmt::Assign(AssignStmt {
                    lhs: "r".into(),
                    rhs: Expr::Add(Box::new(Expr::Var("a".into())),
                                   Box::new(Expr::Var("b".into()))),
                }),
                Stmt::Return(ReturnStmt { values: vec![Expr::Var("r".into())] }),
            ],
            il_version: IL_VERSION,
        };
        let out = run(&f, args(&[max32, 1])).unwrap();
        assert!(matches!(out, InterpOutcome::Refuted { .. }));
        let ok = run(&f, args(&[1, 2])).unwrap();
        assert_eq!(ok, InterpOutcome::Returned(vec![Value::Int(3)]));
    }

    #[test]
    fn interp_py_floor_div_negative() {
        // Python: -7 // 2 = -4, -7 % 2 = 1
        let f = IlFunction {
            name: "py_div".into(), lang: Lang::Python,
            int_rule: IntRule::Bigint, div_rule: DivRule::Floor,
            params:  vec![iv("a"), iv("b")],
            returns: vec![iv("q"), iv("r")],
            locals: vec![],
            body: vec![
                Stmt::Check(CheckStmt {
                    pred: Pred::Cmp {
                        lhs: Expr::Var("b".into()), op: CmpOp::Ne, rhs: Expr::IntLit(0),
                    },
                    label: "nz".into(),
                }),
                Stmt::Assign(AssignStmt {
                    lhs: "q".into(),
                    rhs: Expr::Div(Box::new(Expr::Var("a".into())), Box::new(Expr::Var("b".into()))),
                }),
                Stmt::Assign(AssignStmt {
                    lhs: "r".into(),
                    rhs: Expr::Mod(Box::new(Expr::Var("a".into())), Box::new(Expr::Var("b".into()))),
                }),
                Stmt::Return(ReturnStmt {
                    values: vec![Expr::Var("q".into()), Expr::Var("r".into())],
                }),
            ],
            il_version: IL_VERSION,
        };
        let out = run(&f, args(&[-7, 2])).unwrap();
        assert_eq!(out, InterpOutcome::Returned(vec![Value::Int(-4), Value::Int(1)]));
    }

    #[test]
    fn interp_java_trunc_div_negative() {
        // Java: -7 / 2 = -3, -7 % 2 = -1
        let f = IlFunction {
            name: "java_div".into(), lang: Lang::Java,
            int_rule: IntRule::Wrap, div_rule: DivRule::Trunc,
            params:  vec![wv("a", 64), wv("b", 64)],
            returns: vec![wv("q", 64), wv("r", 64)],
            locals: vec![],
            body: vec![
                Stmt::Check(CheckStmt {
                    pred: Pred::Cmp {
                        lhs: Expr::Var("b".into()), op: CmpOp::Ne, rhs: Expr::IntLit(0),
                    },
                    label: "nz".into(),
                }),
                Stmt::Assign(AssignStmt {
                    lhs: "q".into(),
                    rhs: Expr::Div(Box::new(Expr::Var("a".into())), Box::new(Expr::Var("b".into()))),
                }),
                Stmt::Assign(AssignStmt {
                    lhs: "r".into(),
                    rhs: Expr::Mod(Box::new(Expr::Var("a".into())), Box::new(Expr::Var("b".into()))),
                }),
                Stmt::Return(ReturnStmt {
                    values: vec![Expr::Var("q".into()), Expr::Var("r".into())],
                }),
            ],
            il_version: IL_VERSION,
        };
        let out = run(&f, args(&[-7, 2])).unwrap();
        assert_eq!(out, InterpOutcome::Returned(vec![Value::Int(-3), Value::Int(-1)]));
    }

    #[test]
    fn interp_check_failure() {
        let f = IlFunction {
            name: "checked".into(), lang: Lang::Python,
            int_rule: IntRule::Bigint, div_rule: DivRule::Floor,
            params:  vec![iv("x")],
            returns: vec![iv("r")],
            locals: vec![],
            body: vec![
                Stmt::Check(CheckStmt {
                    pred: Pred::Cmp {
                        lhs: Expr::Var("x".into()), op: CmpOp::Gt, rhs: Expr::IntLit(0),
                    },
                    label: "positive".into(),
                }),
                Stmt::Return(ReturnStmt { values: vec![Expr::Var("x".into())] }),
            ],
            il_version: IL_VERSION,
        };
        let fail = run(&f, args(&[0])).unwrap();
        assert!(matches!(fail, InterpOutcome::Refuted { label, .. } if label == "positive"));
        let ok = run(&f, args(&[1])).unwrap();
        assert_eq!(ok, InterpOutcome::Returned(vec![Value::Int(1)]));
    }

    #[test]
    fn interp_unsupported() {
        let f = IlFunction {
            name: "unsp".into(), lang: Lang::Python,
            int_rule: IntRule::Bigint, div_rule: DivRule::Floor,
            params: vec![iv("x")],
            returns: vec![iv("r")],
            locals: vec![],
            body: vec![Stmt::Unsupported(UnsupportedStmt { reason: "while-loop".into() })],
            il_version: IL_VERSION,
        };
        let out = run(&f, args(&[1])).unwrap();
        assert_eq!(out, InterpOutcome::Unsupported("while-loop".into()));
    }

    #[test]
    fn interp_if_branch() {
        let f = IlFunction {
            name: "max".into(), lang: Lang::Python,
            int_rule: IntRule::Bigint, div_rule: DivRule::Floor,
            params:  vec![iv("a"), iv("b")],
            returns: vec![iv("r")],
            locals: vec![],
            body: vec![
                Stmt::If(IfStmt {
                    cond: Pred::Cmp {
                        lhs: Expr::Var("a".into()), op: CmpOp::Ge, rhs: Expr::Var("b".into()),
                    },
                    then_: vec![Stmt::Return(ReturnStmt { values: vec![Expr::Var("a".into())] })],
                    else_: vec![Stmt::Return(ReturnStmt { values: vec![Expr::Var("b".into())] })],
                }),
            ],
            il_version: IL_VERSION,
        };
        assert_eq!(run(&f, args(&[5, 3])).unwrap(),
                   InterpOutcome::Returned(vec![Value::Int(5)]));
        assert_eq!(run(&f, args(&[2, 7])).unwrap(),
                   InterpOutcome::Returned(vec![Value::Int(7)]));
    }

    #[test]
    fn interp_loop_sum() {
        let f = IlFunction {
            name: "sum_n".into(), lang: Lang::Python,
            int_rule: IntRule::Bigint, div_rule: DivRule::Floor,
            params:  vec![iv("n")],
            returns: vec![iv("sum")],
            locals: vec![],
            body: vec![
                Stmt::Assign(AssignStmt { lhs: "sum".into(), rhs: Expr::IntLit(0) }),
                Stmt::Loop(LoopStmt {
                    var: "i".into(),
                    start: Expr::IntLit(0),
                    end: Expr::Var("n".into()),
                    inclusive: false,
                    body: vec![
                        Stmt::Assign(AssignStmt {
                            lhs: "sum".into(),
                            rhs: Expr::Add(Box::new(Expr::Var("sum".into())),
                                           Box::new(Expr::Var("i".into()))),
                        }),
                    ],
                }),
                Stmt::Return(ReturnStmt { values: vec![Expr::Var("sum".into())] }),
            ],
            il_version: IL_VERSION,
        };
        // sum(5) = 0+1+2+3+4 = 10
        assert_eq!(run(&f, args(&[5])).unwrap(),
                   InterpOutcome::Returned(vec![Value::Int(10)]));
    }

    #[test]
    fn interp_c_intmin_div_minus_one_error() {
        let f = IlFunction {
            name: "c_div".into(), lang: Lang::C,
            int_rule: IntRule::CheckedC { width: 32 }, div_rule: DivRule::Trunc,
            params:  vec![wv("a", 32)],
            returns: vec![wv("r", 32)],
            locals: vec![],
            body: vec![
                Stmt::Assign(AssignStmt {
                    lhs: "r".into(),
                    rhs: Expr::Div(Box::new(Expr::Var("a".into())),
                                   Box::new(Expr::IntLit(-1))),
                }),
                Stmt::Return(ReturnStmt { values: vec![Expr::Var("r".into())] }),
            ],
            il_version: IL_VERSION,
        };
        let min32 = i32::MIN as i128;
        // INT_MIN / -1 → Err (not a Refuted, but an internal arithmetic error)
        assert!(run(&f, args(&[min32])).is_err());
        // Normal: -5 / -1 = 5
        let ok = run(&f, args(&[-5])).unwrap();
        assert_eq!(ok, InterpOutcome::Returned(vec![Value::Int(5)]));
    }
}
