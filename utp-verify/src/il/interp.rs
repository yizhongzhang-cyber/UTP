//! IL interpreter (P1-2) — arbitrary-precision rewrite.
//!
//! Integer values are carried as `num_bigint::BigInt` throughout.
//! No `i128` is used for program values; `i128`/`i64` only appear as
//! intermediate values when computing wrap masks and range limits, which
//! are then converted back to BigInt for comparison.
//!
//! Rules:
//! - bigint (Python): unbounded mathematical integers.
//! - wrap (Go/Java): the wrap width of an arithmetic node is determined by
//!   its OPERANDS, never by an assignment target: the maximum WInt width
//!   among the variables appearing in the node's subtree; if the subtree has
//!   no WInt variable (literal-only arithmetic such as `1+1` or `1<<31`),
//!   the in-scope loop-variable width when executing inside a loop body, else
//!   the function's unique declared WInt width.  EVERY arithmetic node —
//!   Add/Sub/Mul/Neg/Div/Mod/Abs/Shl/Shr/BitAnd/BitOr/BitXor — reduces its
//!   result two's-complement at that width.  If.cond, Check.pred,
//!   Loop.start/end, Assign and Return all go through this one evaluator;
//!   Assign/Return additionally wrap at the target slot's declared width
//!   (idempotent when the widths agree).  Loop variables are registered in
//!   the width table while their loop runs (width inferred from start/end,
//!   else the function's unique WInt width) and removed afterwards.  A width
//!   that cannot be uniquely determined raises WidthUnknown; there is no
//!   default-64 fallback.
//! - safe_int (TypeScript): result outside ±(2^53−1) → Refuted.
//!   Div/Mod → Refuted outright.
//! - checked_c (C): result outside [−2^(w−1), 2^(w−1)−1] → Refuted.
//!   INT_MIN / ±1 and INT_MIN % ±1 (whether the operand is a literal or a
//!   variable that evaluates to −1 or INT_MIN) → Refuted, not InterpError.
//! - Div/Mod: Floor (Python //,%) or Trunc (Java/C/Go/TS /, %).
//!   Division by zero is always InterpError::Arithmetic (the validator
//!   ensures a Check precedes every Div/Mod on a reachable path).

use std::collections::HashMap;
use num_bigint::{BigInt, Sign};
use num_traits::{Zero, One, ToPrimitive};
use super::{IlFunction, IlVar, IntRule, DivRule, Stmt};
use crate::ir::{Expr, Pred, CmpOp, Ty};

// ---------------------------------------------------------------------------
// Arbitrary-precision value
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq)]
pub enum Value {
    Int(BigInt),
    Bool(bool),
    Str(String),
    Seq(Vec<Value>),
}

impl Value {
    pub fn as_bigint(&self) -> Option<&BigInt> {
        if let Value::Int(n) = self { Some(n) } else { None }
    }
    /// Format as a decimal string (for JSON output).
    pub fn to_display(&self) -> String {
        match self {
            Value::Int(n) => n.to_str_radix(10),
            Value::Bool(b) => b.to_string(),
            Value::Str(s) => format!("{:?}", s),
            Value::Seq(v) => format!("[{}]", v.len()),
        }
    }
}

// ---------------------------------------------------------------------------
// Outcome
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq)]
pub enum InterpOutcome {
    Returned(Vec<Value>),
    Unsupported(String),
    Refuted { label: String, reason: String },
}

// ---------------------------------------------------------------------------
// Error
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
pub enum InterpError {
    UnboundVar(String),
    Arithmetic(String),
    /// A refutation propagated from inside an expression (overflow, INT_MIN).
    Refuted { label: String, reason: String },
    BudgetExceeded,
    LoopTooLong,
    /// Width unknown: Wrap rule but no WInt width for a variable/target.
    WidthUnknown(String),
}

impl std::fmt::Display for InterpError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::UnboundVar(v)   => write!(f, "unbound variable '{}'", v),
            Self::Arithmetic(s)   => write!(f, "arithmetic error: {}", s),
            Self::Refuted { label, reason } => write!(f, "refuted [{}]: {}", label, reason),
            Self::BudgetExceeded  => write!(f, "step budget exceeded"),
            Self::LoopTooLong     => write!(f, "loop iteration limit exceeded"),
            Self::WidthUnknown(v) => write!(f, "WInt width unknown for '{}' under wrap rule", v),
        }
    }
}

type Env = HashMap<String, Value>;
type Result<T> = std::result::Result<T, InterpError>;

const STEP_BUDGET: u64 = 5_000_000;
const LOOP_ITER_MAX: i64 = 1_000_000;
const SAFE_INT_MAX_I64: i64 = 9_007_199_254_740_991; // 2^53 − 1

// ---------------------------------------------------------------------------
// Interpreter context
// ---------------------------------------------------------------------------

struct Ctx<'a> {
    int_rule: &'a IntRule,
    div_rule: &'a DivRule,
    /// Declared WInt widths by variable name (loop variables are inserted
    /// while their loop runs and removed afterwards).
    widths:   HashMap<String, u8>,
    /// Return-slot names in declaration order (for Return-expression wrapping).
    ret_names: Vec<String>,
    /// Width of the innermost executing loop variable — Wrap fallback for
    /// literal-only arithmetic evaluated inside a loop body.
    loop_width: Option<u8>,
    /// The function's unique declared WInt width (all WInt variables share
    /// one width) — Wrap fallback for literal-only arithmetic outside loops.
    /// None when the function mixes WInt widths.
    fn_width: Option<u8>,
    budget:   u64,
}

impl<'a> Ctx<'a> {
    fn tick(&mut self) -> Result<()> {
        self.budget = self.budget.checked_sub(1).ok_or(InterpError::BudgetExceeded)?;
        Ok(())
    }

    fn safe_int_max(&self) -> BigInt { BigInt::from(SAFE_INT_MAX_I64) }
    fn safe_int_min(&self) -> BigInt { BigInt::from(-SAFE_INT_MAX_I64) }

    fn checked_c_min(&self, width: u8) -> BigInt {
        -(BigInt::from(1i64) << (width as usize - 1))
    }
    fn checked_c_max(&self, width: u8) -> BigInt {
        (BigInt::from(1i64) << (width as usize - 1)) - 1i64
    }
    fn checked_c_int_min(&self, width: u8) -> BigInt {
        self.checked_c_min(width)
    }

    /// Width for a variable name under the Wrap rule.
    fn width_of(&self, var: &str) -> Option<u8> {
        self.widths.get(var).copied()
    }
}

// ---------------------------------------------------------------------------
// Width helper
// ---------------------------------------------------------------------------

/// Compute the function's unique declared WInt width (None if zero or mixed).
fn fn_unique_width(func: &IlFunction) -> Option<u8> {
    let mut unique: Option<u8> = None;
    for v in func.params.iter().chain(func.returns.iter()).chain(func.locals.iter()) {
        if let Ty::WInt { width } = v.ty {
            match unique {
                None => unique = Some(width),
                Some(w) if w == width => {}
                Some(_) => return None, // mixed widths
            }
        }
    }
    unique
}

fn var_widths(func: &IlFunction) -> HashMap<String, u8> {
    let mut m = HashMap::new();
    for v in func.params.iter().chain(func.returns.iter()).chain(func.locals.iter()) {
        if let Ty::WInt { width } = v.ty { m.insert(v.name.clone(), width); }
    }
    m
}

// ---------------------------------------------------------------------------
// Width inference (Wrap rule)
// ---------------------------------------------------------------------------

/// Merge two optional widths, keeping the maximum.
fn merge_width(a: Option<u8>, b: Option<u8>) -> Option<u8> {
    match (a, b) {
        (Some(x), Some(y)) => Some(x.max(y)),
        (Some(x), None) | (None, Some(x)) => Some(x),
        (None, None) => None,
    }
}

/// Infer the WInt bit-width of an expression under the Wrap rule.
///
/// Recurses over EVERY IL v1 expression node (arithmetic, bitwise, shifts,
/// Abs, string/seq/map containers) and returns the maximum width found among
/// the `Var` nodes in the subtree.  Literals carry no intrinsic width, so a
/// literal-only subtree yields None — callers then fall back to the
/// in-scope loop width or the function's unique WInt width.
fn infer_width_of_expr(e: &Expr, widths: &HashMap<String, u8>) -> Option<u8> {
    use Expr::*;
    match e {
        Var(n)         => widths.get(n.as_str()).copied(),
        PrimedVar(n)   => widths.get(n.as_str()).copied(),
        IntLit(_) | BigLit(_) | BoolLit(_) | StrLit(_) | CharLit(_)
        | MachineRef(_) | EnumVal { .. } | StateRef { .. }
        | FloatLit(_) | IntDiv(_, _) => None,
        Neg(a) | Abs(a) | Floor(a) | Ceil(a) | StrLen(a) | SeqLen(a)
        | OkVal(a) | ErrVal(a) => infer_width_of_expr(a, widths),
        Add(a, b) | Sub(a, b) | Mul(a, b) | Div(a, b) | Mod(a, b)
        | StrIndexOf(a, b) | SeqConcat(a, b) | StrConcat(a, b)
        | BitAnd(a, b) | BitOr(a, b) | BitXor(a, b) | Shl(a, b) | Shr(a, b)
        | SeqNth(a, b) => merge_width(
            infer_width_of_expr(a, widths),
            infer_width_of_expr(b, widths),
        ),
        TupleLit { elems } => elems.iter().fold(None, |acc, c|
            merge_width(acc, infer_width_of_expr(c, widths))),
        TupleGet { tup, .. } => infer_width_of_expr(tup, widths),
        FieldGet { rec, .. } => infer_width_of_expr(rec, widths),
        MapGet { map, key, .. } => merge_width(
            infer_width_of_expr(map, widths),
            infer_width_of_expr(key, widths),
        ),
        MapSet { map, key, val } => merge_width(merge_width(
            infer_width_of_expr(map, widths),
            infer_width_of_expr(key, widths)),
            infer_width_of_expr(val, widths)),
        SetAdd { set, elem } => merge_width(
            infer_width_of_expr(set, widths),
            infer_width_of_expr(elem, widths)),
        MapDelete { map, key, sentinel } => merge_width(merge_width(
            infer_width_of_expr(map, widths),
            infer_width_of_expr(key, widths)),
            infer_width_of_expr(sentinel, widths)),
        SetRemove { set, elem } => merge_width(
            infer_width_of_expr(set, widths),
            infer_width_of_expr(elem, widths)),
        StrSubstr(s, start, len) => merge_width(merge_width(
            infer_width_of_expr(s, widths),
            infer_width_of_expr(start, widths)),
            infer_width_of_expr(len, widths)),
        StrReplace(s, from, to) => merge_width(merge_width(
            infer_width_of_expr(s, widths),
            infer_width_of_expr(from, widths)),
            infer_width_of_expr(to, widths)),
        StrAt { s, i } => merge_width(
            infer_width_of_expr(s, widths),
            infer_width_of_expr(i, widths)),
    }
}

/// Resolve the wrap width for the arithmetic node `e`:
/// operand-inferred width, then the in-scope loop-variable width, then the
/// function's unique declared WInt width.  No default-64 fallback — an
/// unresolvable width is an error.
fn wrap_width_for(e: &Expr, ctx: &Ctx) -> Result<u8> {
    if let Some(w) = infer_width_of_expr(e, &ctx.widths) { return Ok(w); }
    if let Some(w) = ctx.loop_width { return Ok(w); }
    if let Some(w) = ctx.fn_width  { return Ok(w); }
    Err(InterpError::WidthUnknown(format!("expression {:?}", e)))
}

/// Two's-complement wrap of `v` to signed `width`-bit value.
fn twos_wrap(v: BigInt, width: u8) -> BigInt {
    let w = width as usize;
    let modulus = BigInt::from(1u8) << w;         // 2^w
    let half    = &modulus >> 1usize;               // 2^(w-1)
    // unsigned = v mod 2^w  (always in [0, 2^w))
    let unsigned = ((v % &modulus) + &modulus) % &modulus;
    if unsigned >= half { unsigned - &modulus } else { unsigned }
}

// ---------------------------------------------------------------------------
// Floor/trunc div+mod
// ---------------------------------------------------------------------------

fn div_floor(a: &BigInt, b: &BigInt) -> BigInt {
    // Python semantics: floor toward −∞
    use num_traits::Signed;
    let d = a / b;
    // If signs differ and there is a remainder, floor is d−1
    if (a.sign() != b.sign()) && (&d * b != *a) { d - 1i64 } else { d }
}

fn mod_floor(a: &BigInt, b: &BigInt) -> BigInt {
    a - div_floor(a, b) * b
}

fn div_trunc(a: &BigInt, b: &BigInt) -> BigInt { a / b }
fn mod_trunc(a: &BigInt, b: &BigInt) -> BigInt { a % b }

// ---------------------------------------------------------------------------
// Apply int_rule to a computed value, with the assignment-target width hint.
// ---------------------------------------------------------------------------

/// Apply `int_rule` to `raw` and return the final value or a Refuted error.
/// `target_width` is the declared WInt width of the Assign LHS (for Wrap);
/// `expr_lhs` is the leftmost expression under the operator (also checked
/// for width, as a fallback).
fn apply_rule(
    raw: BigInt,
    ctx: &Ctx,
    target_width: Option<u8>,
    path: &str,
) -> std::result::Result<BigInt, InterpError> {
    match ctx.int_rule {
        IntRule::Bigint => Ok(raw),
        IntRule::SafeInt => {
            if raw < ctx.safe_int_min() || raw > ctx.safe_int_max() {
                Err(InterpError::Refuted {
                    label: "safe_int_overflow".into(),
                    reason: format!("{}: result {} outside ±(2^53−1)", path, raw),
                })
            } else {
                Ok(raw)
            }
        }
        IntRule::CheckedC { width } => {
            let mn = ctx.checked_c_min(*width);
            let mx = ctx.checked_c_max(*width);
            if raw < mn || raw > mx {
                Err(InterpError::Refuted {
                    label: "checked_c_overflow".into(),
                    reason: format!("{}: result {} overflows i{}", path, raw, width),
                })
            } else {
                Ok(raw)
            }
        }
        IntRule::Wrap => {
            let w = target_width.ok_or_else(|| InterpError::WidthUnknown(path.to_string()))?;
            Ok(twos_wrap(raw, w))
        }
    }
}

// ---------------------------------------------------------------------------
// Public API
// ---------------------------------------------------------------------------

pub fn run(func: &IlFunction, args: Vec<Value>) -> std::result::Result<InterpOutcome, InterpError> {
    let mut env: Env = HashMap::new();
    for (param, val) in func.params.iter().zip(args.into_iter()) {
        env.insert(param.name.clone(), val);
    }
    for v in func.locals.iter().chain(func.returns.iter()) {
        env.insert(v.name.clone(), default_val(&v.ty));
    }
    let mut ctx = Ctx {
        int_rule:   &func.int_rule,
        div_rule:   &func.div_rule,
        widths:     var_widths(func),
        ret_names:  func.returns.iter().map(|v| v.name.clone()).collect(),
        loop_width: None,
        fn_width:   fn_unique_width(func),
        budget:     STEP_BUDGET,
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
        Err(InterpError::Refuted { label, reason }) => Ok(InterpOutcome::Refuted { label, reason }),
        Err(other) => Err(other),
    }
}

// ---------------------------------------------------------------------------
// Control flow
// ---------------------------------------------------------------------------

enum Flow {
    Continue,
    Return(Vec<Value>),
    Unsupported(String),
    Refuted { label: String, reason: String },
}

impl Flow {
    fn is_terminal(&self) -> bool { !matches!(self, Flow::Continue) }
}

fn flow_err(e: InterpError) -> InterpError {
    // pass through; callers use '?' directly
    e
}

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
            // Resolve the target width for the Wrap rule.
            let tw = ctx.width_of(&a.lhs);
            let v = eval_expr_with_target(&a.rhs, env, ctx, tw)?;
            env.insert(a.lhs.clone(), v);
            Ok(Flow::Continue)
        }
        Stmt::If(s) => {
            let cond = eval_pred(&s.cond, env, ctx)?;
            if cond { exec_seq(&s.then_, env, ctx) }
            else    { exec_seq(&s.else_, env, ctx) }
        }
        Stmt::Loop(s) => {
            // Evaluate start/end before inserting the loop variable (which
            // doesn't exist yet).  Under Wrap we also need their widths to
            // determine the loop-variable width.
            let start_v = eval_expr_int(&s.start, env, ctx)?;
            let end_v   = eval_expr_int(&s.end, env, ctx)?;
            let top = if s.inclusive { end_v.clone() } else { &end_v - 1i64 };
            if &top - &start_v + 1i64 > BigInt::from(LOOP_ITER_MAX) {
                return Err(InterpError::LoopTooLong);
            }

            // Register the loop variable in the width table (Wrap rule).
            // Priority: infer from start/end expressions; else fn_width.
            if matches!(ctx.int_rule, IntRule::Wrap) {
                let w = infer_width_of_expr(&s.start, &ctx.widths)
                    .or_else(|| infer_width_of_expr(&s.end, &ctx.widths))
                    .or(ctx.fn_width)
                    .ok_or_else(|| InterpError::WidthUnknown(
                        format!("loop variable '{}': cannot determine WInt width", s.var)))?;
                ctx.widths.insert(s.var.clone(), w);
                ctx.loop_width = Some(w);
            }

            let mut i = start_v;
            while i <= top {
                ctx.tick()?;
                env.insert(s.var.clone(), Value::Int(i.clone()));
                let flow = exec_seq(&s.body, env, ctx)?;
                if flow.is_terminal() {
                    // Clean up before propagating terminal flow.
                    if matches!(ctx.int_rule, IntRule::Wrap) {
                        ctx.widths.remove(&s.var);
                        ctx.loop_width = None;
                    }
                    env.remove(&s.var);
                    return Ok(flow);
                }
                i += 1i64;
            }
            if matches!(ctx.int_rule, IntRule::Wrap) {
                ctx.widths.remove(&s.var);
                ctx.loop_width = None;
            }
            env.remove(&s.var);
            Ok(Flow::Continue)
        }
        Stmt::Check(c) => {
            let ok = eval_pred(&c.pred, env, ctx)?;
            if ok { Ok(Flow::Continue) }
            else { Ok(Flow::Refuted { label: c.label.clone(), reason: format!("Check '{}' failed", c.label) }) }
        }
        Stmt::Return(r) => {
            let mut vals = Vec::with_capacity(r.values.len());
            for (i, e) in r.values.iter().enumerate() {
                let tw = ctx.ret_names.get(i).and_then(|n| ctx.width_of(n));
                let v = eval_expr_with_target(e, env, ctx, tw)?;
                vals.push(v);
            }
            Ok(Flow::Return(vals))
        }
        Stmt::Unsupported(u) => Ok(Flow::Unsupported(u.reason.clone())),
    }
}

// ---------------------------------------------------------------------------
// Expression evaluator
// ---------------------------------------------------------------------------

fn get_bigint(env: &Env, name: &str) -> Result<BigInt> {
    match env.get(name) {
        Some(Value::Int(n)) => Ok(n.clone()),
        Some(v) => Err(InterpError::Arithmetic(format!("'{}' is {:?}, not Int", name, v))),
        None => Err(InterpError::UnboundVar(name.to_string())),
    }
}

fn eval_expr_int(e: &Expr, env: &Env, ctx: &mut Ctx) -> Result<BigInt> {
    match eval_expr(e, env, ctx)? {
        Value::Int(n) => Ok(n),
        v => Err(InterpError::Arithmetic(format!("expected Int, got {:?}", v))),
    }
}

/// Evaluate `e` applying `int_rule` with `target_width` for the Wrap rule.
/// For Wrap, eval_expr already wraps every arithmetic node at operand width;
/// this additionally wraps the final result at the target slot width
/// (idempotent when widths match, handles literal-only RHS without variables).
fn eval_expr_with_target(e: &Expr, env: &Env, ctx: &mut Ctx, target_width: Option<u8>) -> Result<Value> {
    let v = eval_expr(e, env, ctx)?;
    if matches!(ctx.int_rule, IntRule::Wrap) {
        if let (Value::Int(raw), Some(w)) = (v.clone(), target_width) {
            return Ok(Value::Int(twos_wrap(raw, w)));
        }
    }
    Ok(v)
}

// ---------------------------------------------------------------------------
// Rule-applying expression evaluator
// ---------------------------------------------------------------------------

pub fn eval_expr(e: &Expr, env: &Env, ctx: &mut Ctx) -> Result<Value> {
    ctx.tick()?;
    use Expr::*;
    match e {
        Var(n)     => env.get(n.as_str()).cloned().ok_or_else(|| InterpError::UnboundVar(n.clone())),
        IntLit(v)  => Ok(Value::Int(BigInt::from(*v))),
        BigLit(s)  => {
            let n = s.parse::<BigInt>().map_err(|_| {
                InterpError::Arithmetic(format!("BigLit '{}' is not a valid integer", s))
            })?;
            Ok(Value::Int(n))
        }
        BoolLit(b) => Ok(Value::Bool(*b)),
        StrLit(s)  => Ok(Value::Str(s.clone())),

        Neg(a) => {
            let n = eval_expr_int(a, env, ctx)?;
            let raw = -n;
            match ctx.int_rule {
                IntRule::Wrap => Ok(Value::Int(twos_wrap(raw, wrap_width_for(e, ctx)?))),
                _ => apply_rule(raw, ctx, None, "Neg").map(Value::Int),
            }
        }
        Add(a, b) => {
            let (x, y) = (eval_expr_int(a, env, ctx)?, eval_expr_int(b, env, ctx)?);
            match ctx.int_rule {
                IntRule::Wrap => Ok(Value::Int(twos_wrap(x + y, wrap_width_for(e, ctx)?))),
                _ => apply_rule(x + y, ctx, None, "Add").map(Value::Int),
            }
        }
        Sub(a, b) => {
            let (x, y) = (eval_expr_int(a, env, ctx)?, eval_expr_int(b, env, ctx)?);
            match ctx.int_rule {
                IntRule::Wrap => Ok(Value::Int(twos_wrap(x - y, wrap_width_for(e, ctx)?))),
                _ => apply_rule(x - y, ctx, None, "Sub").map(Value::Int),
            }
        }
        Mul(a, b) => {
            let (x, y) = (eval_expr_int(a, env, ctx)?, eval_expr_int(b, env, ctx)?);
            match ctx.int_rule {
                IntRule::Wrap => Ok(Value::Int(twos_wrap(x * y, wrap_width_for(e, ctx)?))),
                _ => apply_rule(x * y, ctx, None, "Mul").map(Value::Int),
            }
        }
        Div(a, b) => {
            if matches!(ctx.int_rule, IntRule::SafeInt) {
                return Err(InterpError::Refuted {
                    label: "ts_div".into(),
                    reason: "Div not supported under safe_int (TypeScript)".into(),
                });
            }
            let (x, y) = (eval_expr_int(a, env, ctx)?, eval_expr_int(b, env, ctx)?);
            if y.is_zero() { return Err(InterpError::Arithmetic("division by zero".into())); }
            if let IntRule::CheckedC { width } = ctx.int_rule {
                let int_min = ctx.checked_c_int_min(*width);
                let one = BigInt::one(); let minus_one = -BigInt::one();
                if x == int_min && (y == one || y == minus_one) {
                    return Err(InterpError::Refuted {
                        label: "checked_c_intmin_div".into(),
                        reason: format!("INT_MIN / {} overflows i{}", y, width),
                    });
                }
            }
            let raw = match ctx.div_rule {
                DivRule::Floor => div_floor(&x, &y), DivRule::Trunc => div_trunc(&x, &y)
            };
            match ctx.int_rule {
                IntRule::Wrap => Ok(Value::Int(twos_wrap(raw, wrap_width_for(e, ctx)?))),
                _ => Ok(Value::Int(raw)),
            }
        }
        Mod(a, b) => {
            if matches!(ctx.int_rule, IntRule::SafeInt) {
                return Err(InterpError::Refuted {
                    label: "ts_mod".into(),
                    reason: "Mod not supported under safe_int (TypeScript)".into(),
                });
            }
            let (x, y) = (eval_expr_int(a, env, ctx)?, eval_expr_int(b, env, ctx)?);
            if y.is_zero() { return Err(InterpError::Arithmetic("modulo by zero".into())); }
            if let IntRule::CheckedC { width } = ctx.int_rule {
                let int_min = ctx.checked_c_int_min(*width);
                let one = BigInt::one(); let minus_one = -BigInt::one();
                if x == int_min && (y == one || y == minus_one) {
                    return Err(InterpError::Refuted {
                        label: "checked_c_intmin_mod".into(),
                        reason: format!("INT_MIN % {} overflows i{}", y, width),
                    });
                }
            }
            let raw = match ctx.div_rule {
                DivRule::Floor => mod_floor(&x, &y), DivRule::Trunc => mod_trunc(&x, &y)
            };
            match ctx.int_rule {
                IntRule::Wrap => Ok(Value::Int(twos_wrap(raw, wrap_width_for(e, ctx)?))),
                _ => Ok(Value::Int(raw)),
            }
        }
        Abs(a) => {
            use num_traits::Signed;
            let n = eval_expr_int(a, env, ctx)?;
            let raw = n.abs();
            match ctx.int_rule {
                IntRule::Wrap => Ok(Value::Int(twos_wrap(raw, wrap_width_for(e, ctx)?))),
                _ => Ok(Value::Int(raw)),
            }
        }
        BitAnd(a, b) => {
            let (x, y) = (eval_expr_int(a, env, ctx)?, eval_expr_int(b, env, ctx)?);
            let raw = x & y;
            match ctx.int_rule {
                IntRule::Wrap => Ok(Value::Int(twos_wrap(raw, wrap_width_for(e, ctx)?))),
                _ => Ok(Value::Int(raw)),
            }
        }
        BitOr(a, b) => {
            let (x, y) = (eval_expr_int(a, env, ctx)?, eval_expr_int(b, env, ctx)?);
            let raw = x | y;
            match ctx.int_rule {
                IntRule::Wrap => Ok(Value::Int(twos_wrap(raw, wrap_width_for(e, ctx)?))),
                _ => Ok(Value::Int(raw)),
            }
        }
        BitXor(a, b) => {
            let (x, y) = (eval_expr_int(a, env, ctx)?, eval_expr_int(b, env, ctx)?);
            let raw = x ^ y;
            match ctx.int_rule {
                IntRule::Wrap => Ok(Value::Int(twos_wrap(raw, wrap_width_for(e, ctx)?))),
                _ => Ok(Value::Int(raw)),
            }
        }
        Shl(a, b) => {
            let (x, y) = (eval_expr_int(a, env, ctx)?, eval_expr_int(b, env, ctx)?);
            let sh = y.to_u64().unwrap_or(0) as usize;
            let raw = x << sh;
            match ctx.int_rule {
                IntRule::Wrap => Ok(Value::Int(twos_wrap(raw, wrap_width_for(e, ctx)?))),
                _ => Ok(Value::Int(raw)),
            }
        }
        Shr(a, b) => {
            let (x, y) = (eval_expr_int(a, env, ctx)?, eval_expr_int(b, env, ctx)?);
            let sh = y.to_u64().unwrap_or(63).min(63) as usize;
            let raw = x >> sh;
            match ctx.int_rule {
                IntRule::Wrap => Ok(Value::Int(twos_wrap(raw, wrap_width_for(e, ctx)?))),
                _ => Ok(Value::Int(raw)),
            }
        }

        // forward remaining nodes
        _ => eval_expr_common(e, env, ctx),
    }
}

/// String / seq / complex nodes shared between both evaluators.
fn eval_expr_common(e: &Expr, env: &Env, ctx: &mut Ctx) -> Result<Value> {
    use Expr::*;
    match e {
        StrLen(s) => {
            match eval_expr(s, env, ctx)? {
                Value::Str(s) => Ok(Value::Int(BigInt::from(s.chars().count()))),
                v => Err(InterpError::Arithmetic(format!("StrLen: not a string: {:?}", v))),
            }
        }
        SeqLen(s) => {
            match eval_expr(s, env, ctx)? {
                Value::Seq(v) => Ok(Value::Int(BigInt::from(v.len()))),
                v => Err(InterpError::Arithmetic(format!("SeqLen: not a seq: {:?}", v))),
            }
        }
        SeqNth(s, i) => {
            let idx = eval_expr_int(i, env, ctx)?.to_usize().unwrap_or(usize::MAX);
            match eval_expr(s, env, ctx)? {
                Value::Seq(v) => v.get(idx).cloned().ok_or_else(||
                    InterpError::Arithmetic(format!("SeqNth: index {} out of range", idx))),
                v => Err(InterpError::Arithmetic(format!("SeqNth: not a seq: {:?}", v))),
            }
        }
        SeqConcat(a, b) => {
            let mut av = match eval_expr(a, env, ctx)? { Value::Seq(v) => v, v => return Err(InterpError::Arithmetic(format!("SeqConcat lhs: {:?}", v))) };
            let bv     = match eval_expr(b, env, ctx)? { Value::Seq(v) => v, v => return Err(InterpError::Arithmetic(format!("SeqConcat rhs: {:?}", v))) };
            av.extend(bv); Ok(Value::Seq(av))
        }
        StrConcat(a, b) => {
            let mut s1 = match eval_expr(a, env, ctx)? { Value::Str(s) => s, v => return Err(InterpError::Arithmetic(format!("StrConcat lhs: {:?}", v))) };
            let s2     = match eval_expr(b, env, ctx)? { Value::Str(s) => s, v => return Err(InterpError::Arithmetic(format!("StrConcat rhs: {:?}", v))) };
            s1.push_str(&s2); Ok(Value::Str(s1))
        }
        StrIndexOf(hay, needle) => {
            let h = eval_str(hay, env, ctx)?; let n = eval_str(needle, env, ctx)?;
            Ok(Value::Int(BigInt::from(h.find(n.as_str()).map(|i| i as i64).unwrap_or(-1))))
        }
        StrSubstr(s, start, len) => {
            let sv = eval_str(s, env, ctx)?;
            let st = eval_expr_int(start, env, ctx)?.to_usize().unwrap_or(0);
            let ln = eval_expr_int(len, env, ctx)?.to_usize().unwrap_or(0);
            let chars: Vec<char> = sv.chars().collect();
            Ok(Value::Str(chars.iter().skip(st).take(ln).collect()))
        }
        StrReplace(s, from, to) => {
            let sv = eval_str(s, env, ctx)?; let fv = eval_str(from, env, ctx)?; let tv = eval_str(to, env, ctx)?;
            Ok(Value::Str(sv.replacen(fv.as_str(), tv.as_str(), 1)))
        }
        StrAt { s, i } => {
            let sv = eval_str(s, env, ctx)?;
            let idx = eval_expr_int(i, env, ctx)?.to_usize().unwrap_or(usize::MAX);
            let ch = sv.chars().nth(idx).ok_or_else(|| InterpError::Arithmetic(format!("StrAt index {} OOB", idx)))?;
            Ok(Value::Str(ch.to_string()))
        }
        // forbidden / unsupported
        Expr::PrimedVar(n) => Err(InterpError::Arithmetic(format!("PrimedVar '{}' in IL body", n))),
        Expr::IntDiv(_, _) => Err(InterpError::Arithmetic("IntDiv forbidden in IL body".into())),
        Expr::FloatLit(_)  => Err(InterpError::Arithmetic("FloatLit not supported in IL v1".into())),
        Expr::Floor(_) | Expr::Ceil(_) => Err(InterpError::Arithmetic("Floor/Ceil not supported in IL v1".into())),
        // Wrap/Neg already covered above; these complex nodes unsupported
        _ => Err(InterpError::Arithmetic("complex Expr node not evaluable in IL v1 interpreter".into())),
    }
}

fn eval_str(e: &Expr, env: &Env, ctx: &mut Ctx) -> Result<String> {
    match eval_expr(e, env, ctx)? {
        Value::Str(s) => Ok(s),
        v => Err(InterpError::Arithmetic(format!("expected Str, got {:?}", v))),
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
        And(v) => { for c in v { if !eval_pred(c, env, ctx)? { return Ok(false); } } Ok(true) }
        Or(v)  => { for c in v { if  eval_pred(c, env, ctx)? { return Ok(true); } } Ok(false) }
        Not(a) => Ok(!eval_pred(a, env, ctx)?),
        Implies(a, b) => { if !eval_pred(a, env, ctx)? { Ok(true) } else { eval_pred(b, env, ctx) } }
        StrContains { haystack, needle } => {
            let h = eval_str(haystack, env, ctx)?; let n = eval_str(needle, env, ctx)?;
            Ok(h.contains(n.as_str()))
        }
        StrPrefix { prefix, s } => {
            let p = eval_str(prefix, env, ctx)?; let sv = eval_str(s, env, ctx)?;
            Ok(sv.starts_with(p.as_str()))
        }
        StrSuffix { suffix, s } => {
            let sf = eval_str(suffix, env, ctx)?; let sv = eval_str(s, env, ctx)?;
            Ok(sv.ends_with(sf.as_str()))
        }
        SeqContains { seq, elem } => {
            let elv = eval_expr(elem, env, ctx)?;
            match eval_expr(seq, env, ctx)? { Value::Seq(v) => Ok(v.contains(&elv)), _ => Ok(false) }
        }
        IsSome { opt } => match eval_expr(opt, env, ctx)? { Value::Seq(v) => Ok(!v.is_empty()), _ => Ok(false) },
        IsNone { opt } => match eval_expr(opt, env, ctx)? { Value::Seq(v) => Ok( v.is_empty()), _ => Ok(true)  },
        _ => Err(InterpError::Arithmetic("complex Pred not evaluable in IL v1 interpreter".into())),
    }
}

fn cmp_values(l: &Value, op: &CmpOp, r: &Value) -> bool {
    match (l, r) {
        (Value::Int(a), Value::Int(b)) => match op {
            CmpOp::Eq => a == b, CmpOp::Ne => a != b,
            CmpOp::Lt => a < b,  CmpOp::Le => a <= b,
            CmpOp::Gt => a > b,  CmpOp::Ge => a >= b,
        },
        (Value::Bool(a), Value::Bool(b)) => match op { CmpOp::Eq => a == b, CmpOp::Ne => a != b, _ => false },
        (Value::Str(a),  Value::Str(b))  => match op {
            CmpOp::Eq => a == b, CmpOp::Ne => a != b,
            CmpOp::Lt => a < b,  CmpOp::Le => a <= b,
            CmpOp::Gt => a > b,  CmpOp::Ge => a >= b,
        },
        _ => false,
    }
}

fn default_val(ty: &Ty) -> Value {
    match ty {
        Ty::Int | Ty::WInt { .. } => Value::Int(BigInt::zero()),
        Ty::Bool => Value::Bool(false),
        Ty::Str | Ty::Char => Value::Str(String::new()),
        Ty::List(_) => Value::Seq(Vec::new()),
        _ => Value::Int(BigInt::zero()),
    }
}

// ---------------------------------------------------------------------------
// Tests — P1-2
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use crate::il::{
        IlFunction, IL_VERSION, IntRule, DivRule, Lang,
        IlVar, Stmt, AssignStmt, IfStmt, LoopStmt, CheckStmt, ReturnStmt, UnsupportedStmt,
    };
    use crate::ir::{Expr, Pred, CmpOp, Ty};

    fn iv(name: &str)       -> IlVar { IlVar { name: name.into(), ty: Ty::Int } }
    fn wv(name: &str, w: u8) -> IlVar { IlVar { name: name.into(), ty: Ty::WInt { width: w } } }
    fn n(v: i64) -> Value { Value::Int(BigInt::from(v)) }
    fn args(vals: &[i64]) -> Vec<Value> { vals.iter().map(|&v| n(v)).collect() }

    fn transfer_py() -> IlFunction {
        IlFunction {
            name: "transfer".into(), lang: Lang::Python,
            int_rule: IntRule::Bigint, div_rule: DivRule::Floor,
            params:  vec![iv("from_b"), iv("to_b"), iv("amount")],
            returns: vec![iv("new_from"), iv("new_to")],
            locals: vec![],
            body: vec![
                Stmt::Assign(AssignStmt { lhs: "new_from".into(),
                    rhs: Expr::Sub(Box::new(Expr::Var("from_b".into())), Box::new(Expr::Var("amount".into()))) }),
                Stmt::Assign(AssignStmt { lhs: "new_to".into(),
                    rhs: Expr::Add(Box::new(Expr::Var("to_b".into())), Box::new(Expr::Var("amount".into()))) }),
                Stmt::Return(ReturnStmt { values: vec![Expr::Var("new_from".into()), Expr::Var("new_to".into())] }),
            ],
            il_version: IL_VERSION,
        }
    }

    // ── basic return ──────────────────────────────────────────────────────

    #[test]
    fn interp_py_transfer_basic() {
        let f = transfer_py();
        let out = run(&f, args(&[100, 50, 30])).unwrap();
        assert_eq!(out, InterpOutcome::Returned(vec![n(70), n(80)]));
    }

    // ── bigint: 40-digit BigLit accepted ─────────────────────────────────

    #[test]
    fn interp_py_biglit_40digit_accepted() {
        const BIG40: &str = "12345678901234567890123456789012345678901";
        let mut f = transfer_py();
        f.body = vec![
            Stmt::Assign(AssignStmt {
                lhs: "new_from".into(),
                rhs: Expr::BigLit(BIG40.into()),
            }),
            Stmt::Return(ReturnStmt { values: vec![
                Expr::Var("new_from".into()),
                Expr::Var("new_to".into()),
            ]}),
        ];
        let out = run(&f, args(&[0, 0, 0])).unwrap();
        let expected: BigInt = BIG40.parse().unwrap();
        assert_eq!(out, InterpOutcome::Returned(vec![Value::Int(expected), n(0)]));
    }

    // ── bigint: 2^70 multiplication ───────────────────────────────────────

    #[test]
    fn interp_py_2pow70_mul() {
        // 2^35 * 2^35 = 2^70, well above i128 max (2^127)
        let pow35 = BigInt::from(1i64) << 35usize;
        let f = IlFunction {
            name: "mul".into(), lang: Lang::Python,
            int_rule: IntRule::Bigint, div_rule: DivRule::Floor,
            params: vec![iv("a"), iv("b")],
            returns: vec![iv("r")],
            locals: vec![],
            body: vec![
                Stmt::Assign(AssignStmt { lhs: "r".into(),
                    rhs: Expr::Mul(Box::new(Expr::Var("a".into())), Box::new(Expr::Var("b".into()))) }),
                Stmt::Return(ReturnStmt { values: vec![Expr::Var("r".into())] }),
            ],
            il_version: IL_VERSION,
        };
        let out = run(&f, vec![Value::Int(pow35.clone()), Value::Int(pow35)]).unwrap();
        let expected = BigInt::from(1i64) << 70usize;
        assert_eq!(out, InterpOutcome::Returned(vec![Value::Int(expected)]));
    }

    // ── safe_int overflow → Refuted ───────────────────────────────────────

    #[test]
    fn interp_ts_safe_int_overflow_refuted() {
        let big = BigInt::from(9_007_199_254_740_991i64);
        let f = IlFunction {
            name: "ts_add".into(), lang: Lang::TypeScript,
            int_rule: IntRule::SafeInt, div_rule: DivRule::Trunc,
            params: vec![iv("a"), iv("b")],
            returns: vec![iv("r")],
            locals: vec![],
            body: vec![
                Stmt::Assign(AssignStmt { lhs: "r".into(),
                    rhs: Expr::Add(Box::new(Expr::Var("a".into())), Box::new(Expr::Var("b".into()))) }),
                Stmt::Return(ReturnStmt { values: vec![Expr::Var("r".into())] }),
            ],
            il_version: IL_VERSION,
        };
        // big + 1 overflows safe_int
        let out = run(&f, vec![Value::Int(big.clone()), Value::Int(BigInt::one())]).unwrap();
        assert!(matches!(out, InterpOutcome::Refuted { .. }), "expected Refuted, got {:?}", out);
        // big + 0 stays within range
        let ok = run(&f, vec![Value::Int(big), Value::Int(BigInt::zero())]).unwrap();
        assert!(matches!(ok, InterpOutcome::Returned(_)));
    }

    // ── Go wrap: 32-bit overflow wraps correctly ──────────────────────────

    #[test]
    fn interp_go_wrap_32_overflow() {
        let f = IlFunction {
            name: "go_add".into(), lang: Lang::Go,
            int_rule: IntRule::Wrap, div_rule: DivRule::Trunc,
            params:  vec![wv("a", 32), wv("b", 32)],
            returns: vec![wv("r", 32)],
            locals: vec![],
            body: vec![
                Stmt::Assign(AssignStmt { lhs: "r".into(),
                    rhs: Expr::Add(Box::new(Expr::Var("a".into())), Box::new(Expr::Var("b".into()))) }),
                Stmt::Return(ReturnStmt { values: vec![Expr::Var("r".into())] }),
            ],
            il_version: IL_VERSION,
        };
        // i32::MAX + 1 → i32::MIN
        let max32 = BigInt::from(i32::MAX);
        let out = run(&f, vec![Value::Int(max32), Value::Int(BigInt::one())]).unwrap();
        assert_eq!(out, InterpOutcome::Returned(vec![Value::Int(BigInt::from(i32::MIN))]));
    }

    // ── Go: nested (a+b)+(c+d) with 2^30 each ────────────────────────────

    #[test]
    fn interp_go_nested_add_2pow30() {
        // (2^30 + 2^30) + (2^30 + 2^30) = 2^32 → wraps to 0 at i32
        let p30 = BigInt::from(1i64 << 30);
        let f = IlFunction {
            name: "nadd".into(), lang: Lang::Go,
            int_rule: IntRule::Wrap, div_rule: DivRule::Trunc,
            params: vec![wv("a", 32), wv("b", 32), wv("c", 32), wv("d", 32)],
            returns: vec![wv("r", 32)],
            locals: vec![],
            body: vec![
                Stmt::Assign(AssignStmt { lhs: "r".into(),
                    rhs: Expr::Add(
                        Box::new(Expr::Add(Box::new(Expr::Var("a".into())), Box::new(Expr::Var("b".into())))),
                        Box::new(Expr::Add(Box::new(Expr::Var("c".into())), Box::new(Expr::Var("d".into())))),
                    )}),
                Stmt::Return(ReturnStmt { values: vec![Expr::Var("r".into())] }),
            ],
            il_version: IL_VERSION,
        };
        let out = run(&f, vec![
            Value::Int(p30.clone()), Value::Int(p30.clone()),
            Value::Int(p30.clone()), Value::Int(p30),
        ]).unwrap();
        // 4 * 2^30 = 2^32 wraps to 0 in i32
        assert_eq!(out, InterpOutcome::Returned(vec![Value::Int(BigInt::zero())]));
    }

    // ── Go: -INT_MIN at 32-bit wraps back to INT_MIN ─────────────────────

    #[test]
    fn interp_go_neg_int_min_wraps() {
        let f = IlFunction {
            name: "neg".into(), lang: Lang::Go,
            int_rule: IntRule::Wrap, div_rule: DivRule::Trunc,
            params: vec![wv("a", 32)],
            returns: vec![wv("r", 32)],
            locals: vec![],
            body: vec![
                Stmt::Assign(AssignStmt { lhs: "r".into(),
                    rhs: Expr::Neg(Box::new(Expr::Var("a".into()))) }),
                Stmt::Return(ReturnStmt { values: vec![Expr::Var("r".into())] }),
            ],
            il_version: IL_VERSION,
        };
        let min32 = BigInt::from(i32::MIN);
        let out = run(&f, vec![Value::Int(min32.clone())]).unwrap();
        // -INT_MIN = 2^31 wraps to INT_MIN in i32
        assert_eq!(out, InterpOutcome::Returned(vec![Value::Int(min32)]));
    }

    // ── Go: INT_MIN / -1 wraps ────────────────────────────────────────────

    #[test]
    fn interp_go_int_min_div_minus_one_wraps() {
        let f = IlFunction {
            name: "div".into(), lang: Lang::Go,
            int_rule: IntRule::Wrap, div_rule: DivRule::Trunc,
            params: vec![wv("a", 32), wv("b", 32)],
            returns: vec![wv("r", 32)],
            locals: vec![],
            body: vec![
                Stmt::Check(CheckStmt {
                    pred: Pred::Cmp { lhs: Expr::Var("b".into()), op: CmpOp::Ne, rhs: Expr::IntLit(0) },
                    label: "nz".into(),
                }),
                Stmt::Assign(AssignStmt { lhs: "r".into(),
                    rhs: Expr::Div(Box::new(Expr::Var("a".into())), Box::new(Expr::Var("b".into()))) }),
                Stmt::Return(ReturnStmt { values: vec![Expr::Var("r".into())] }),
            ],
            il_version: IL_VERSION,
        };
        let min32 = BigInt::from(i32::MIN);
        // INT_MIN / -1 = 2^31; wraps to INT_MIN in i32 wrap mode
        let out = run(&f, vec![Value::Int(min32.clone()), Value::Int(-BigInt::one())]).unwrap();
        assert_eq!(out, InterpOutcome::Returned(vec![Value::Int(min32)]));
    }

    // ── C: INT_MIN / -1 → Refuted (literal) ──────────────────────────────

    #[test]
    fn interp_c_intmin_div_literal_minus_one_refuted() {
        let f = IlFunction {
            name: "c_div".into(), lang: Lang::C,
            int_rule: IntRule::CheckedC { width: 32 }, div_rule: DivRule::Trunc,
            params:  vec![wv("a", 32)],
            returns: vec![wv("r", 32)],
            locals: vec![],
            body: vec![
                Stmt::Assign(AssignStmt { lhs: "r".into(),
                    rhs: Expr::Div(Box::new(Expr::Var("a".into())), Box::new(Expr::IntLit(-1))) }),
                Stmt::Return(ReturnStmt { values: vec![Expr::Var("r".into())] }),
            ],
            il_version: IL_VERSION,
        };
        let min32 = BigInt::from(i32::MIN);
        let out = run(&f, vec![Value::Int(min32)]).unwrap();
        assert!(matches!(out, InterpOutcome::Refuted { .. }), "expected Refuted, got {:?}", out);
        // -5 / -1 = 5 → OK
        let ok = run(&f, vec![Value::Int(BigInt::from(-5i64))]).unwrap();
        assert_eq!(ok, InterpOutcome::Returned(vec![Value::Int(BigInt::from(5i64))]));
    }

    // ── C: INT_MIN / variable -1 → Refuted ───────────────────────────────

    #[test]
    fn interp_c_intmin_div_variable_minus_one_refuted() {
        let f = IlFunction {
            name: "c_div_var".into(), lang: Lang::C,
            int_rule: IntRule::CheckedC { width: 32 }, div_rule: DivRule::Trunc,
            params:  vec![wv("a", 32), wv("b", 32)],
            returns: vec![wv("r", 32)],
            locals: vec![],
            body: vec![
                Stmt::Check(CheckStmt {
                    pred: Pred::Cmp { lhs: Expr::Var("b".into()), op: CmpOp::Ne, rhs: Expr::IntLit(0) },
                    label: "nz".into(),
                }),
                Stmt::Assign(AssignStmt { lhs: "r".into(),
                    rhs: Expr::Div(Box::new(Expr::Var("a".into())), Box::new(Expr::Var("b".into()))) }),
                Stmt::Return(ReturnStmt { values: vec![Expr::Var("r".into())] }),
            ],
            il_version: IL_VERSION,
        };
        let min32 = BigInt::from(i32::MIN);
        // b = -1 as a variable
        let out = run(&f, vec![Value::Int(min32), Value::Int(-BigInt::one())]).unwrap();
        assert!(matches!(out, InterpOutcome::Refuted { .. }), "expected Refuted, got {:?}", out);
    }

    // ── C: overflow → Refuted, not error ─────────────────────────────────

    #[test]
    fn interp_c_overflow_refuted() {
        let f = IlFunction {
            name: "c_add".into(), lang: Lang::C,
            int_rule: IntRule::CheckedC { width: 32 }, div_rule: DivRule::Trunc,
            params: vec![wv("a", 32), wv("b", 32)],
            returns: vec![wv("r", 32)],
            locals: vec![],
            body: vec![
                Stmt::Assign(AssignStmt { lhs: "r".into(),
                    rhs: Expr::Add(Box::new(Expr::Var("a".into())), Box::new(Expr::Var("b".into()))) }),
                Stmt::Return(ReturnStmt { values: vec![Expr::Var("r".into())] }),
            ],
            il_version: IL_VERSION,
        };
        let out = run(&f, args(&[i32::MAX as i64, 1])).unwrap();
        assert!(matches!(out, InterpOutcome::Refuted { .. }));
        let ok = run(&f, args(&[1, 2])).unwrap();
        assert_eq!(ok, InterpOutcome::Returned(vec![n(3)]));
    }

    // ── Python floor div ──────────────────────────────────────────────────

    #[test]
    fn interp_py_floor_div_negative() {
        let f = IlFunction {
            name: "py_div".into(), lang: Lang::Python,
            int_rule: IntRule::Bigint, div_rule: DivRule::Floor,
            params: vec![iv("a"), iv("b")], returns: vec![iv("q"), iv("r")], locals: vec![],
            body: vec![
                Stmt::Check(CheckStmt { pred: Pred::Cmp { lhs: Expr::Var("b".into()), op: CmpOp::Ne, rhs: Expr::IntLit(0) }, label: "nz".into() }),
                Stmt::Assign(AssignStmt { lhs: "q".into(), rhs: Expr::Div(Box::new(Expr::Var("a".into())), Box::new(Expr::Var("b".into()))) }),
                Stmt::Assign(AssignStmt { lhs: "r".into(), rhs: Expr::Mod(Box::new(Expr::Var("a".into())), Box::new(Expr::Var("b".into()))) }),
                Stmt::Return(ReturnStmt { values: vec![Expr::Var("q".into()), Expr::Var("r".into())] }),
            ],
            il_version: IL_VERSION,
        };
        // Python: -7 // 2 = -4, -7 % 2 = 1
        let out = run(&f, args(&[-7, 2])).unwrap();
        assert_eq!(out, InterpOutcome::Returned(vec![n(-4), n(1)]));
    }

    // ── Java/Go trunc div ─────────────────────────────────────────────────

    #[test]
    fn interp_java_trunc_div_negative() {
        let f = IlFunction {
            name: "java_div".into(), lang: Lang::Java,
            int_rule: IntRule::Wrap, div_rule: DivRule::Trunc,
            params: vec![wv("a", 64), wv("b", 64)], returns: vec![wv("q", 64), wv("r", 64)], locals: vec![],
            body: vec![
                Stmt::Check(CheckStmt { pred: Pred::Cmp { lhs: Expr::Var("b".into()), op: CmpOp::Ne, rhs: Expr::IntLit(0) }, label: "nz".into() }),
                Stmt::Assign(AssignStmt { lhs: "q".into(), rhs: Expr::Div(Box::new(Expr::Var("a".into())), Box::new(Expr::Var("b".into()))) }),
                Stmt::Assign(AssignStmt { lhs: "r".into(), rhs: Expr::Mod(Box::new(Expr::Var("a".into())), Box::new(Expr::Var("b".into()))) }),
                Stmt::Return(ReturnStmt { values: vec![Expr::Var("q".into()), Expr::Var("r".into())] }),
            ],
            il_version: IL_VERSION,
        };
        // Java: -7 / 2 = -3, -7 % 2 = -1
        let out = run(&f, args(&[-7, 2])).unwrap();
        assert_eq!(out, InterpOutcome::Returned(vec![n(-3), n(-1)]));
    }

    // ── Java: nested add with 2^30 each ──────────────────────────────────

    #[test]
    fn interp_java_nested_add_2pow30() {
        let p30 = BigInt::from(1i64 << 30);
        let f = IlFunction {
            name: "nadd".into(), lang: Lang::Java,
            int_rule: IntRule::Wrap, div_rule: DivRule::Trunc,
            params: vec![wv("a", 32), wv("b", 32), wv("c", 32), wv("d", 32)],
            returns: vec![wv("r", 32)],
            locals: vec![],
            body: vec![
                Stmt::Assign(AssignStmt { lhs: "r".into(),
                    rhs: Expr::Add(
                        Box::new(Expr::Add(Box::new(Expr::Var("a".into())), Box::new(Expr::Var("b".into())))),
                        Box::new(Expr::Add(Box::new(Expr::Var("c".into())), Box::new(Expr::Var("d".into())))),
                    )}),
                Stmt::Return(ReturnStmt { values: vec![Expr::Var("r".into())] }),
            ],
            il_version: IL_VERSION,
        };
        let out = run(&f, vec![
            Value::Int(p30.clone()), Value::Int(p30.clone()),
            Value::Int(p30.clone()), Value::Int(p30),
        ]).unwrap();
        assert_eq!(out, InterpOutcome::Returned(vec![Value::Int(BigInt::zero())]));
    }

    // ── Java: -INT_MIN (32-bit) wraps to INT_MIN ──────────────────────────

    #[test]
    fn interp_java_neg_int_min_wraps() {
        let f = IlFunction {
            name: "neg".into(), lang: Lang::Java,
            int_rule: IntRule::Wrap, div_rule: DivRule::Trunc,
            params: vec![wv("a", 32)],
            returns: vec![wv("r", 32)],
            locals: vec![],
            body: vec![
                Stmt::Assign(AssignStmt { lhs: "r".into(),
                    rhs: Expr::Neg(Box::new(Expr::Var("a".into()))) }),
                Stmt::Return(ReturnStmt { values: vec![Expr::Var("r".into())] }),
            ],
            il_version: IL_VERSION,
        };
        let min32 = BigInt::from(i32::MIN);
        let out = run(&f, vec![Value::Int(min32.clone())]).unwrap();
        assert_eq!(out, InterpOutcome::Returned(vec![Value::Int(min32)]));
    }

    // ── Java: INT_MIN / -1 wraps ──────────────────────────────────────────

    #[test]
    fn interp_java_int_min_div_minus_one_wraps() {
        let f = IlFunction {
            name: "div".into(), lang: Lang::Java,
            int_rule: IntRule::Wrap, div_rule: DivRule::Trunc,
            params: vec![wv("a", 32), wv("b", 32)],
            returns: vec![wv("r", 32)],
            locals: vec![],
            body: vec![
                Stmt::Check(CheckStmt {
                    pred: Pred::Cmp { lhs: Expr::Var("b".into()), op: CmpOp::Ne, rhs: Expr::IntLit(0) },
                    label: "nz".into(),
                }),
                Stmt::Assign(AssignStmt { lhs: "r".into(),
                    rhs: Expr::Div(Box::new(Expr::Var("a".into())), Box::new(Expr::Var("b".into()))) }),
                Stmt::Return(ReturnStmt { values: vec![Expr::Var("r".into())] }),
            ],
            il_version: IL_VERSION,
        };
        let min32 = BigInt::from(i32::MIN);
        let out = run(&f, vec![Value::Int(min32.clone()), Value::Int(-BigInt::one())]).unwrap();
        // INT_MIN / -1 = 2^31 → wraps to INT_MIN in Java i32
        assert_eq!(out, InterpOutcome::Returned(vec![Value::Int(min32)]));
    }

    // ── C: INT_MIN % -1 → Refuted (literal divisor) ──────────────────────

    #[test]
    fn interp_c_intmin_mod_literal_minus_one_refuted() {
        let f = IlFunction {
            name: "c_mod".into(), lang: Lang::C,
            int_rule: IntRule::CheckedC { width: 32 }, div_rule: DivRule::Trunc,
            params:  vec![wv("a", 32)],
            returns: vec![wv("r", 32)],
            locals: vec![],
            body: vec![
                Stmt::Assign(AssignStmt { lhs: "r".into(),
                    rhs: Expr::Mod(Box::new(Expr::Var("a".into())), Box::new(Expr::IntLit(-1))) }),
                Stmt::Return(ReturnStmt { values: vec![Expr::Var("r".into())] }),
            ],
            il_version: IL_VERSION,
        };
        let min32 = BigInt::from(i32::MIN);
        let out = run(&f, vec![Value::Int(min32)]).unwrap();
        assert!(matches!(out, InterpOutcome::Refuted { .. }), "expected Refuted, got {:?}", out);
        // -7 % -1 = 0 → OK
        let ok = run(&f, vec![Value::Int(BigInt::from(-7i64))]).unwrap();
        assert_eq!(ok, InterpOutcome::Returned(vec![Value::Int(BigInt::zero())]));
    }

    // ── C: INT_MIN % variable -1 → Refuted ───────────────────────────────

    #[test]
    fn interp_c_intmin_mod_variable_minus_one_refuted() {
        let f = IlFunction {
            name: "c_mod_var".into(), lang: Lang::C,
            int_rule: IntRule::CheckedC { width: 32 }, div_rule: DivRule::Trunc,
            params:  vec![wv("a", 32), wv("b", 32)],
            returns: vec![wv("r", 32)],
            locals: vec![],
            body: vec![
                Stmt::Check(CheckStmt {
                    pred: Pred::Cmp { lhs: Expr::Var("b".into()), op: CmpOp::Ne, rhs: Expr::IntLit(0) },
                    label: "nz".into(),
                }),
                Stmt::Assign(AssignStmt { lhs: "r".into(),
                    rhs: Expr::Mod(Box::new(Expr::Var("a".into())), Box::new(Expr::Var("b".into()))) }),
                Stmt::Return(ReturnStmt { values: vec![Expr::Var("r".into())] }),
            ],
            il_version: IL_VERSION,
        };
        let min32 = BigInt::from(i32::MIN);
        let out = run(&f, vec![Value::Int(min32), Value::Int(-BigInt::one())]).unwrap();
        assert!(matches!(out, InterpOutcome::Refuted { .. }), "expected Refuted, got {:?}", out);
    }

    // ── Check failure / Unsupported ───────────────────────────────────────

    #[test]
    fn interp_check_failure() {
        let f = IlFunction {
            name: "checked".into(), lang: Lang::Python,
            int_rule: IntRule::Bigint, div_rule: DivRule::Floor,
            params: vec![iv("x")], returns: vec![iv("r")], locals: vec![],
            body: vec![
                Stmt::Check(CheckStmt { pred: Pred::Cmp { lhs: Expr::Var("x".into()), op: CmpOp::Gt, rhs: Expr::IntLit(0) }, label: "positive".into() }),
                Stmt::Return(ReturnStmt { values: vec![Expr::Var("x".into())] }),
            ],
            il_version: IL_VERSION,
        };
        let fail = run(&f, args(&[0])).unwrap();
        assert!(matches!(fail, InterpOutcome::Refuted { label, .. } if label == "positive"));
        let ok = run(&f, args(&[1])).unwrap();
        assert_eq!(ok, InterpOutcome::Returned(vec![n(1)]));
    }

    #[test]
    fn interp_unsupported() {
        let f = IlFunction {
            name: "unsp".into(), lang: Lang::Python,
            int_rule: IntRule::Bigint, div_rule: DivRule::Floor,
            params: vec![iv("x")], returns: vec![iv("r")], locals: vec![],
            body: vec![Stmt::Unsupported(UnsupportedStmt { reason: "while-loop".into() })],
            il_version: IL_VERSION,
        };
        let out = run(&f, args(&[1])).unwrap();
        assert_eq!(out, InterpOutcome::Unsupported("while-loop".into()));
    }

    // ── Wrap: If.cond with arithmetic — INT_MAX+1 wraps before comparison ───

    fn wrap_if_add_lt_zero(lang: Lang) -> IlFunction {
        // if (a + b) < 0 { r = 1 } else { r = 0 }; return r
        // With a=INT_MAX, b=1 → a+b wraps to INT_MIN → INT_MIN < 0 → r=1
        IlFunction {
            name: "if_add_lt".into(), lang: lang.clone(),
            int_rule: IntRule::Wrap, div_rule: DivRule::Trunc,
            params:  vec![wv("a", 32), wv("b", 32)],
            returns: vec![wv("r", 32)],
            locals:  vec![],
            body: vec![
                Stmt::Assign(AssignStmt { lhs: "r".into(), rhs: Expr::IntLit(0) }),
                Stmt::If(IfStmt {
                    cond: Pred::Cmp {
                        lhs: Expr::Add(Box::new(Expr::Var("a".into())), Box::new(Expr::Var("b".into()))),
                        op:  CmpOp::Lt,
                        rhs: Expr::IntLit(0),
                    },
                    then_: vec![Stmt::Assign(AssignStmt { lhs: "r".into(), rhs: Expr::IntLit(1) })],
                    else_: vec![],
                }),
                Stmt::Return(ReturnStmt { values: vec![Expr::Var("r".into())] }),
            ],
            il_version: IL_VERSION,
        }
    }

    #[test]
    fn interp_go_if_add_wraps_before_cmp() {
        let f = wrap_if_add_lt_zero(Lang::Go);
        let max32 = BigInt::from(i32::MAX);
        // INT_MAX + 1 → wraps to INT_MIN → INT_MIN < 0 → branch taken → r=1
        let out = run(&f, vec![Value::Int(max32), Value::Int(BigInt::one())]).unwrap();
        assert_eq!(out, InterpOutcome::Returned(vec![Value::Int(BigInt::one())]));
        // 1 + 1 = 2 → not < 0 → r=0
        let ok = run(&f, vec![Value::Int(BigInt::one()), Value::Int(BigInt::one())]).unwrap();
        assert_eq!(ok, InterpOutcome::Returned(vec![Value::Int(BigInt::zero())]));
    }

    #[test]
    fn interp_java_if_add_wraps_before_cmp() {
        let f = wrap_if_add_lt_zero(Lang::Java);
        let max32 = BigInt::from(i32::MAX);
        let out = run(&f, vec![Value::Int(max32), Value::Int(BigInt::one())]).unwrap();
        assert_eq!(out, InterpOutcome::Returned(vec![Value::Int(BigInt::one())]));
    }

    // ── Wrap: Check.pred with arithmetic — INT_MAX+1 wraps before ≠ 0 check ─

    fn wrap_check_add_ne_zero(lang: Lang) -> IlFunction {
        // Check((a+b) != 0); return a+b
        // a=INT_MAX, b=1 → a+b wraps to INT_MIN → INT_MIN != 0 → Check passes
        IlFunction {
            name: "chk_add_ne".into(), lang: lang.clone(),
            int_rule: IntRule::Wrap, div_rule: DivRule::Trunc,
            params:  vec![wv("a", 32), wv("b", 32)],
            returns: vec![wv("r", 32)],
            locals:  vec![],
            body: vec![
                Stmt::Check(CheckStmt {
                    pred: Pred::Cmp {
                        lhs: Expr::Add(Box::new(Expr::Var("a".into())), Box::new(Expr::Var("b".into()))),
                        op:  CmpOp::Ne,
                        rhs: Expr::IntLit(0),
                    },
                    label: "nonzero".into(),
                }),
                Stmt::Assign(AssignStmt { lhs: "r".into(),
                    rhs: Expr::Add(Box::new(Expr::Var("a".into())), Box::new(Expr::Var("b".into()))) }),
                Stmt::Return(ReturnStmt { values: vec![Expr::Var("r".into())] }),
            ],
            il_version: IL_VERSION,
        }
    }

    #[test]
    fn interp_go_check_add_wraps_ne_zero() {
        let f = wrap_check_add_ne_zero(Lang::Go);
        let max32 = BigInt::from(i32::MAX);
        let min32 = BigInt::from(i32::MIN);
        // INT_MAX+1 wraps to INT_MIN; INT_MIN != 0 → Check passes; r = INT_MIN
        let out = run(&f, vec![Value::Int(max32), Value::Int(BigInt::one())]).unwrap();
        assert_eq!(out, InterpOutcome::Returned(vec![Value::Int(min32)]));
        // -1 + 1 = 0 → Check fails → Refuted
        let refuted = run(&f, vec![Value::Int(BigInt::from(-1i64)), Value::Int(BigInt::one())]).unwrap();
        assert!(matches!(refuted, InterpOutcome::Refuted { label, .. } if label == "nonzero"));
    }

    #[test]
    fn interp_java_check_add_wraps_ne_zero() {
        let f = wrap_check_add_ne_zero(Lang::Java);
        let max32 = BigInt::from(i32::MAX);
        let min32 = BigInt::from(i32::MIN);
        let out = run(&f, vec![Value::Int(max32), Value::Int(BigInt::one())]).unwrap();
        assert_eq!(out, InterpOutcome::Returned(vec![Value::Int(min32)]));
    }

    // ── Wrap: Loop.end is an arithmetic expr — wraps before iteration count ─

    fn wrap_loop_end_add(lang: Lang) -> IlFunction {
        // s = 0; for i in [0, a+b): s = s + 1; return s
        // a=INT_MAX, b=1 → end = INT_MIN → [0, INT_MIN) has 0 iterations
        IlFunction {
            name: "loop_end_add".into(), lang: lang.clone(),
            int_rule: IntRule::Wrap, div_rule: DivRule::Trunc,
            params:  vec![wv("a", 32), wv("b", 32)],
            returns: vec![wv("s", 32)],
            locals:  vec![],
            body: vec![
                Stmt::Assign(AssignStmt { lhs: "s".into(), rhs: Expr::IntLit(0) }),
                Stmt::Loop(LoopStmt {
                    var:       "i".into(),
                    start:     Expr::IntLit(0),
                    end:       Expr::Add(Box::new(Expr::Var("a".into())), Box::new(Expr::Var("b".into()))),
                    inclusive: false,
                    body: vec![Stmt::Assign(AssignStmt {
                        lhs: "s".into(),
                        rhs: Expr::Add(Box::new(Expr::Var("s".into())), Box::new(Expr::IntLit(1))),
                    })],
                }),
                Stmt::Return(ReturnStmt { values: vec![Expr::Var("s".into())] }),
            ],
            il_version: IL_VERSION,
        }
    }

    #[test]
    fn interp_go_loop_end_wraps_zero_iterations() {
        let f = wrap_loop_end_add(Lang::Go);
        let max32 = BigInt::from(i32::MAX);
        // end = INT_MAX+1 wraps to INT_MIN; [0, INT_MIN) → 0 iterations
        let out = run(&f, vec![Value::Int(max32), Value::Int(BigInt::one())]).unwrap();
        assert_eq!(out, InterpOutcome::Returned(vec![Value::Int(BigInt::zero())]));
        // end = 3 → [0,3) = 3 iterations
        let ok = run(&f, vec![Value::Int(BigInt::from(2i64)), Value::Int(BigInt::one())]).unwrap();
        assert_eq!(ok, InterpOutcome::Returned(vec![Value::Int(BigInt::from(3i64))]));
    }

    #[test]
    fn interp_java_loop_end_wraps_zero_iterations() {
        let f = wrap_loop_end_add(Lang::Java);
        let max32 = BigInt::from(i32::MAX);
        let out = run(&f, vec![Value::Int(max32), Value::Int(BigInt::one())]).unwrap();
        assert_eq!(out, InterpOutcome::Returned(vec![Value::Int(BigInt::zero())]));
    }

    // ── Wrap: loop variable has a width; body If (i+1)<n evaluates ─────────

    fn wrap_loop_body_if(lang: Lang) -> IlFunction {
        // r = 0; for i in [0, n) { if (i+1) < n { r = r+1 } }; return r
        // With n=3: iterations i=0,1,2 → (1<3, 2<3, 3<3) → r=2
        IlFunction {
            name: "loop_if".into(), lang: lang.clone(),
            int_rule: IntRule::Wrap, div_rule: DivRule::Trunc,
            params:  vec![wv("n", 32)],
            returns: vec![wv("r", 32)],
            locals:  vec![],
            body: vec![
                Stmt::Assign(AssignStmt { lhs: "r".into(), rhs: Expr::IntLit(0) }),
                Stmt::Loop(LoopStmt {
                    var: "i".into(),
                    start: Expr::IntLit(0),
                    end:   Expr::Var("n".into()),
                    inclusive: false,
                    body: vec![Stmt::If(IfStmt {
                        cond: Pred::Cmp {
                            lhs: Expr::Add(Box::new(Expr::Var("i".into())), Box::new(Expr::IntLit(1))),
                            op:  CmpOp::Lt,
                            rhs: Expr::Var("n".into()),
                        },
                        then_: vec![Stmt::Assign(AssignStmt { lhs: "r".into(),
                            rhs: Expr::Add(Box::new(Expr::Var("r".into())), Box::new(Expr::IntLit(1))) })],
                        else_: vec![],
                    })],
                }),
                Stmt::Return(ReturnStmt { values: vec![Expr::Var("r".into())] }),
            ],
            il_version: IL_VERSION,
        }
    }

    #[test]
    fn interp_go_loop_body_if_uses_loop_var_width() {
        let f = wrap_loop_body_if(Lang::Go);
        let out = run(&f, vec![Value::Int(BigInt::from(3i64))]).unwrap();
        assert_eq!(out, InterpOutcome::Returned(vec![Value::Int(BigInt::from(2i64))]));
    }

    #[test]
    fn interp_java_loop_body_if_uses_loop_var_width() {
        let f = wrap_loop_body_if(Lang::Java);
        let out = run(&f, vec![Value::Int(BigInt::from(3i64))]).unwrap();
        assert_eq!(out, InterpOutcome::Returned(vec![Value::Int(BigInt::from(2i64))]));
    }

    // ── Wrap: loop-body Check (i+1)>0 evaluates (loop-var width) ──────────

    fn wrap_loop_body_check(lang: Lang) -> IlFunction {
        // r = 0; for i in [0, n) { Check((i+1) > 0); r = r+1 }; return r
        IlFunction {
            name: "loop_chk".into(), lang: lang.clone(),
            int_rule: IntRule::Wrap, div_rule: DivRule::Trunc,
            params:  vec![wv("n", 32)],
            returns: vec![wv("r", 32)],
            locals:  vec![],
            body: vec![
                Stmt::Assign(AssignStmt { lhs: "r".into(), rhs: Expr::IntLit(0) }),
                Stmt::Loop(LoopStmt {
                    var: "i".into(),
                    start: Expr::IntLit(0),
                    end:   Expr::Var("n".into()),
                    inclusive: false,
                    body: vec![
                        Stmt::Check(CheckStmt {
                            pred: Pred::Cmp {
                                lhs: Expr::Add(Box::new(Expr::Var("i".into())), Box::new(Expr::IntLit(1))),
                                op:  CmpOp::Gt,
                                rhs: Expr::IntLit(0),
                            },
                            label: "pos".into(),
                        }),
                        Stmt::Assign(AssignStmt { lhs: "r".into(),
                            rhs: Expr::Add(Box::new(Expr::Var("r".into())), Box::new(Expr::IntLit(1))) }),
                    ],
                }),
                Stmt::Return(ReturnStmt { values: vec![Expr::Var("r".into())] }),
            ],
            il_version: IL_VERSION,
        }
    }

    #[test]
    fn interp_go_loop_body_check_uses_loop_var_width() {
        let f = wrap_loop_body_check(Lang::Go);
        let out = run(&f, vec![Value::Int(BigInt::from(3i64))]).unwrap();
        assert_eq!(out, InterpOutcome::Returned(vec![Value::Int(BigInt::from(3i64))]));
    }

    #[test]
    fn interp_java_loop_body_check_uses_loop_var_width() {
        let f = wrap_loop_body_check(Lang::Java);
        let out = run(&f, vec![Value::Int(BigInt::from(3i64))]).unwrap();
        assert_eq!(out, InterpOutcome::Returned(vec![Value::Int(BigInt::from(3i64))]));
    }

    // ── Wrap: literal-only arithmetic in If.cond / Check.pred / Loop bounds ─

    fn wrap_literal_cond_fns(lang: Lang) -> Vec<IlFunction> {
        // (a) if (1+1)==2 then r=1 else r=0
        let f_if = IlFunction {
            name: "lit_if".into(), lang: lang.clone(),
            int_rule: IntRule::Wrap, div_rule: DivRule::Trunc,
            params: vec![], returns: vec![wv("r", 32)], locals: vec![],
            body: vec![
                Stmt::Assign(AssignStmt { lhs: "r".into(), rhs: Expr::IntLit(0) }),
                Stmt::If(IfStmt {
                    cond: Pred::Cmp {
                        lhs: Expr::Add(Box::new(Expr::IntLit(1)), Box::new(Expr::IntLit(1))),
                        op:  CmpOp::Eq,
                        rhs: Expr::IntLit(2),
                    },
                    then_: vec![Stmt::Assign(AssignStmt { lhs: "r".into(), rhs: Expr::IntLit(1) })],
                    else_: vec![],
                }),
                Stmt::Return(ReturnStmt { values: vec![Expr::Var("r".into())] }),
            ],
            il_version: IL_VERSION,
        };
        // (b) Check((1+1) != 0); r = 5
        let f_chk = IlFunction {
            name: "lit_chk".into(), lang: lang.clone(),
            int_rule: IntRule::Wrap, div_rule: DivRule::Trunc,
            params: vec![], returns: vec![wv("r", 32)], locals: vec![],
            body: vec![
                Stmt::Check(CheckStmt {
                    pred: Pred::Cmp {
                        lhs: Expr::Add(Box::new(Expr::IntLit(1)), Box::new(Expr::IntLit(1))),
                        op:  CmpOp::Ne,
                        rhs: Expr::IntLit(0),
                    },
                    label: "nonzero".into(),
                }),
                Stmt::Assign(AssignStmt { lhs: "r".into(), rhs: Expr::IntLit(5) }),
                Stmt::Return(ReturnStmt { values: vec![Expr::Var("r".into())] }),
            ],
            il_version: IL_VERSION,
        };
        // (c) s = 0; for i in [0+0, 1+2) { s = s+1 }; return s  → 3 iterations
        let f_loop = IlFunction {
            name: "lit_loop".into(), lang: lang.clone(),
            int_rule: IntRule::Wrap, div_rule: DivRule::Trunc,
            params: vec![], returns: vec![wv("s", 32)], locals: vec![],
            body: vec![
                Stmt::Assign(AssignStmt { lhs: "s".into(), rhs: Expr::IntLit(0) }),
                Stmt::Loop(LoopStmt {
                    var: "i".into(),
                    start: Expr::Add(Box::new(Expr::IntLit(0)), Box::new(Expr::IntLit(0))),
                    end:   Expr::Add(Box::new(Expr::IntLit(1)), Box::new(Expr::IntLit(2))),
                    inclusive: false,
                    body: vec![Stmt::Assign(AssignStmt {
                        lhs: "s".into(),
                        rhs: Expr::Add(Box::new(Expr::Var("s".into())), Box::new(Expr::IntLit(1))),
                    })],
                }),
                Stmt::Return(ReturnStmt { values: vec![Expr::Var("s".into())] }),
            ],
            il_version: IL_VERSION,
        };
        vec![f_if, f_chk, f_loop]
    }

    #[test]
    fn interp_go_literal_arith_in_if_check_loop() {
        let fns = wrap_literal_cond_fns(Lang::Go);
        // If (1+1)==2 → r=1
        assert_eq!(run(&fns[0], vec![]).unwrap(),
                   InterpOutcome::Returned(vec![Value::Int(BigInt::one())]));
        // Check (1+1)!=0 passes → r=5
        assert_eq!(run(&fns[1], vec![]).unwrap(),
                   InterpOutcome::Returned(vec![Value::Int(BigInt::from(5i64))]));
        // Loop [0+0, 1+2) → 3 iterations
        assert_eq!(run(&fns[2], vec![]).unwrap(),
                   InterpOutcome::Returned(vec![Value::Int(BigInt::from(3i64))]));
    }

    #[test]
    fn interp_java_literal_arith_in_if_check_loop() {
        let fns = wrap_literal_cond_fns(Lang::Java);
        assert_eq!(run(&fns[0], vec![]).unwrap(),
                   InterpOutcome::Returned(vec![Value::Int(BigInt::one())]));
        assert_eq!(run(&fns[1], vec![]).unwrap(),
                   InterpOutcome::Returned(vec![Value::Int(BigInt::from(5i64))]));
        assert_eq!(run(&fns[2], vec![]).unwrap(),
                   InterpOutcome::Returned(vec![Value::Int(BigInt::from(3i64))]));
    }

    // ── Wrap: Abs(INT_MIN) wraps to INT_MIN → Abs(a)<0 is TRUE ─────────────

    fn wrap_if_abs_lt_zero(lang: Lang) -> IlFunction {
        // if Abs(a) < 0 { r = 1 } else { r = 0 }
        IlFunction {
            name: "abs_lt".into(), lang: lang.clone(),
            int_rule: IntRule::Wrap, div_rule: DivRule::Trunc,
            params:  vec![wv("a", 32)],
            returns: vec![wv("r", 32)],
            locals:  vec![],
            body: vec![
                Stmt::Assign(AssignStmt { lhs: "r".into(), rhs: Expr::IntLit(0) }),
                Stmt::If(IfStmt {
                    cond: Pred::Cmp {
                        lhs: Expr::Abs(Box::new(Expr::Var("a".into()))),
                        op:  CmpOp::Lt,
                        rhs: Expr::IntLit(0),
                    },
                    then_: vec![Stmt::Assign(AssignStmt { lhs: "r".into(), rhs: Expr::IntLit(1) })],
                    else_: vec![],
                }),
                Stmt::Return(ReturnStmt { values: vec![Expr::Var("r".into())] }),
            ],
            il_version: IL_VERSION,
        }
    }

    #[test]
    fn interp_java_abs_int_min_wraps_in_if() {
        let f = wrap_if_abs_lt_zero(Lang::Java);
        let min32 = BigInt::from(i32::MIN);
        // Math.abs(INT_MIN) == INT_MIN < 0 → branch taken → r=1
        let out = run(&f, vec![Value::Int(min32)]).unwrap();
        assert_eq!(out, InterpOutcome::Returned(vec![Value::Int(BigInt::one())]));
        // Abs(-5) = 5, not < 0 → r=0
        let ok = run(&f, vec![Value::Int(BigInt::from(-5i64))]).unwrap();
        assert_eq!(ok, InterpOutcome::Returned(vec![Value::Int(BigInt::zero())]));
    }

    #[test]
    fn interp_go_abs_int_min_wraps_in_if() {
        let f = wrap_if_abs_lt_zero(Lang::Go);
        let min32 = BigInt::from(i32::MIN);
        let out = run(&f, vec![Value::Int(min32)]).unwrap();
        assert_eq!(out, InterpOutcome::Returned(vec![Value::Int(BigInt::one())]));
    }

    // ── Wrap: literal shift (1<<31) wraps to INT_MIN → < 0 is TRUE ────────

    fn wrap_if_shl_literal_lt_zero(lang: Lang) -> IlFunction {
        // if (1 << 31) < 0 { r = 1 } else { r = 0 }
        IlFunction {
            name: "shl_lit".into(), lang: lang.clone(),
            int_rule: IntRule::Wrap, div_rule: DivRule::Trunc,
            params:  vec![],
            returns: vec![wv("r", 32)],
            locals:  vec![],
            body: vec![
                Stmt::Assign(AssignStmt { lhs: "r".into(), rhs: Expr::IntLit(0) }),
                Stmt::If(IfStmt {
                    cond: Pred::Cmp {
                        lhs: Expr::Shl(Box::new(Expr::IntLit(1)), Box::new(Expr::IntLit(31))),
                        op:  CmpOp::Lt,
                        rhs: Expr::IntLit(0),
                    },
                    then_: vec![Stmt::Assign(AssignStmt { lhs: "r".into(), rhs: Expr::IntLit(1) })],
                    else_: vec![],
                }),
                Stmt::Return(ReturnStmt { values: vec![Expr::Var("r".into())] }),
            ],
            il_version: IL_VERSION,
        }
    }

    #[test]
    fn interp_java_shl_literal_31_wraps_in_if() {
        let f = wrap_if_shl_literal_lt_zero(Lang::Java);
        // (1<<31) wraps to INT_MIN at i32 → INT_MIN < 0 → r=1
        let out = run(&f, vec![]).unwrap();
        assert_eq!(out, InterpOutcome::Returned(vec![Value::Int(BigInt::one())]));
    }

    #[test]
    fn interp_go_shl_literal_31_wraps_in_if() {
        let f = wrap_if_shl_literal_lt_zero(Lang::Go);
        let out = run(&f, vec![]).unwrap();
        assert_eq!(out, InterpOutcome::Returned(vec![Value::Int(BigInt::one())]));
    }

    // ── Wrap: shift of a variable inside arithmetic — (a<<1)+1 > 0 ────────

    fn wrap_if_shl_var_add_gt_zero(lang: Lang) -> IlFunction {
        // if (a << 1) + 1 > 0 { r = 1 } else { r = 0 }
        // a=1 → (1<<1)+1 = 3 > 0 → r=1
        IlFunction {
            name: "shl_var".into(), lang: lang.clone(),
            int_rule: IntRule::Wrap, div_rule: DivRule::Trunc,
            params:  vec![wv("a", 32)],
            returns: vec![wv("r", 32)],
            locals:  vec![],
            body: vec![
                Stmt::Assign(AssignStmt { lhs: "r".into(), rhs: Expr::IntLit(0) }),
                Stmt::If(IfStmt {
                    cond: Pred::Cmp {
                        lhs: Expr::Add(
                            Box::new(Expr::Shl(Box::new(Expr::Var("a".into())), Box::new(Expr::IntLit(1)))),
                            Box::new(Expr::IntLit(1)),
                        ),
                        op:  CmpOp::Gt,
                        rhs: Expr::IntLit(0),
                    },
                    then_: vec![Stmt::Assign(AssignStmt { lhs: "r".into(), rhs: Expr::IntLit(1) })],
                    else_: vec![],
                }),
                Stmt::Return(ReturnStmt { values: vec![Expr::Var("r".into())] }),
            ],
            il_version: IL_VERSION,
        }
    }

    #[test]
    fn interp_go_shl_var_add_gt_zero_in_if() {
        let f = wrap_if_shl_var_add_gt_zero(Lang::Go);
        // a=1 → 3 > 0 → r=1
        let out = run(&f, vec![Value::Int(BigInt::one())]).unwrap();
        assert_eq!(out, InterpOutcome::Returned(vec![Value::Int(BigInt::one())]));
        // a = 2^30 → (2^30<<1) wraps to 2^31 → INT_MIN; +1 wraps to INT_MIN+1 < 0 → r=0
        let p30 = BigInt::from(1i64 << 30);
        let neg = run(&f, vec![Value::Int(p30)]).unwrap();
        assert_eq!(neg, InterpOutcome::Returned(vec![Value::Int(BigInt::zero())]));
    }

    #[test]
    fn interp_java_shl_var_add_gt_zero_in_if() {
        let f = wrap_if_shl_var_add_gt_zero(Lang::Java);
        let out = run(&f, vec![Value::Int(BigInt::one())]).unwrap();
        assert_eq!(out, InterpOutcome::Returned(vec![Value::Int(BigInt::one())]));
    }

    // ── Loop sum ──────────────────────────────────────────────────────────

    #[test]
    fn interp_loop_sum() {
        let f = IlFunction {
            name: "sum_n".into(), lang: Lang::Python,
            int_rule: IntRule::Bigint, div_rule: DivRule::Floor,
            params: vec![iv("n")], returns: vec![iv("sum")], locals: vec![],
            body: vec![
                Stmt::Assign(AssignStmt { lhs: "sum".into(), rhs: Expr::IntLit(0) }),
                Stmt::Loop(LoopStmt {
                    var: "i".into(), start: Expr::IntLit(0), end: Expr::Var("n".into()),
                    inclusive: false,
                    body: vec![Stmt::Assign(AssignStmt { lhs: "sum".into(),
                        rhs: Expr::Add(Box::new(Expr::Var("sum".into())), Box::new(Expr::Var("i".into()))) })],
                }),
                Stmt::Return(ReturnStmt { values: vec![Expr::Var("sum".into())] }),
            ],
            il_version: IL_VERSION,
        };
        let out = run(&f, args(&[5])).unwrap();
        assert_eq!(out, InterpOutcome::Returned(vec![n(10)]));
    }
}
