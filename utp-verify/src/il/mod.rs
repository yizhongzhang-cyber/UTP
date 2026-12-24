//! UTP-IL — Unified Intermediate Language, v1
//!
//! Docs: docs/utp-il.md
//!
//! Five front-ends (Python, TypeScript, Go, Java, C) lower source functions
//! into this IL; the semantic layer (P1-2 interpreter, P1-4 VC generator)
//! works only against IL, never against any source language directly.

use serde::{Deserialize, Serialize};
use crate::ir::{Expr, Pred, Ty};

pub mod interp;

// ---------------------------------------------------------------------------
// Version constant
// ---------------------------------------------------------------------------

pub const IL_VERSION: u32 = 1;

// ---------------------------------------------------------------------------
// Integer arithmetic rules
// ---------------------------------------------------------------------------

/// Per-language integer arithmetic rule.
///
/// Records how the source language treats integer overflow; must match the
/// `lang` field (see `validate`).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum IntRule {
    /// Mathematical integers, unbounded — Python.
    Bigint,
    /// Two's-complement wrapping at each variable's WInt bit width —
    /// Java / Go. The rule itself carries no width: widths live on the
    /// variable types and are checked to be 8/16/32/64.
    Wrap,
    /// TypeScript: mathematical integers within ±(2^53−1). Any operation
    /// whose intermediate/final result may leave that range must be
    /// rejected by the front-end or preceded by a Check. `/` and `%`
    /// are not supported at all in IL v1 for safe_int functions.
    SafeInt,
    /// C: signed arithmetic generates explicit Check nodes when overflow
    /// cannot be excluded. All variable widths must equal `width`.
    /// `INT_MIN / -1` and `INT_MIN % -1` must also generate Checks.
    CheckedC { width: u8 },
}

/// Per-language division / modulo rule.
///
/// Must match `lang` (python → Floor; others → Trunc). IL Div/Mod nodes take
/// their meaning from this rule — NOT from the stage-0 euclidean
/// `ir::Expr::IntDiv` encoding, which is forbidden inside IL bodies.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum DivRule {
    /// Towards −∞; remainder sign follows the divisor — Python.
    Floor,
    /// Towards 0; remainder sign follows the dividend — Java/C/Go/TS.
    Trunc,
}

// ---------------------------------------------------------------------------
// Supported languages
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Lang {
    Python,
    TypeScript,
    Go,
    Java,
    C,
}

// ---------------------------------------------------------------------------
// Variable declaration
// ---------------------------------------------------------------------------

/// A named, typed slot (parameter, return slot, or local).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct IlVar {
    pub name: String,
    pub ty: Ty,
}

// ---------------------------------------------------------------------------
// Statement nodes
// ---------------------------------------------------------------------------

/// A single statement in a function body.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(rename_all = "PascalCase")]
pub enum Stmt {
    /// Single-name assignment: `lhs = rhs`. lhs may be a local or a return
    /// slot — never a parameter (parameters are pre-state observables).
    Assign(AssignStmt),
    /// Two-branch conditional. `else_` may be empty.
    If(IfStmt),
    /// Bounded for-loop: `for var in [start, end)` or `[start, end]`.
    Loop(LoopStmt),
    /// Explicit assertion / runtime check; failure means REFUTED.
    Check(CheckStmt),
    /// Function return; `values` aligns with the function's `returns` list.
    Return(ReturnStmt),
    /// Front-end cannot translate this construct — entire function → UNSUPPORTED.
    Unsupported(UnsupportedStmt),
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AssignStmt {
    pub lhs: String,
    pub rhs: Expr,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct IfStmt {
    pub cond: Pred,
    #[serde(rename = "then")]
    pub then_: Vec<Stmt>,
    #[serde(rename = "else", default)]
    pub else_: Vec<Stmt>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LoopStmt {
    /// Loop variable name (must not shadow any declared variable).
    pub var: String,
    pub start: Expr,
    pub end: Expr,
    /// `true` → closed interval `[start, end]`; `false` → half-open `[start, end)`.
    #[serde(default)]
    pub inclusive: bool,
    pub body: Vec<Stmt>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CheckStmt {
    pub pred: Pred,
    /// Short label for counterexample reports (e.g. "div_by_zero", "overflow").
    pub label: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ReturnStmt {
    /// One expression per entry in the function's `returns` list (by position).
    pub values: Vec<Expr>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct UnsupportedStmt {
    pub reason: String,
}

// ---------------------------------------------------------------------------
// Top-level IL function
// ---------------------------------------------------------------------------

/// An IL representation of one source function.
///
/// The semantic layer operates exclusively on this type; it never reads
/// source files directly.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct IlFunction {
    /// Source-language function name.
    pub name: String,
    /// Source language; determines rule-consistency checks.
    pub lang: Lang,
    /// Integer arithmetic rule; must be consistent with `lang`.
    pub int_rule: IntRule,
    /// Division / modulo rule; must be consistent with `lang`.
    pub div_rule: DivRule,
    /// Function parameters (pre-state observables, read-only).
    pub params: Vec<IlVar>,
    /// Return slots (post-state observables); named for alignment with spec.
    pub returns: Vec<IlVar>,
    /// Local variables (not visible to spec).
    #[serde(default)]
    pub locals: Vec<IlVar>,
    /// Function body — a sequence of statements.
    pub body: Vec<Stmt>,
    /// IL schema version; must equal `IL_VERSION`.
    #[serde(default = "il_version_default")]
    pub il_version: u32,
}

fn il_version_default() -> u32 { IL_VERSION }

// ---------------------------------------------------------------------------
// Validator
// ---------------------------------------------------------------------------

/// A single validation error, with a path to the offending node.
#[derive(Debug, Clone)]
pub struct ValidationError {
    pub path: String,
    pub message: String,
}

impl std::fmt::Display for ValidationError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "[{}] {}", self.path, self.message)
    }
}

/// Helper: JSON-structural identity key for guard matching.
fn expr_key(e: &Expr) -> String {
    serde_json::to_string(e).unwrap_or_default()
}

/// True when the expression is the integer literal `-1` in any of the
/// spellings a front-end might emit (IntLit(-1) or Neg(IntLit(1))).
fn is_minus_one(e: &Expr) -> bool {
    match e {
        Expr::IntLit(v) => *v == -1,
        Expr::Neg(inner) => matches!(**inner, Expr::IntLit(1)),
        _ => false,
    }
}

/// Compare two non-negative decimal digit strings: true iff a > b.
/// Leading zeros are ignored; caller guarantees digit-only strings.
fn bigdec_gt(a: &str, b: &str) -> bool {
    let a = a.trim_start_matches('0');
    let b = b.trim_start_matches('0');
    if a.len() != b.len() { return a.len() > b.len(); }
    a > b
}

/// True when `digits` (digit-only, non-negative) represents a non-zero value.
fn bigdec_nonzero(digits: &str) -> bool {
    digits.chars().any(|c| c != '0')
}

/// INT_MIN literal for a given width, as an Expr.
fn int_min_lit(width: u8) -> Expr {
    Expr::IntLit(-(1i64 << (width - 1)))
}

/// Validation context threaded through the body walk.
struct Ctx<'a> {
    /// All declared variable names (params + locals + returns).
    declared: std::collections::HashSet<&'a str>,
    /// Names that may be assigned (locals + returns). Parameters are read-only.
    assignable: std::collections::HashSet<&'a str>,
    /// Loop variables whose loop has finished — referencing them is an error.
    closed_loops: std::collections::HashSet<String>,
    /// Loop variables currently in scope (their assignment inside the loop
    /// body is an error, but reference is allowed).
    open_loops: Vec<String>,
    /// Guarded divisor expressions (div != 0): JSON key → the divisor Expr
    /// itself, so a later Assign to any variable mentioned inside the Expr can
    /// invalidate the guard (audit rev3 item 1).
    div_guards: std::collections::HashMap<String, Expr>,
    /// Dividend expressions guarded against INT_MIN (C only, / -1):
    /// JSON key → the dividend Expr, invalidated the same way.
    intmin_guards: std::collections::HashMap<String, Expr>,
    lang_is_ts: bool,
    int_rule: &'a IntRule,
    n_returns: usize,
}

/// Validate an `IlFunction` against the rules in `docs/utp-il.md` §8.
pub fn validate(func: &IlFunction) -> Result<(), Vec<ValidationError>> {
    let mut errors: Vec<ValidationError> = Vec::new();

    // (1) il_version
    if func.il_version != IL_VERSION {
        errors.push(ValidationError {
            path: "il_version".into(),
            message: format!("expected IL_VERSION={}, got {}", IL_VERSION, func.il_version),
        });
    }

    // (2) lang ↔ int_rule / div_rule matrix
    let int_ok = match (&func.lang, &func.int_rule) {
        (Lang::Python, IntRule::Bigint) => true,
        (Lang::TypeScript, IntRule::SafeInt) => true,
        (Lang::Go, IntRule::Wrap) | (Lang::Java, IntRule::Wrap) => true,
        (Lang::C, IntRule::CheckedC { width }) => {
            if ![8u8, 16, 32, 64].contains(width) {
                errors.push(ValidationError {
                    path: "int_rule.width".into(),
                    message: format!("checked_c width must be 8/16/32/64, got {}", width),
                });
            }
            true
        }
        _ => false,
    };
    if !int_ok {
        errors.push(ValidationError {
            path: "int_rule".into(),
            message: format!(
                "lang {:?} requires int_rule {:?}",
                func.lang,
                expected_int_rule(&func.lang)
            ),
        });
    }
    let div_ok = match (&func.lang, &func.div_rule) {
        (Lang::Python, DivRule::Floor) => true,
        (Lang::TypeScript, DivRule::Trunc)
        | (Lang::Go, DivRule::Trunc)
        | (Lang::Java, DivRule::Trunc)
        | (Lang::C, DivRule::Trunc) => true,
        _ => false,
    };
    if !div_ok {
        errors.push(ValidationError {
            path: "div_rule".into(),
            message: format!(
                "lang {:?} requires div_rule {:?}",
                func.lang,
                expected_div_rule(&func.lang)
            ),
        });
    }

    // (3) returns non-empty
    if func.returns.is_empty() {
        errors.push(ValidationError {
            path: "returns".into(),
            message: "IL function must declare at least one return slot".into(),
        });
    }

    // (4) unique variable names
    let mut seen: std::collections::HashSet<&str> = std::collections::HashSet::new();
    for v in func.params.iter().chain(func.returns.iter()).chain(func.locals.iter()) {
        if !seen.insert(v.name.as_str()) {
            errors.push(ValidationError {
                path: "variables".into(),
                message: format!("duplicate variable name '{}'", v.name),
            });
        }
    }

    // (5) type ↔ rule consistency and WInt widths
    let wrap_like = matches!(func.int_rule, IntRule::Wrap | IntRule::CheckedC { .. });
    for v in func.params.iter().chain(func.returns.iter()).chain(func.locals.iter()) {
        match &v.ty {
            Ty::Int => {
                if wrap_like {
                    errors.push(ValidationError {
                        path: format!("variable '{}'", v.name),
                        message: "Int type is forbidden under wrap/checked_c rules — use WInt".into(),
                    });
                }
            }
            Ty::WInt { width } => {
                if !wrap_like {
                    errors.push(ValidationError {
                        path: format!("variable '{}'", v.name),
                        message: "WInt type is forbidden under bigint/safe_int rules".into(),
                    });
                }
                if ![8u8, 16, 32, 64].contains(width) {
                    errors.push(ValidationError {
                        path: format!("variable '{}'", v.name),
                        message: format!("WInt width must be 8/16/32/64, got {}", width),
                    });
                }
                if let IntRule::CheckedC { width: rw } = &func.int_rule {
                    if width != rw {
                        errors.push(ValidationError {
                            path: format!("variable '{}'", v.name),
                            message: format!(
                                "checked_c requires every WInt width to equal the rule width {} (got {})",
                                rw, width
                            ),
                        });
                    }
                }
            }
            Ty::Float => {
                errors.push(ValidationError {
                    path: format!("variable '{}'", v.name),
                    message: "Float type is not part of IL v1".into(),
                });
            }
            _ => {}
        }
    }

    // (6)-(13) body walk
    let declared: std::collections::HashSet<&str> = func.params.iter()
        .chain(func.returns.iter())
        .chain(func.locals.iter())
        .map(|v| v.name.as_str())
        .collect();
    let assignable: std::collections::HashSet<&str> = func.returns.iter()
        .chain(func.locals.iter())
        .map(|v| v.name.as_str())
        .collect();
    let mut ctx = Ctx {
        declared,
        assignable,
        closed_loops: Default::default(),
        open_loops: Vec::new(),
        div_guards: Default::default(),
        intmin_guards: Default::default(),
        lang_is_ts: func.lang == Lang::TypeScript,
        int_rule: &func.int_rule,
        n_returns: func.returns.len(),
    };
    walk_seq(&func.body, &mut ctx, "body", &mut errors);

    // Every path must terminate in Return / Unsupported.
    if !terminates(&func.body) {
        errors.push(ValidationError {
            path: "body".into(),
            message: "not every path ends in a Return or Unsupported statement".into(),
        });
    }

    if errors.is_empty() { Ok(()) } else { Err(errors) }
}

fn expected_int_rule(lang: &Lang) -> IntRule {
    match lang {
        Lang::Python => IntRule::Bigint,
        Lang::TypeScript => IntRule::SafeInt,
        Lang::Go | Lang::Java => IntRule::Wrap,
        Lang::C => IntRule::CheckedC { width: 32 },
    }
}

fn expected_div_rule(lang: &Lang) -> DivRule {
    match lang {
        Lang::Python => DivRule::Floor,
        _ => DivRule::Trunc,
    }
}

/// A statement sequence terminates iff some statement is Return/Unsupported,
/// or is an If both of whose branches terminate.
fn terminates(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|s| match s {
        Stmt::Return(_) | Stmt::Unsupported(_) => true,
        Stmt::If(i) => terminates(&i.then_) && terminates(&i.else_),
        _ => false,
    })
}

/// Walk one statement sequence (path = e.g. "body", "body[1].then").
fn walk_seq(stmts: &[Stmt], ctx: &mut Ctx, path: &str, errors: &mut Vec<ValidationError>) {
    for (i, stmt) in stmts.iter().enumerate() {
        let here = format!("{}[{}]", path, i);
        // (11) nothing may follow a terminating statement in the same sequence.
        if stmt_is_terminal(stmt) {
            if i + 1 < stmts.len() {
                errors.push(ValidationError {
                    path: here.clone(),
                    message: "statement appears after a terminating Return/Unsupported/If \
                              in the same sequence"
                        .into(),
                });
            }
        }
        match stmt {
            Stmt::Assign(a) => {
                if !ctx.declared.contains(a.lhs.as_str()) {
                    errors.push(ValidationError {
                        path: format!("{}.lhs", here),
                        message: format!("assignment to undeclared variable '{}'", a.lhs),
                    });
                } else if !ctx.assignable.contains(a.lhs.as_str()) {
                    errors.push(ValidationError {
                        path: format!("{}.lhs", here),
                        message: format!(
                            "parameter '{}' is read-only — parameters cannot be assigned",
                            a.lhs
                        ),
                    });
                }
                if ctx.open_loops.iter().any(|v| v == &a.lhs) {
                    errors.push(ValidationError {
                        path: format!("{}.lhs", here),
                        message: format!("loop variable '{}' is assigned inside its loop", a.lhs),
                    });
                }
                let mut refs = Vec::new();
                scan_expr(&a.rhs, ctx, &format!("{}.rhs", here), errors, &mut refs);
                check_refs(&refs, ctx, &format!("{}.rhs", here), errors);
                check_div_guards(&a.rhs, ctx, &format!("{}.rhs", here), errors);
                // item 1 (rev3): invalidate any guard whose guarded expression
                // mentions the variable being overwritten.
                invalidate_guards_for(&a.lhs, ctx);
            }
            Stmt::If(s) => {
                let mut refs = Vec::new();
                scan_pred(&s.cond, ctx, &format!("{}.cond", here), errors, &mut refs);
                check_refs(&refs, ctx, &format!("{}.cond", here), errors);
                // item 3: Div/Mod inside If.cond must be guarded by prior guards
                check_div_guards_pred(&s.cond, ctx, &format!("{}.cond", here), errors);

                // item 1: snapshot guards; each branch may add new ones
                let div_before = ctx.div_guards.clone();
                let intmin_before = ctx.intmin_guards.clone();

                walk_seq(&s.then_, ctx, &format!("{}.then", here), errors);
                let div_after_then    = ctx.div_guards.clone();
                let intmin_after_then = ctx.intmin_guards.clone();

                // restore, run else branch from the same starting set
                ctx.div_guards    = div_before;
                ctx.intmin_guards = intmin_before;
                walk_seq(&s.else_, ctx, &format!("{}.else", here), errors);

                // item 1: after If only retain guards that hold on BOTH paths
                ctx.div_guards.retain(|k, _v| div_after_then.contains_key(k));
                ctx.intmin_guards.retain(|k, _v| intmin_after_then.contains_key(k));
            }
            Stmt::Loop(s) => {
                if ctx.declared.contains(s.var.as_str()) {
                    errors.push(ValidationError {
                        path: format!("{}.var", here),
                        message: format!("loop variable '{}' shadows a declared variable", s.var),
                    });
                }
                // start/end must only reference declared variables (the loop
                // variable is not yet bound here).
                let mut refs = Vec::new();
                scan_expr(&s.start, ctx, &format!("{}.start", here), errors, &mut refs);
                scan_expr(&s.end, ctx, &format!("{}.end", here), errors, &mut refs);
                check_refs(&refs, ctx, &format!("{}.start/end", here), errors);
                // item 3: Div/Mod inside Loop.start/end must be guarded too
                check_div_guards(&s.start, ctx, &format!("{}.start", here), errors);
                check_div_guards(&s.end, ctx, &format!("{}.end", here), errors);
                // (9) nested loops — recurse into If branches as well.
                for bad in find_nested_loops(&s.body) {
                    errors.push(ValidationError {
                        path: format!("{}.{}", here, bad),
                        message: "nested Loop is not supported in IL v1".into(),
                    });
                }
                // Loop bodies may not Return (early return inside a bounded
                // loop has no closed-form v1 semantics).
                for bad in find_loop_returns(&s.body) {
                    errors.push(ValidationError {
                        path: format!("{}.{}", here, bad),
                        message: "Return inside a loop body is not supported in IL v1".into(),
                    });
                }
                ctx.open_loops.push(s.var.clone());
                // item 1: snapshot guards; guards established inside the loop
                // body are scoped to the body and do not survive the loop.
                let div_before_loop = ctx.div_guards.clone();
                let intmin_before_loop = ctx.intmin_guards.clone();
                // item 1 (rev4): variables assigned inside the loop body
                // (including inside If branches) invalidate snapshot guards
                // that mention them — those guards must not be restored.
                let mut assigned_in_loop: Vec<String> = Vec::new();
                collect_assigned_vars(&s.body, &mut assigned_in_loop);
                walk_seq(&s.body, ctx, &format!("{}.body", here), errors);
                ctx.open_loops.pop();
                ctx.div_guards = div_before_loop;
                ctx.intmin_guards = intmin_before_loop;
                for v in &assigned_in_loop {
                    invalidate_guards_for(v, ctx);
                }
                ctx.closed_loops.insert(s.var.clone());
            }
            Stmt::Check(c) => {
                let mut refs = Vec::new();
                scan_pred(&c.pred, ctx, &format!("{}.pred", here), errors, &mut refs);
                check_refs(&refs, ctx, &format!("{}.pred", here), errors);
                // item 3: Div/Mod inside Check.pred may only use guards from
                // Checks that precede this one on the path.
                check_div_guards_pred(&c.pred, ctx, &format!("{}.pred", here), errors);
                harvest_guards(&c.pred, ctx);
            }
            Stmt::Return(r) => {
                if r.values.len() != ctx.n_returns {
                    errors.push(ValidationError {
                        path: format!("{}.values", here),
                        message: format!(
                            "Return has {} value(s) but function declares {} return slot(s)",
                            r.values.len(),
                            ctx.n_returns
                        ),
                    });
                }
                let mut refs = Vec::new();
                for (j, v) in r.values.iter().enumerate() {
                    scan_expr(v, ctx, &format!("{}.values[{}]", here, j), errors, &mut refs);
                }
                check_refs(&refs, ctx, &format!("{}.values", here), errors);
                check_div_guards_batch(&r.values, ctx, &format!("{}.values", here), errors);
            }
            Stmt::Unsupported(_) => {}
        }
    }
}

fn stmt_is_terminal(stmt: &Stmt) -> bool {
    match stmt {
        Stmt::Return(_) | Stmt::Unsupported(_) => true,
        Stmt::If(i) => terminates(&i.then_) && terminates(&i.else_),
        _ => false,
    }
}

/// Paths (relative to the loop body) of nested Loop / Return statements,
/// recursing through If branches (audit item 9).
fn find_nested_loops(stmts: &[Stmt]) -> Vec<String> {
    let mut out = Vec::new();
    for (i, s) in stmts.iter().enumerate() {
        match s {
            Stmt::Loop(_) => out.push(format!("body[{}]", i)),
            Stmt::If(f) => {
                for (tag, branch) in [("then", &f.then_), ("else", &f.else_)] {
                    for sub in find_nested_loops(branch) {
                        out.push(format!("body[{}].{}.{}", i, tag, sub));
                    }
                }
            }
            _ => {}
        }
    }
    out
}

fn find_loop_returns(stmts: &[Stmt]) -> Vec<String> {
    let mut out = Vec::new();
    for (i, s) in stmts.iter().enumerate() {
        match s {
            Stmt::Return(_) => out.push(format!("body[{}]", i)),
            Stmt::If(f) => {
                for (tag, branch) in [("then", &f.then_), ("else", &f.else_)] {
                    for sub in find_loop_returns(branch) {
                        out.push(format!("body[{}].{}.{}", i, tag, sub));
                    }
                }
            }
            _ => {}
        }
    }
    out
}

/// Check that every referenced variable is declared (or an in-scope loop var)
/// and not a loop variable whose loop already closed.
fn check_refs(refs: &[String], ctx: &Ctx, path: &str, errors: &mut Vec<ValidationError>) {
    for r in refs {
        let open = ctx.open_loops.iter().any(|v| v == r);
        if ctx.closed_loops.contains(r) {
            errors.push(ValidationError {
                path: path.into(),
                message: format!("loop variable '{}' referenced after its loop", r),
            });
        } else if !open && !ctx.declared.contains(r.as_str()) {
            errors.push(ValidationError {
                path: path.into(),
                message: format!("reference to undeclared variable '{}'", r),
            });
        }
    }
}

/// Walk an Expr: collect Var references, reject IntDiv / PrimedVar /
/// FloatLit, recurse into every child. One exhaustive walk over the IL-relevant
/// Expr variants; `_` covers leaf variants without variable references.
fn scan_expr(e: &Expr, ctx: &Ctx, path: &str, errors: &mut Vec<ValidationError>,
             refs: &mut Vec<String>) {
    use Expr::*;
    match e {
        Var(name) => refs.push(name.clone()),
        PrimedVar(_) => errors.push(ValidationError {
            path: path.into(),
            message: "PrimedVar is forbidden inside IL bodies (post-state vars are spec-side)"
                .into(),
        }),
        IntDiv(_, _) => errors.push(ValidationError {
            path: path.into(),
            message: "IntDiv (euclidean stage-0 node) is forbidden inside IL bodies — \
                      use Div, whose meaning is fixed by div_rule"
                .into(),
        }),
        FloatLit(_) => errors.push(ValidationError {
            path: path.into(),
            message: "FloatLit is forbidden inside IL bodies (Float is not part of IL v1)"
                .into(),
        }),
        IntLit(v) => {
            // item 6: safe_int literals must stay within ±(2^53−1)
            if matches!(ctx.int_rule, IntRule::SafeInt)
                && (*v as i128).unsigned_abs() > 9_007_199_254_740_991u128
            {
                errors.push(ValidationError {
                    path: path.into(),
                    message: format!(
                        "integer literal {} exceeds safe_int range ±(2^53−1 = 9007199254740991)",
                        v
                    ),
                });
            }
        }
        BigLit(s) => {
            // item 2 (rev4): BigLit must be a valid decimal integer string:
            // optional leading '-', followed by one or more ASCII digits,
            // no leading '+', spaces, or other characters.
            let digits = s.strip_prefix('-').unwrap_or(s.as_str());
            let valid = !digits.is_empty() && digits.chars().all(|c| c.is_ascii_digit());
            if !valid {
                errors.push(ValidationError {
                    path: path.into(),
                    message: format!("BigLit {:?} is not a valid decimal integer string", s),
                });
            } else if matches!(ctx.int_rule, IntRule::SafeInt) {
                // safe_int range check via big-integer string comparison:
                // |value| > 9007199254740991 (= 2^53 - 1)
                let abs_str = digits;
                const LIMIT: &str = "9007199254740991";
                if bigdec_gt(abs_str, LIMIT) {
                    errors.push(ValidationError {
                        path: path.into(),
                        message: format!(
                            "integer literal {} exceeds safe_int range \
                             ±(2^53−1 = 9007199254740991)",
                            s
                        ),
                    });
                }
            }
        }
        BoolLit(_) | StrLit(_) | CharLit(_)
        | MachineRef(_) | EnumVal { .. } | StateRef { .. } => {}
        Add(a, b) | Sub(a, b) | Mul(a, b) | Div(a, b) | Mod(a, b)
        | StrIndexOf(a, b) | SeqConcat(a, b) | StrConcat(a, b)
        | BitAnd(a, b) | BitOr(a, b) | BitXor(a, b) | Shl(a, b) | Shr(a, b)
        | SeqNth(a, b) => {
            scan_expr(a, ctx, path, errors, refs);
            scan_expr(b, ctx, path, errors, refs);
        }
        Neg(a) | Abs(a) | Floor(a) | Ceil(a) | StrLen(a) | SeqLen(a)
        | OkVal(a) | ErrVal(a) => {
            scan_expr(a, ctx, path, errors, refs);
        }
        TupleLit { elems } => {
            for c in elems { scan_expr(c, ctx, path, errors, refs); }
        }
        TupleGet { tup, .. } => {
            scan_expr(tup, ctx, path, errors, refs);
        }
        FieldGet { rec, .. } => {
            scan_expr(rec, ctx, path, errors, refs);
        }
        MapGet { map, key, .. } => {
            scan_expr(map, ctx, path, errors, refs);
            scan_expr(key, ctx, path, errors, refs);
        }
        MapSet { map, key, val } => {
            scan_expr(map, ctx, path, errors, refs);
            scan_expr(key, ctx, path, errors, refs);
            scan_expr(val, ctx, path, errors, refs);
        }
        SetAdd { set, elem } => {
            scan_expr(set, ctx, path, errors, refs);
            scan_expr(elem, ctx, path, errors, refs);
        }
        MapDelete { map, key, sentinel } => {
            scan_expr(map, ctx, path, errors, refs);
            scan_expr(key, ctx, path, errors, refs);
            scan_expr(sentinel, ctx, path, errors, refs);
        }
        SetRemove { set, elem } => {
            scan_expr(set, ctx, path, errors, refs);
            scan_expr(elem, ctx, path, errors, refs);
        }
        StrSubstr(s, start, len) => {
            scan_expr(s, ctx, path, errors, refs);
            scan_expr(start, ctx, path, errors, refs);
            scan_expr(len, ctx, path, errors, refs);
        }
        StrReplace(s, from, to) => {
            scan_expr(s, ctx, path, errors, refs);
            scan_expr(from, ctx, path, errors, refs);
            scan_expr(to, ctx, path, errors, refs);
        }
        StrAt { s, .. } => {
            scan_expr(s, ctx, path, errors, refs);
        }
    }
}

/// Walk a Pred: collect Var references (excluding quantifier binders),
/// reject forbidden Expr nodes anywhere inside.
fn scan_pred(p: &Pred, ctx: &Ctx, path: &str, errors: &mut Vec<ValidationError>,
             refs: &mut Vec<String>) {
    use crate::ir::Pred::*;
    match p {
        Cmp { lhs, rhs, .. } => {
            scan_expr(lhs, ctx, path, errors, refs);
            scan_expr(rhs, ctx, path, errors, refs);
        }
        And(v) | Or(v) => {
            for c in v { scan_pred(c, ctx, path, errors, refs); }
        }
        Not(a) | Implies(a, _) => {
            scan_pred(a, ctx, path, errors, refs);
            if let Implies(_, b) = p { scan_pred(b, ctx, path, errors, refs); }
        }
        True | False => {}
        StrContains { haystack, needle } | StrPrefix { prefix: haystack, s: needle }
        | StrSuffix { suffix: haystack, s: needle } | SeqContains { seq: haystack, elem: needle } => {
            scan_expr(haystack, ctx, path, errors, refs);
            scan_expr(needle, ctx, path, errors, refs);
        }
        ForAll { var, bound, body } | Exists { var, bound, body } => {
            scan_expr(bound, ctx, path, errors, refs);
            let mut inner = Vec::new();
            scan_pred(body, ctx, path, errors, &mut inner);
            for r in inner { if r != *var { refs.push(r); } }
        }
        IsSome { opt } | IsNone { opt } | IsOk { res: opt } | IsErr { res: opt } => {
            scan_expr(opt, ctx, path, errors, refs);
        }
        MapHasKey { map, key, sentinel, .. } => {
            for e in [map, key, sentinel] { scan_expr(e, ctx, path, errors, refs); }
        }
        SetContains { set, elem } => {
            scan_expr(set, ctx, path, errors, refs);
            scan_expr(elem, ctx, path, errors, refs);
        }
        SetSubset { sub, sup, .. } => {
            scan_expr(sub, ctx, path, errors, refs);
            scan_expr(sup, ctx, path, errors, refs);
        }
        MapEmpty { map, sentinel, .. } => {
            scan_expr(map, ctx, path, errors, refs);
            scan_expr(sentinel, ctx, path, errors, refs);
        }
        SetEmpty { set, .. } => { scan_expr(set, ctx, path, errors, refs); }
        MapForAll { map, sentinel, body, key_var, .. }
        | MapExists { map, sentinel, body, key_var, .. } => {
            for e in [map, sentinel] { scan_expr(e, ctx, path, errors, refs); }
            let mut inner = Vec::new();
            scan_pred(body, ctx, path, errors, &mut inner);
            for r in inner { if r != *key_var { refs.push(r); } }
        }
        SetExists { set, body, elem_var, .. } => {
            scan_expr(set, ctx, path, errors, refs);
            let mut inner = Vec::new();
            scan_pred(body, ctx, path, errors, &mut inner);
            for r in inner { if r != *elem_var { refs.push(r); } }
        }
    }
}

/// Returns true if `e` contains a reference to variable `var` anywhere.
fn expr_mentions_var(e: &Expr, var: &str) -> bool {
    match e {
        Expr::Var(name) => name == var,
        Expr::PrimedVar(name) => name == var,
        Expr::IntLit(_) | Expr::BigLit(_) | Expr::BoolLit(_) | Expr::StrLit(_)
        | Expr::CharLit(_) | Expr::MachineRef(_) | Expr::EnumVal { .. }
        | Expr::StateRef { .. } | Expr::IntDiv(_, _) | Expr::FloatLit(_) => false,
        Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) | Expr::Div(a, b)
        | Expr::Mod(a, b) | Expr::StrIndexOf(a, b) | Expr::SeqConcat(a, b)
        | Expr::StrConcat(a, b) | Expr::BitAnd(a, b) | Expr::BitOr(a, b)
        | Expr::BitXor(a, b) | Expr::Shl(a, b) | Expr::Shr(a, b)
        | Expr::SeqNth(a, b) => expr_mentions_var(a, var) || expr_mentions_var(b, var),
        Expr::Neg(a) | Expr::Abs(a) | Expr::Floor(a) | Expr::Ceil(a)
        | Expr::StrLen(a) | Expr::SeqLen(a) | Expr::OkVal(a) | Expr::ErrVal(a) => {
            expr_mentions_var(a, var)
        }
        Expr::TupleLit { elems } => elems.iter().any(|c| expr_mentions_var(c, var)),
        Expr::TupleGet { tup, .. } => expr_mentions_var(tup, var),
        Expr::FieldGet { rec, .. } => expr_mentions_var(rec, var),
        Expr::MapGet { map, key, .. } => {
            expr_mentions_var(map, var) || expr_mentions_var(key, var)
        }
        Expr::MapSet { map, key, val } => {
            expr_mentions_var(map, var) || expr_mentions_var(key, var)
                || expr_mentions_var(val, var)
        }
        Expr::SetAdd { set, elem } => {
            expr_mentions_var(set, var) || expr_mentions_var(elem, var)
        }
        Expr::MapDelete { map, key, sentinel } => {
            expr_mentions_var(map, var) || expr_mentions_var(key, var)
                || expr_mentions_var(sentinel, var)
        }
        Expr::SetRemove { set, elem } => {
            expr_mentions_var(set, var) || expr_mentions_var(elem, var)
        }
        Expr::StrSubstr(s, start, len) => {
            expr_mentions_var(s, var) || expr_mentions_var(start, var)
                || expr_mentions_var(len, var)
        }
        Expr::StrReplace(s, from, to) => {
            expr_mentions_var(s, var) || expr_mentions_var(from, var)
                || expr_mentions_var(to, var)
        }
        Expr::StrAt { s, .. } => expr_mentions_var(s, var),
    }
}

/// After `Assign(lhs = ...)`, drop every div-guard and INT_MIN guard whose
/// stored expression mentions `lhs` — the guard no longer holds because
/// the value it referred to may have changed (audit rev3 item 1).
/// Collect the set of variables assigned anywhere in `stmts`, including
/// inside If branches (recursively).  Used to determine which pre-loop
/// snapshot guards must be dropped after the loop.
fn collect_assigned_vars(stmts: &[Stmt], out: &mut Vec<String>) {
    for stmt in stmts {
        match stmt {
            Stmt::Assign(a) => {
                if !out.contains(&a.lhs) { out.push(a.lhs.clone()); }
            }
            Stmt::If(s) => {
                collect_assigned_vars(&s.then_, out);
                collect_assigned_vars(&s.else_, out);
            }
            _ => {}
        }
    }
}

fn invalidate_guards_for(lhs: &str, ctx: &mut Ctx) {
    ctx.div_guards.retain(|_k, expr| !expr_mentions_var(expr, lhs));
    ctx.intmin_guards.retain(|_k, expr| !expr_mentions_var(expr, lhs));
}

/// Extract div-by-zero / INT_MIN guards from a Check predicate.
///
/// Only the Check's top-level condition, or conjuncts of an And-chain, count
/// as guards (audit item 2): `Or`, `Not`, `Implies` never establish a guard —
/// `Check(x != 0 Or p)` does not imply `x != 0`.
///
/// Div-by-zero:  `D != 0` or `0 != D`  → records expr_key(D) in div_guards.
/// INT_MIN:      `V != INT_MIN` or `INT_MIN != V` → records expr_key(V) in
///               intmin_guards so that "V / -1" can be validated.
fn harvest_guards(p: &Pred, ctx: &mut Ctx) {
    use crate::ir::Pred::*;
    match p {
        Cmp { lhs, op: crate::ir::CmpOp::Ne, rhs } => {
            // div-by-zero guard: one side is 0
            if matches!(*rhs, Expr::IntLit(0)) {
                ctx.div_guards.insert(expr_key(lhs), lhs.clone());
            }
            if matches!(*lhs, Expr::IntLit(0)) {
                ctx.div_guards.insert(expr_key(rhs), rhs.clone());
            }
            // INT_MIN guard: one side is the INT_MIN literal — record the
            // other side (the dividend expression that must not equal INT_MIN).
            if let IntRule::CheckedC { width } = ctx.int_rule {
                if expr_matches_int_min(rhs, *width) {
                    ctx.intmin_guards.insert(expr_key(lhs), lhs.clone());
                }
                if expr_matches_int_min(lhs, *width) {
                    ctx.intmin_guards.insert(expr_key(rhs), rhs.clone());
                }
            }
        }
        And(v) => { for c in v { harvest_guards(c, ctx); } }
        // Or / Not / Implies: a disjunct or negated/displaced condition does
        // not establish a guard — do NOT recurse.
        _ => {}
    }
}

/// Does the expression equal the INT_MIN literal for `width` (either
/// IntLit(-(2^(w-1))) or a BigLit of the same value)?
fn expr_matches_int_min(e: &Expr, width: u8) -> bool {
    let want: i128 = -(1i128 << (width - 1));
    match e {
        Expr::IntLit(v) => (*v as i128) == want,
        Expr::BigLit(s) => s.parse::<i128>().map(|v| v == want).unwrap_or(false),
        _ => false,
    }
}

/// Collect Div/Mod divisor keys (and C INT_MIN obligations) inside one
/// expression; enforce guards and the TS prohibition.
fn check_div_guards_in(e: &Expr, ctx: &Ctx, path: &str, errors: &mut Vec<ValidationError>,
                       seen: &mut Vec<(String, String)>) {
    use Expr::*;
    match e {
        Add(a, b) | Sub(a, b) | Mul(a, b) | SeqConcat(a, b) | StrConcat(a, b)
        | SeqNth(a, b) | BitAnd(a, b) | BitOr(a, b) | BitXor(a, b)
        | Shl(a, b) | Shr(a, b) => {
            check_div_guards_in(a, ctx, path, errors, seen);
            check_div_guards_in(b, ctx, path, errors, seen);
        }
        Div(a, b) | Mod(a, b) => {
            check_div_guards_in(a, ctx, path, errors, seen);
            check_div_guards_in(b, ctx, path, errors, seen);
            if ctx.lang_is_ts {
                errors.push(ValidationError {
                    path: path.into(),
                    message: "Div/Mod is not supported for TypeScript in IL v1 \
                              (safe_int: '/' and '%' have IEEE-754 semantics)"
                        .into(),
                });
                return;
            }
            let dkey = expr_key(b);
            // A statically non-zero literal needs no runtime guard.
            let divisor_static_nonzero = match b.as_ref() {
                Expr::IntLit(v) => *v != 0,
                Expr::BigLit(s) => {
                    let digits = s.strip_prefix('-').unwrap_or(s.as_str());
                    !digits.is_empty()
                        && digits.chars().all(|c| c.is_ascii_digit())
                        && bigdec_nonzero(digits)
                }
                _ => false,
            };
            if !divisor_static_nonzero && !ctx.div_guards.contains_key(&dkey) {
                errors.push(ValidationError {
                    path: path.into(),
                    message: "division/modulo divisor is not guarded by a prior \
                              Check(divisor != 0) on this path"
                        .into(),
                });
            }
            if let IntRule::CheckedC { width } = ctx.int_rule {
                if is_minus_one(b) {
                    let akey = expr_key(a);
                    if !ctx.intmin_guards.contains_key(&akey) {
                        errors.push(ValidationError {
                            path: path.into(),
                            message: "division by -1 under checked_c requires a prior \
                                      Check(dividend != INT_MIN) guard"
                                .into(),
                        });
                    }
                }
            }
            seen.push((dkey, expr_key(a)));
        }
        Neg(a) | Abs(a) | Floor(a) | Ceil(a) | StrLen(a) | SeqLen(a)
        | OkVal(a) | ErrVal(a) => {
            check_div_guards_in(a, ctx, path, errors, seen);
        }
        _ => {}
    }
}

fn check_div_guards(e: &Expr, ctx: &Ctx, path: &str, errors: &mut Vec<ValidationError>) {
    let mut seen = Vec::new();
    check_div_guards_in(e, ctx, path, errors, &mut seen);
}

fn check_div_guards_batch(es: &[Expr], ctx: &Ctx, path: &str,
                          errors: &mut Vec<ValidationError>) {
    let mut seen = Vec::new();
    for e in es { check_div_guards_in(e, ctx, path, errors, &mut seen); }
}

/// Walk a Pred recursively and enforce div-by-zero / INT_MIN guards on every
/// Expr sub-term that contains Div or Mod.  Used for If.cond, Check.pred,
/// and Loop.start/end (audit item 3).
fn check_div_guards_pred(p: &Pred, ctx: &Ctx, path: &str,
                         errors: &mut Vec<ValidationError>) {
    let mut seen = Vec::new();
    check_div_guards_in_pred(p, ctx, path, errors, &mut seen);
}

fn check_div_guards_in_pred(p: &Pred, ctx: &Ctx, path: &str,
                             errors: &mut Vec<ValidationError>,
                             seen: &mut Vec<(String, String)>) {
    use crate::ir::Pred::*;
    match p {
        Cmp { lhs, rhs, .. } => {
            check_div_guards_in(lhs, ctx, path, errors, seen);
            check_div_guards_in(rhs, ctx, path, errors, seen);
        }
        And(v) | Or(v) => {
            for c in v { check_div_guards_in_pred(c, ctx, path, errors, seen); }
        }
        Not(a) => check_div_guards_in_pred(a, ctx, path, errors, seen),
        Implies(a, b) => {
            check_div_guards_in_pred(a, ctx, path, errors, seen);
            check_div_guards_in_pred(b, ctx, path, errors, seen);
        }
        // predicates that contain Expr sub-terms
        StrContains { haystack, needle } | StrPrefix { prefix: haystack, s: needle }
        | StrSuffix { suffix: haystack, s: needle }
        | SeqContains { seq: haystack, elem: needle } => {
            check_div_guards_in(haystack, ctx, path, errors, seen);
            check_div_guards_in(needle, ctx, path, errors, seen);
        }
        ForAll { bound, body, .. } | Exists { bound, body, .. } => {
            check_div_guards_in(bound, ctx, path, errors, seen);
            check_div_guards_in_pred(body, ctx, path, errors, seen);
        }
        IsSome { opt } | IsNone { opt } | IsOk { res: opt } | IsErr { res: opt } => {
            check_div_guards_in(opt, ctx, path, errors, seen);
        }
        MapHasKey { map, key, sentinel, .. } => {
            for e in [map, key, sentinel] {
                check_div_guards_in(e, ctx, path, errors, seen);
            }
        }
        SetContains { set, elem } => {
            check_div_guards_in(set, ctx, path, errors, seen);
            check_div_guards_in(elem, ctx, path, errors, seen);
        }
        SetSubset { sub, sup, .. } => {
            check_div_guards_in(sub, ctx, path, errors, seen);
            check_div_guards_in(sup, ctx, path, errors, seen);
        }
        MapEmpty { map, sentinel, .. } => {
            check_div_guards_in(map, ctx, path, errors, seen);
            check_div_guards_in(sentinel, ctx, path, errors, seen);
        }
        SetEmpty { set, .. } => {
            check_div_guards_in(set, ctx, path, errors, seen);
        }
        MapForAll { map, sentinel, body, .. }
        | MapExists { map, sentinel, body, .. } => {
            check_div_guards_in(map, ctx, path, errors, seen);
            check_div_guards_in(sentinel, ctx, path, errors, seen);
            check_div_guards_in_pred(body, ctx, path, errors, seen);
        }
        SetExists { set, body, .. } => {
            check_div_guards_in(set, ctx, path, errors, seen);
            check_div_guards_in_pred(body, ctx, path, errors, seen);
        }
        True | False => {}
    }
}

// ---------------------------------------------------------------------------
// Round-trip helpers
// ---------------------------------------------------------------------------

pub fn to_json(func: &IlFunction) -> Result<String, serde_json::Error> {
    serde_json::to_string_pretty(func)
}

pub fn from_json(s: &str) -> Result<IlFunction, serde_json::Error> {
    serde_json::from_str(s)
}

// ---------------------------------------------------------------------------
// Tests — every validation rule has one reject case and one near-miss accept
// case, per audit item 12.
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::{CmpOp, Expr, Pred};

    fn iv(name: &str) -> IlVar { IlVar { name: name.into(), ty: Ty::Int } }
    fn wv(name: &str, w: u8) -> IlVar { IlVar { name: name.into(), ty: Ty::WInt { width: w } } }

    fn assign(lhs: &str, rhs: Expr) -> Stmt {
        Stmt::Assign(AssignStmt { lhs: lhs.into(), rhs })
    }
    fn ret2(a: &str, b: &str) -> Stmt {
        Stmt::Return(ReturnStmt {
            values: vec![Expr::Var(a.into()), Expr::Var(b.into())],
        })
    }
    fn check_div_ne(name: &str) -> Stmt {
        Stmt::Check(CheckStmt {
            pred: Pred::Cmp {
                lhs: Expr::Var(name.into()),
                op: CmpOp::Ne,
                rhs: Expr::IntLit(0),
            },
            label: "div_by_zero".into(),
        })
    }
    fn check_intmin_ne(name: &str, width: u8) -> Stmt {
        Stmt::Check(CheckStmt {
            pred: Pred::Cmp {
                lhs: Expr::Var(name.into()),
                op: CmpOp::Ne,
                rhs: int_min_lit(width),
            },
            label: "int_min".into(),
        })
    }
    fn loop0(var: &str, body: Vec<Stmt>) -> Stmt {
        Stmt::Loop(LoopStmt {
            var: var.into(),
            start: Expr::IntLit(0),
            end: Expr::IntLit(3),
            inclusive: false,
            body,
        })
    }

    /// Python transfer: straight-line, valid.
    fn transfer_py() -> IlFunction {
        IlFunction {
            name: "transfer".into(),
            lang: Lang::Python,
            int_rule: IntRule::Bigint,
            div_rule: DivRule::Floor,
            params: vec![
                iv("from_balance"), iv("to_balance"), iv("amount"),
            ],
            returns: vec![iv("new_from"), iv("new_to")],
            locals: vec![],
            body: vec![
                assign("new_from", Expr::Sub(
                    Box::new(Expr::Var("from_balance".into())),
                    Box::new(Expr::Var("amount".into())),
                )),
                assign("new_to", Expr::Add(
                    Box::new(Expr::Var("to_balance".into())),
                    Box::new(Expr::Var("amount".into())),
                )),
                ret2("new_from", "new_to"),
            ],
            il_version: IL_VERSION,
        }
    }

    /// Go transfer: wrap rule, WInt64 vars.
    fn transfer_go() -> IlFunction {
        IlFunction {
            name: "Transfer".into(),
            lang: Lang::Go,
            int_rule: IntRule::Wrap,
            div_rule: DivRule::Trunc,
            params: vec![
                wv("fromBalance", 64), wv("toBalance", 64), wv("amount", 64),
            ],
            returns: vec![wv("newFrom", 64), wv("newTo", 64)],
            locals: vec![],
            body: vec![
                assign("newFrom", Expr::Sub(
                    Box::new(Expr::Var("fromBalance".into())),
                    Box::new(Expr::Var("amount".into())),
                )),
                assign("newTo", Expr::Add(
                    Box::new(Expr::Var("toBalance".into())),
                    Box::new(Expr::Var("amount".into())),
                )),
                ret2("newFrom", "newTo"),
            ],
            il_version: IL_VERSION,
        }
    }

    /// C transfer: checked_c width 32, matching WInt32 vars.
    fn transfer_c() -> IlFunction {
        IlFunction {
            name: "transfer".into(),
            lang: Lang::C,
            int_rule: IntRule::CheckedC { width: 32 },
            div_rule: DivRule::Trunc,
            params: vec![
                wv("from_balance", 32), wv("to_balance", 32), wv("amount", 32),
            ],
            returns: vec![wv("new_from", 32)],
            locals: vec![],
            body: vec![
                assign("new_from", Expr::Sub(
                    Box::new(Expr::Var("from_balance".into())),
                    Box::new(Expr::Var("amount".into())),
                )),
                Stmt::Return(ReturnStmt {
                    values: vec![Expr::Var("new_from".into())],
                }),
            ],
            il_version: IL_VERSION,
        }
    }

    /// Python apply_discount with a properly guarded Div.
    fn apply_discount_py() -> IlFunction {
        IlFunction {
            name: "apply_discount".into(),
            lang: Lang::Python,
            int_rule: IntRule::Bigint,
            div_rule: DivRule::Floor,
            params: vec![iv("price"), iv("discount_pct")],
            returns: vec![iv("result")],
            locals: vec![iv("hundred")],
            body: vec![
                assign("hundred", Expr::IntLit(100)),
                check_div_ne("hundred"),
                assign("result", Expr::Div(
                    Box::new(Expr::Mul(
                        Box::new(Expr::Var("price".into())),
                        Box::new(Expr::Sub(
                            Box::new(Expr::IntLit(100)),
                            Box::new(Expr::Var("discount_pct".into())),
                        )),
                    )),
                    Box::new(Expr::Var("hundred".into())),
                )),
                Stmt::If(IfStmt {
                    cond: Pred::Cmp {
                        lhs: Expr::Var("result".into()),
                        op: CmpOp::Lt,
                        rhs: Expr::IntLit(0),
                    },
                    then_: vec![Stmt::Return(ReturnStmt {
                        values: vec![Expr::IntLit(0)],
                    })],
                    else_: vec![],
                }),
                Stmt::Return(ReturnStmt {
                    values: vec![Expr::Var("result".into())],
                }),
            ],
            il_version: IL_VERSION,
        }
    }

    /// TS transfer: safe_int rule, Int vars.
    fn transfer_ts() -> IlFunction {
        IlFunction {
            name: "transfer".into(),
            lang: Lang::TypeScript,
            int_rule: IntRule::SafeInt,
            div_rule: DivRule::Trunc,
            params: vec![iv("fromBalance"), iv("toBalance"), iv("amount")],
            returns: vec![iv("newFrom"), iv("newTo")],
            locals: vec![],
            body: vec![
                assign("newFrom", Expr::Sub(
                    Box::new(Expr::Var("fromBalance".into())),
                    Box::new(Expr::Var("amount".into())),
                )),
                assign("newTo", Expr::Add(
                    Box::new(Expr::Var("toBalance".into())),
                    Box::new(Expr::Var("amount".into())),
                )),
                ret2("newFrom", "newTo"),
            ],
            il_version: IL_VERSION,
        }
    }

    // ── Rule 2: lang ↔ int/div rule matrix ─────────────────────────────

    #[test]
    fn t02_reject_python_with_wrap_rule() {
        let mut f = transfer_py();
        f.int_rule = IntRule::Wrap;
        let errs = validate(&f).unwrap_err();
        assert!(errs.iter().any(|e| e.message.contains("requires int_rule")));
    }

    #[test]
    fn t02_accept_python_with_bigint_floor() {
        assert!(validate(&transfer_py()).is_ok());
    }

    #[test]
    fn t02_reject_ts_with_wrap_rule() {
        let mut f = transfer_ts();
        f.int_rule = IntRule::Wrap;
        let errs = validate(&f).unwrap_err();
        assert!(errs.iter().any(|e| e.message.contains("SafeInt")
                             || errs.iter().any(|e2| e2.message.contains("Wrap"))));
    }

    #[test]
    fn t02_accept_ts_with_safe_int() {
        assert!(validate(&transfer_ts()).is_ok());
    }

    #[test]
    fn t02_reject_go_with_floor_div() {
        let mut f = transfer_go();
        f.div_rule = DivRule::Floor;
        let errs = validate(&f).unwrap_err();
        assert!(errs.iter().any(|e| e.message.contains("requires div_rule")));
    }

    #[test]
    fn t02_accept_go_with_wrap_trunc() {
        assert!(validate(&transfer_go()).is_ok());
    }

    // ── Rule 3: C width on int_rule and matching WInt ──────────────────

    #[test]
    fn t03_reject_c_checked_c_missing_width() {
        // Emulate by giving Java-like wrap rule to a C function.
        let mut f = transfer_c();
        f.int_rule = IntRule::CheckedC { width: 48 };
        let errs = validate(&f).unwrap_err();
        assert!(errs.iter().any(|e| e.message.contains("8/16/32/64")));
    }

    #[test]
    fn t03_accept_c_checked_c_width_32() {
        assert!(validate(&transfer_c()).is_ok());
    }

    #[test]
    fn t03_reject_c_wint_width_mismatch() {
        let mut f = transfer_c();
        f.returns = vec![wv("new_from", 64)]; // rule width 32
        let errs = validate(&f).unwrap_err();
        assert!(errs.iter().any(|e| e.message.contains("rule width")));
    }

    #[test]
    fn t03_reject_c_intmin_div_minus_one_without_guard() {
        let mut f = transfer_c();
        f.body = vec![
            assign("new_from", Expr::Div(
                Box::new(Expr::Var("from_balance".into())),
                Box::new(Expr::IntLit(-1)),
            )),
            Stmt::Return(ReturnStmt {
                values: vec![Expr::Var("new_from".into())],
            }),
        ];
        let errs = validate(&f).unwrap_err();
        assert!(errs.iter().any(|e| e.message.contains("INT_MIN")));
    }

    #[test]
    fn t03_accept_c_intmin_div_minus_one_with_guard() {
        let mut f = transfer_c();
        f.body = vec![
            check_intmin_ne("from_balance", 32),
            assign("new_from", Expr::Div(
                Box::new(Expr::Var("from_balance".into())),
                Box::new(Expr::IntLit(-1)),
            )),
            Stmt::Return(ReturnStmt {
                values: vec![Expr::Var("new_from".into())],
            }),
        ];
        assert!(validate(&f).is_ok());
    }

    // ── Rule 4: div-by-zero guards per language; TS div rejection ──────

    #[test]
    fn t04_reject_python_div_without_check() {
        let mut f = transfer_py();
        f.body = vec![
            assign("new_from", Expr::Div(
                Box::new(Expr::Var("from_balance".into())),
                Box::new(Expr::Var("amount".into())),
            )),
            ret2("new_from", "new_to"),
        ];
        let errs = validate(&f).unwrap_err();
        assert!(errs.iter().any(|e| e.message.contains("divisor is not guarded")));
    }

    #[test]
    fn t04_accept_python_div_with_check() {
        let mut f = apply_discount_py();
        assert!(validate(&f).is_ok());
    }

    #[test]
    fn t04_reject_mod_without_check() {
        let mut f = transfer_py();
        f.body = vec![
            assign("new_from", Expr::Mod(
                Box::new(Expr::Var("from_balance".into())),
                Box::new(Expr::Var("amount".into())),
            )),
            ret2("new_from", "new_to"),
        ];
        let errs = validate(&f).unwrap_err();
        assert!(errs.iter().any(|e| e.message.contains("divisor is not guarded")));
    }

    #[test]
    fn t04_reject_ts_div_always() {
        let mut f = transfer_ts();
        f.body = vec![
            assign("newFrom", Expr::Div(
                Box::new(Expr::Var("fromBalance".into())),
                Box::new(Expr::IntLit(2)),
            )),
            ret2("newFrom", "newTo"),
        ];
        let errs = validate(&f).unwrap_err();
        assert!(errs.iter().any(|e| e.message.contains("Div/Mod is not supported for TypeScript")));
    }

    #[test]
    fn t04_accept_go_div_with_check() {
        let mut f = transfer_go();
        f.body = vec![
            Stmt::Check(CheckStmt {
                pred: Pred::Cmp {
                    lhs: Expr::Var("amount".into()),
                    op: CmpOp::Ne,
                    rhs: Expr::IntLit(0),
                },
                label: "div_by_zero".into(),
            }),
            assign("newFrom", Expr::Div(
                Box::new(Expr::Var("fromBalance".into())),
                Box::new(Expr::Var("amount".into())),
            )),
            assign("newTo", Expr::Var("fromBalance".into())),
            ret2("newFrom", "newTo"),
        ];
        assert!(validate(&f).is_ok());
    }

    // ── Rule 5: parameters read-only ──────────────────────────────────

    #[test]
    fn t05_reject_param_assignment() {
        let mut f = transfer_py();
        f.body.insert(0, assign("amount", Expr::IntLit(0)));
        let errs = validate(&f).unwrap_err();
        assert!(errs.iter().any(|e| e.message.contains("read-only")));
    }

    #[test]
    fn t05_accept_local_assignment() {
        let mut f = apply_discount_py();
        assert!(validate(&f).is_ok()); // assigns locals + return slot only
    }

    // ── Rule 6: every path terminates ──────────────────────────────────

    #[test]
    fn t06_reject_missing_return_path() {
        let mut f = transfer_py();
        f.body = vec![
            assign("new_from", Expr::IntLit(0)),
        ];
        let errs = validate(&f).unwrap_err();
        assert!(errs.iter().any(|e| e.message.contains("path ends")));
    }

    #[test]
    fn t06_reject_if_one_branch_missing_return() {
        let mut f = transfer_py();
        f.body = vec![
            Stmt::If(IfStmt {
                cond: Pred::Cmp {
                    lhs: Expr::Var("amount".into()),
                    op: CmpOp::Gt,
                    rhs: Expr::IntLit(0),
                },
                then_: vec![ret2("new_from", "new_to")],
                else_: vec![assign("new_to", Expr::IntLit(0))],
            }),
        ];
        let errs = validate(&f).unwrap_err();
        assert!(errs.iter().any(|e| e.message.contains("path ends")));
    }

    #[test]
    fn t06_accept_if_both_branches_return() {
        let mut f = transfer_py();
        f.body = vec![
            Stmt::If(IfStmt {
                cond: Pred::Cmp {
                    lhs: Expr::Var("amount".into()),
                    op: CmpOp::Gt,
                    rhs: Expr::IntLit(0),
                },
                then_: vec![ret2("new_from", "new_to")],
                else_: vec![Stmt::Return(ReturnStmt {
                    values: vec![
                        Expr::Var("from_balance".into()),
                        Expr::Var("to_balance".into()),
                    ],
                })],
            }),
        ];
        assert!(validate(&f).is_ok());
    }

    #[test]
    fn t06_accept_unsupported_only() {
        let mut f = transfer_py();
        f.body = vec![Stmt::Unsupported(UnsupportedStmt {
            reason: "while-loop".into(),
        })];
        assert!(validate(&f).is_ok());
    }

    // ── Rule 7: all references declared ────────────────────────────────

    #[test]
    fn t07_reject_rhs_undeclared_var() {
        let mut f = transfer_py();
        f.body = vec![
            assign("new_from", Expr::Var("ghost".into())),
            ret2("new_from", "new_to"),
        ];
        let errs = validate(&f).unwrap_err();
        assert!(errs.iter().any(|e| e.message.contains("undeclared variable")));
    }

    #[test]
    fn t07_accept_rhs_declared_var() {
        assert!(validate(&transfer_py()).is_ok());
    }

    #[test]
    fn t07_reject_if_cond_undeclared_var() {
        let mut f = transfer_py();
        f.body = vec![
            Stmt::If(IfStmt {
                cond: Pred::Cmp {
                    lhs: Expr::Var("ghost".into()),
                    op: CmpOp::Gt,
                    rhs: Expr::IntLit(0),
                },
                then_: vec![ret2("new_from", "new_to")],
                else_: vec![ret2("new_from", "new_to")],
            }),
        ];
        let errs = validate(&f).unwrap_err();
        assert!(errs.iter().any(|e| e.message.contains("undeclared variable")));
    }

    #[test]
    fn t07_reject_check_pred_undeclared_var() {
        let mut f = transfer_py();
        let last = f.body.pop().unwrap();
        f.body.push(Stmt::Check(CheckStmt {
            pred: Pred::Cmp {
                lhs: Expr::Var("ghost".into()),
                op: CmpOp::Ne,
                rhs: Expr::IntLit(0),
            },
            label: "x".into(),
        }));
        f.body.push(last);
        let errs = validate(&f).unwrap_err();
        assert!(errs.iter().any(|e| e.message.contains("undeclared variable")));
    }

    #[test]
    fn t07_reject_loop_start_undeclared_var() {
        let mut f = transfer_py();
        f.body = vec![
            Stmt::Loop(LoopStmt {
                var: "i".into(),
                start: Expr::Var("ghost".into()),
                end: Expr::IntLit(3),
                inclusive: false,
                body: vec![],
            }),
            ret2("new_from", "new_to"),
        ];
        let errs = validate(&f).unwrap_err();
        assert!(errs.iter().any(|e| e.message.contains("undeclared variable")));
    }

    #[test]
    fn t07_accept_loop_start_declared_var() {
        let mut f = transfer_py();
        f.body = vec![
            Stmt::Loop(LoopStmt {
                var: "i".into(),
                start: Expr::Var("amount".into()),
                end: Expr::IntLit(3),
                inclusive: false,
                body: vec![],
            }),
            ret2("new_from", "new_to"),
        ];
        assert!(validate(&f).is_ok());
    }

    // ── Rule 8: loop var not assigned in body, not referenced after ────

    #[test]
    fn t08_reject_loop_var_assigned_in_body() {
        let mut f = transfer_py();
        f.body = vec![
            loop0("i", vec![assign("i", Expr::IntLit(0))]),
            ret2("new_from", "new_to"),
        ];
        let errs = validate(&f).unwrap_err();
        assert!(errs.iter().any(|e| e.message.contains("loop variable") && e.message.contains("assigned")));
    }

    #[test]
    fn t08_accept_loop_body_no_loop_var_assign() {
        let mut f = transfer_py();
        f.locals.push(iv("s"));
        f.body = vec![
            assign("s", Expr::IntLit(0)),
            loop0("i", vec![assign("s", Expr::Var("s".into()))]),
            Stmt::Return(ReturnStmt {
                values: vec![Expr::Var("s".into()), Expr::Var("to_balance".into())],
            }),
        ];
        // body: locals/returns assignable; loop var untouched — accepted.
        assert!(validate(&f).is_ok());
    }

    #[test]
    fn t08_reject_loop_var_referenced_after_loop() {
        let mut f = transfer_py();
        f.body = vec![
            loop0("i", vec![]),
            Stmt::Return(ReturnStmt {
                values: vec![Expr::Var("i".into()), Expr::Var("to_balance".into())],
            }),
        ];
        let errs = validate(&f).unwrap_err();
        assert!(errs.iter().any(|e| e.message.contains("referenced after its loop")));
    }

    #[test]
    fn t08_accept_loop_var_unused_after_loop() {
        let mut f = transfer_py();
        f.body = vec![
            loop0("i", vec![]),
            ret2("new_from", "new_to"),
        ];
        assert!(validate(&f).is_ok());
    }

    // ── Rule 9: nested loops (including inside If branches) ────────────

    #[test]
    fn t09_reject_nested_loop_direct() {
        let mut f = transfer_py();
        f.body = vec![
            loop0("i", vec![loop0("j", vec![])]),
            ret2("new_from", "new_to"),
        ];
        let errs = validate(&f).unwrap_err();
        assert!(errs.iter().any(|e| e.message.contains("nested Loop")));
    }

    #[test]
    fn t09_reject_nested_loop_inside_if_branch() {
        let mut f = transfer_py();
        f.body = vec![
            Stmt::If(IfStmt {
                cond: Pred::Cmp {
                    lhs: Expr::Var("amount".into()),
                    op: CmpOp::Gt,
                    rhs: Expr::IntLit(0),
                },
                then_: vec![loop0("i", vec![])] as Vec<Stmt>,
                else_: vec![ret2("new_from", "new_to")],
            }),
            ret2("new_from", "new_to"),
        ];
        // The If's then-branch contains a Loop at top level of a sequence —
        // that is a loop nested under the enclosing sequence's If; the
        // nested-loop rule concerns Loop directly inside another Loop body
        // (incl. its If branches). This fixture targets that: loop containing
        // an If whose branch holds another loop.
        let mut g = transfer_py();
        g.body = vec![
            Stmt::Loop(LoopStmt {
                var: "i".into(),
                start: Expr::IntLit(0),
                end: Expr::IntLit(3),
                inclusive: false,
                body: vec![Stmt::If(IfStmt {
                    cond: Pred::Cmp {
                        lhs: Expr::Var("amount".into()),
                        op: CmpOp::Gt,
                        rhs: Expr::IntLit(0),
                    },
                    then_: vec![loop0("j", vec![])],
                    else_: vec![],
                })],
            }),
            ret2("new_from", "new_to"),
        ];
        let errs = validate(&g).unwrap_err();
        assert!(errs.iter().any(|e| e.message.contains("nested Loop")));
    }

    #[test]
    fn t09_accept_loop_with_if_but_no_inner_loop() {
        let mut f = transfer_py();
        f.body = vec![
            Stmt::Loop(LoopStmt {
                var: "i".into(),
                start: Expr::IntLit(0),
                end: Expr::IntLit(3),
                inclusive: false,
                body: vec![Stmt::If(IfStmt {
                    cond: Pred::Cmp {
                        lhs: Expr::Var("amount".into()),
                        op: CmpOp::Gt,
                        rhs: Expr::IntLit(0),
                    },
                    then_: vec![assign("new_from", Expr::Var("amount".into()))],
                    else_: vec![],
                })],
            }),
            ret2("new_from", "new_to"),
        ];
        assert!(validate(&f).is_ok());
    }

    // ── Rule 10: Int/WInt ↔ rule consistency ──────────────────────────

    #[test]
    fn t10_reject_int_var_under_wrap() {
        let mut f = transfer_go();
        f.locals.push(iv("tmp")); // Int under wrap rule
        let errs = validate(&f).unwrap_err();
        assert!(errs.iter().any(|e| e.message.contains("Int type is forbidden")));
    }

    #[test]
    fn t10_accept_wint_under_wrap() {
        let mut f = transfer_go();
        f.locals.push(wv("tmp", 64));
        assert!(validate(&f).is_ok());
    }

    #[test]
    fn t10_reject_wint_var_under_bigint() {
        let mut f = transfer_py();
        f.locals.push(wv("tmp", 64));
        let errs = validate(&f).unwrap_err();
        assert!(errs.iter().any(|e| e.message.contains("WInt type is forbidden")));
    }

    #[test]
    fn t10_reject_bad_wint_width() {
        let mut f = transfer_go();
        f.locals.push(wv("tmp", 48));
        let errs = validate(&f).unwrap_err();
        assert!(errs.iter().any(|e| e.message.contains("8/16/32/64")));
    }

    // ── Rule 11: nothing after a terminating statement ─────────────────

    #[test]
    fn t11_reject_statement_after_return() {
        let mut f = transfer_py();
        let ret = ret2("new_from", "new_to");
        f.body = vec![
            assign("new_from", Expr::IntLit(0)),
            ret,
            assign("new_to", Expr::IntLit(0)),
        ];
        let errs = validate(&f).unwrap_err();
        assert!(errs.iter().any(|e| e.message.contains("after a terminating")));
    }

    #[test]
    fn t11_accept_return_last() {
        assert!(validate(&transfer_py()).is_ok());
    }

    // ── Forbidden nodes: IntDiv / PrimedVar / FloatLit ─────────────────

    #[test]
    fn t12_reject_intdiv_node_in_body() {
        let mut f = transfer_py();
        f.body = vec![
            assign("new_from", Expr::IntDiv(
                Box::new(Expr::Var("from_balance".into())),
                Box::new(Expr::IntLit(2)),
            )),
            ret2("new_from", "new_to"),
        ];
        let errs = validate(&f).unwrap_err();
        assert!(errs.iter().any(|e| e.message.contains("IntDiv")));
    }

    #[test]
    fn t12_reject_primedvar_in_body() {
        let mut f = transfer_py();
        f.body = vec![
            assign("new_from", Expr::PrimedVar("new_from".into())),
            ret2("new_from", "new_to"),
        ];
        let errs = validate(&f).unwrap_err();
        assert!(errs.iter().any(|e| e.message.contains("PrimedVar")));
    }

    #[test]
    fn t12_reject_floatlit_in_body() {
        let mut f = transfer_py();
        f.body = vec![
            assign("new_from", Expr::FloatLit(0.5)),
            ret2("new_from", "new_to"),
        ];
        let errs = validate(&f).unwrap_err();
        assert!(errs.iter().any(|e| e.message.contains("FloatLit")));
    }

    #[test]
    fn t12_accept_div_with_guard_no_intdiv() {
        assert!(validate(&apply_discount_py()).is_ok());
    }

    // ── Structural basics retained from the first submission ───────────

    #[test]
    fn t13_reject_empty_returns() {
        let mut f = transfer_py();
        f.returns = vec![];
        let errs = validate(&f).unwrap_err();
        assert!(errs.iter().any(|e| e.message.contains("return slot")));
    }

    #[test]
    fn t13_reject_duplicate_variable_name() {
        let mut f = transfer_py();
        f.locals.push(iv("amount"));
        let errs = validate(&f).unwrap_err();
        assert!(errs.iter().any(|e| e.message.contains("duplicate")));
    }

    #[test]
    fn t13_reject_return_arity_mismatch() {
        let mut f = transfer_py();
        f.body = vec![Stmt::Return(ReturnStmt {
            values: vec![Expr::IntLit(0)],
        })];
        let errs = validate(&f).unwrap_err();
        assert!(errs.iter().any(|e| e.message.contains("return slot")));
    }

    #[test]
    fn t13_reject_assign_undeclared_lhs() {
        let mut f = transfer_py();
        f.body = vec![
            assign("ghost", Expr::IntLit(0)),
            ret2("new_from", "new_to"),
        ];
        let errs = validate(&f).unwrap_err();
        assert!(errs.iter().any(|e| e.message.contains("undeclared variable")));
    }

    #[test]
    fn t13_reject_bad_il_version() {
        let mut f = transfer_py();
        f.il_version = 2;
        let errs = validate(&f).unwrap_err();
        assert!(errs.iter().any(|e| e.message.contains("IL_VERSION")));
    }

    #[test]
    fn t13_reject_loop_var_shadows_declared() {
        let mut f = transfer_py();
        f.body = vec![
            loop0("amount", vec![]),
            ret2("new_from", "new_to"),
        ];
        let errs = validate(&f).unwrap_err();
        assert!(errs.iter().any(|e| e.message.contains("shadows")));
    }

    #[test]
    fn t13_reject_return_inside_loop_body() {
        let mut f = transfer_py();
        f.body = vec![
            loop0("i", vec![ret2("new_from", "new_to")]),
            ret2("new_from", "new_to"),
        ];
        let errs = validate(&f).unwrap_err();
        assert!(errs.iter().any(|e| e.message.contains("Return inside a loop body")));
    }

    #[test]
    fn t13_accept_check_node_ok() {
        let mut f = transfer_py();
        let last = f.body.pop().unwrap();
        f.body.push(Stmt::Check(CheckStmt {
            pred: Pred::Cmp {
                lhs: Expr::Var("amount".into()),
                op: CmpOp::Ne,
                rhs: Expr::IntLit(0),
            },
            label: "assert".into(),
        }));
        f.body.push(last);
        assert!(validate(&f).is_ok());
    }

    // ── Guard path-sensitivity (audit rev2 item 1) ─────────────────────

    fn if_amount_gt(then_: Vec<Stmt>, else_: Vec<Stmt>) -> Stmt {
        Stmt::If(IfStmt {
            cond: Pred::Cmp {
                lhs: Expr::Var("amount".into()),
                op: CmpOp::Gt,
                rhs: Expr::IntLit(0),
            },
            then_,
            else_,
        })
    }
    fn div_from_by_amount() -> Expr {
        Expr::Div(
            Box::new(Expr::Var("from_balance".into())),
            Box::new(Expr::Var("amount".into())),
        )
    }
    fn check_and_amount_ne_zero() -> Stmt {
        Stmt::Check(CheckStmt {
            pred: Pred::And(vec![
                Pred::Cmp {
                    lhs: Expr::Var("amount".into()),
                    op: CmpOp::Ne,
                    rhs: Expr::IntLit(0),
                },
                Pred::Cmp {
                    lhs: Expr::Var("amount".into()),
                    op: CmpOp::Gt,
                    rhs: Expr::IntLit(-1),
                },
            ]),
            label: "and_guard".into(),
        })
    }
    fn check_or_amount_ne_zero() -> Stmt {
        Stmt::Check(CheckStmt {
            pred: Pred::Or(vec![
                Pred::Cmp {
                    lhs: Expr::Var("amount".into()),
                    op: CmpOp::Ne,
                    rhs: Expr::IntLit(0),
                },
                Pred::Cmp {
                    lhs: Expr::Var("amount".into()),
                    op: CmpOp::Gt,
                    rhs: Expr::IntLit(-1),
                },
            ]),
            label: "or_guard".into(),
        })
    }

    #[test]
    fn t04_reject_guard_established_in_one_branch_only() {
        let mut f = transfer_py();
        f.body = vec![
            if_amount_gt(
                vec![check_div_ne("amount")],
                vec![assign("new_from", Expr::IntLit(0))],
            ),
            assign("new_from", div_from_by_amount()),
            assign("new_to", Expr::Var("to_balance".into())),
            ret2("new_from", "new_to"),
        ];
        let errs = validate(&f).unwrap_err();
        assert!(errs.iter().any(|e| e.message.contains("divisor is not guarded")));
    }

    #[test]
    fn t04_accept_guard_established_in_both_branches() {
        let mut f = transfer_py();
        f.body = vec![
            if_amount_gt(
                vec![check_div_ne("amount")],
                vec![check_div_ne("amount")],
            ),
            assign("new_from", div_from_by_amount()),
            assign("new_to", Expr::Var("to_balance".into())),
            ret2("new_from", "new_to"),
        ];
        assert!(validate(&f).is_ok());
    }

    #[test]
    fn t04_reject_guard_established_inside_loop_body() {
        let mut f = transfer_py();
        f.body = vec![
            loop0("i", vec![check_div_ne("amount")]),
            assign("new_from", div_from_by_amount()),
            assign("new_to", Expr::Var("to_balance".into())),
            ret2("new_from", "new_to"),
        ];
        let errs = validate(&f).unwrap_err();
        assert!(errs.iter().any(|e| e.message.contains("divisor is not guarded")));
    }

    #[test]
    fn t04_accept_guard_established_before_loop() {
        let mut f = transfer_py();
        f.body = vec![
            check_div_ne("amount"),
            loop0("i", vec![]),
            assign("new_from", div_from_by_amount()),
            assign("new_to", Expr::Var("to_balance".into())),
            ret2("new_from", "new_to"),
        ];
        assert!(validate(&f).is_ok());
    }

    // ── Guard conjunct shape (audit rev2 item 2) ───────────────────────

    #[test]
    fn t04_reject_guard_inside_or_disjunct() {
        let mut f = transfer_py();
        f.body = vec![
            check_or_amount_ne_zero(),
            assign("new_from", div_from_by_amount()),
            assign("new_to", Expr::Var("to_balance".into())),
            ret2("new_from", "new_to"),
        ];
        let errs = validate(&f).unwrap_err();
        assert!(errs.iter().any(|e| e.message.contains("divisor is not guarded")));
    }

    #[test]
    fn t04_accept_guard_inside_and_conjunct() {
        let mut f = transfer_py();
        f.body = vec![
            check_and_amount_ne_zero(),
            assign("new_from", div_from_by_amount()),
            assign("new_to", Expr::Var("to_balance".into())),
            ret2("new_from", "new_to"),
        ];
        assert!(validate(&f).is_ok());
    }

    // ── Div/Mod inside If.cond / Check.pred / Loop bounds (item 3) ─────

    #[test]
    fn t04_reject_div_inside_if_cond_unguarded() {
        let mut f = transfer_py();
        f.body = vec![
            Stmt::If(IfStmt {
                cond: Pred::Cmp {
                    lhs: div_from_by_amount(),
                    op: CmpOp::Gt,
                    rhs: Expr::IntLit(0),
                },
                then_: vec![ret2("new_from", "new_to")],
                else_: vec![ret2("new_from", "new_to")],
            }),
        ];
        let errs = validate(&f).unwrap_err();
        assert!(errs.iter().any(|e| e.message.contains("divisor is not guarded")));
    }

    #[test]
    fn t04_accept_div_inside_if_cond_with_prior_guard() {
        let mut f = transfer_py();
        f.body = vec![
            check_div_ne("amount"),
            Stmt::If(IfStmt {
                cond: Pred::Cmp {
                    lhs: div_from_by_amount(),
                    op: CmpOp::Gt,
                    rhs: Expr::IntLit(0),
                },
                then_: vec![ret2("new_from", "new_to")],
                else_: vec![ret2("new_from", "new_to")],
            }),
        ];
        assert!(validate(&f).is_ok());
    }

    #[test]
    fn t04_reject_div_inside_check_pred_unguarded() {
        let mut f = transfer_py();
        let last = f.body.pop().unwrap();
        f.body.push(Stmt::Check(CheckStmt {
            pred: Pred::Cmp {
                lhs: div_from_by_amount(),
                op: CmpOp::Ne,
                rhs: Expr::IntLit(0),
            },
            label: "div_nonzero".into(),
        }));
        f.body.push(last);
        let errs = validate(&f).unwrap_err();
        assert!(errs.iter().any(|e| e.message.contains("divisor is not guarded")));
    }

    #[test]
    fn t04_accept_div_inside_check_pred_with_prior_guard() {
        let mut f = transfer_py();
        let last = f.body.pop().unwrap();
        f.body.push(check_div_ne("amount"));
        f.body.push(Stmt::Check(CheckStmt {
            pred: Pred::Cmp {
                lhs: div_from_by_amount(),
                op: CmpOp::Ne,
                rhs: Expr::IntLit(0),
            },
            label: "div_nonzero".into(),
        }));
        f.body.push(last);
        assert!(validate(&f).is_ok());
    }

    #[test]
    fn t04_reject_div_inside_loop_end_unguarded() {
        let mut f = transfer_py();
        f.body = vec![
            Stmt::Loop(LoopStmt {
                var: "i".into(),
                start: Expr::IntLit(0),
                end: div_from_by_amount(),
                inclusive: false,
                body: vec![],
            }),
            ret2("new_from", "new_to"),
        ];
        let errs = validate(&f).unwrap_err();
        assert!(errs.iter().any(|e| e.message.contains("divisor is not guarded")));
    }

    #[test]
    fn t04_accept_div_inside_loop_end_with_prior_guard() {
        let mut f = transfer_py();
        f.body = vec![
            check_div_ne("amount"),
            Stmt::Loop(LoopStmt {
                var: "i".into(),
                start: Expr::IntLit(0),
                end: div_from_by_amount(),
                inclusive: false,
                body: vec![],
            }),
            ret2("new_from", "new_to"),
        ];
        assert!(validate(&f).is_ok());
    }

    // ── INT_MIN guard path rules (audit rev2 item 4) ──────────────────

    #[test]
    fn t03_reject_intmin_guard_one_branch_only() {
        let mut f = transfer_c();
        f.body = vec![
            Stmt::If(IfStmt {
                cond: Pred::Cmp {
                    lhs: Expr::Var("amount".into()),
                    op: CmpOp::Gt,
                    rhs: Expr::IntLit(0),
                },
                then_: vec![check_intmin_ne("from_balance", 32)],
                else_: vec![assign("new_from", Expr::IntLit(0))],
            }),
            assign("new_from", Expr::Div(
                Box::new(Expr::Var("from_balance".into())),
                Box::new(Expr::IntLit(-1)),
            )),
            Stmt::Return(ReturnStmt {
                values: vec![Expr::Var("new_from".into())],
            }),
        ];
        let errs = validate(&f).unwrap_err();
        assert!(errs.iter().any(|e| e.message.contains("INT_MIN")));
    }

    #[test]
    fn t03_accept_intmin_guard_both_branches() {
        let mut f = transfer_c();
        f.body = vec![
            Stmt::If(IfStmt {
                cond: Pred::Cmp {
                    lhs: Expr::Var("amount".into()),
                    op: CmpOp::Gt,
                    rhs: Expr::IntLit(0),
                },
                then_: vec![check_intmin_ne("from_balance", 32)],
                else_: vec![check_intmin_ne("from_balance", 32)],
            }),
            assign("new_from", Expr::Div(
                Box::new(Expr::Var("from_balance".into())),
                Box::new(Expr::IntLit(-1)),
            )),
            Stmt::Return(ReturnStmt {
                values: vec![Expr::Var("new_from".into())],
            }),
        ];
        assert!(validate(&f).is_ok());
    }

    // ── safe_int literal range (audit rev2 item 6) ─────────────────────

    #[test]
    fn t10_reject_ts_literal_above_2_pow_53_minus_1() {
        let mut f = transfer_ts();
        f.body = vec![
            assign("newFrom", Expr::IntLit(9_007_199_254_740_992)), // 2^53
            assign("newTo", Expr::Var("toBalance".into())),
            ret2("newFrom", "newTo"),
        ];
        let errs = validate(&f).unwrap_err();
        assert!(errs.iter().any(|e| e.message.contains("exceeds safe_int range")));
    }

    #[test]
    fn t10_accept_ts_literal_at_2_pow_53_minus_1() {
        let mut f = transfer_ts();
        f.body = vec![
            assign("newFrom", Expr::IntLit(9_007_199_254_740_991)), // 2^53−1
            assign("newTo", Expr::Var("toBalance".into())),
            ret2("newFrom", "newTo"),
        ];
        assert!(validate(&f).is_ok());
    }

    // ── Guard invalidation on assignment (audit rev3 item 1) ──────────

    #[test]
    fn t04_reject_guard_invalidated_by_assign_to_zero() {
        // Check(amount != 0) then amount = 0 then Div by amount → guard gone
        let mut f = transfer_py();
        f.body = vec![
            check_div_ne("amount"),
            assign("amount", Expr::IntLit(0)),  // param read-only but test needs
            // actually amount is a param so we use a local to show the pattern
        ];
        // amount is a param so we can't assign it; use a local divisor instead
        let mut f = transfer_py();
        f.locals.push(iv("divisor"));
        f.body = vec![
            Stmt::Check(CheckStmt {
                pred: Pred::Cmp {
                    lhs: Expr::Var("divisor".into()),
                    op: CmpOp::Ne,
                    rhs: Expr::IntLit(0),
                },
                label: "div_guard".into(),
            }),
            assign("divisor", Expr::IntLit(0)),
            assign("new_from", Expr::Div(
                Box::new(Expr::Var("from_balance".into())),
                Box::new(Expr::Var("divisor".into())),
            )),
            ret2("new_from", "new_to"),
        ];
        let errs = validate(&f).unwrap_err();
        assert!(errs.iter().any(|e| e.message.contains("divisor is not guarded")));
    }

    #[test]
    fn t04_reject_guard_invalidated_by_assign_to_another_var() {
        // Check(x != 0) then x = y then Div by x → guard gone
        let mut f = transfer_py();
        f.locals.push(iv("x"));
        f.body = vec![
            Stmt::Check(CheckStmt {
                pred: Pred::Cmp {
                    lhs: Expr::Var("x".into()),
                    op: CmpOp::Ne,
                    rhs: Expr::IntLit(0),
                },
                label: "div_guard".into(),
            }),
            assign("x", Expr::Var("from_balance".into())),
            assign("new_from", Expr::Div(
                Box::new(Expr::Var("from_balance".into())),
                Box::new(Expr::Var("x".into())),
            )),
            ret2("new_from", "new_to"),
        ];
        let errs = validate(&f).unwrap_err();
        assert!(errs.iter().any(|e| e.message.contains("divisor is not guarded")));
    }

    #[test]
    fn t04_reject_guard_expr_mentions_assigned_var() {
        // Guard expr is (x + y) != 0; we assign x; guard must be dropped
        let mut f = transfer_py();
        f.locals.push(iv("x"));
        f.locals.push(iv("denom"));
        let denom_expr = Expr::Add(
            Box::new(Expr::Var("x".into())),
            Box::new(Expr::Var("amount".into())),
        );
        f.body = vec![
            Stmt::Check(CheckStmt {
                pred: Pred::Cmp {
                    lhs: denom_expr.clone(),
                    op: CmpOp::Ne,
                    rhs: Expr::IntLit(0),
                },
                label: "div_guard".into(),
            }),
            assign("x", Expr::IntLit(1)),
            assign("denom", denom_expr.clone()),
            assign("new_from", Expr::Div(
                Box::new(Expr::Var("from_balance".into())),
                Box::new(denom_expr),
            )),
            ret2("new_from", "new_to"),
        ];
        let errs = validate(&f).unwrap_err();
        assert!(errs.iter().any(|e| e.message.contains("divisor is not guarded")));
    }

    #[test]
    fn t03_reject_c_intmin_guard_invalidated_by_assign() {
        // C: Check(d != INT_MIN) then d = other_val then d / -1 → guard gone
        let mut f = transfer_c();
        f.locals.push(wv("d", 32));
        f.body = vec![
            check_intmin_ne("d", 32),
            assign("d", Expr::Var("from_balance".into())),
            assign("new_from", Expr::Div(
                Box::new(Expr::Var("d".into())),
                Box::new(Expr::IntLit(-1)),
            )),
            Stmt::Return(ReturnStmt {
                values: vec![Expr::Var("new_from".into())],
            }),
        ];
        let errs = validate(&f).unwrap_err();
        assert!(errs.iter().any(|e| e.message.contains("INT_MIN")));
    }

    #[test]
    fn t04_accept_recheck_after_reassign() {
        // Reassign divisor, then re-Check it, then divide — guard valid again
        let mut f = transfer_py();
        f.locals.push(iv("x"));
        f.body = vec![
            Stmt::Check(CheckStmt {
                pred: Pred::Cmp {
                    lhs: Expr::Var("x".into()),
                    op: CmpOp::Ne,
                    rhs: Expr::IntLit(0),
                },
                label: "first_guard".into(),
            }),
            assign("x", Expr::Var("amount".into())),
            // guard is now gone — re-establish it
            Stmt::Check(CheckStmt {
                pred: Pred::Cmp {
                    lhs: Expr::Var("x".into()),
                    op: CmpOp::Ne,
                    rhs: Expr::IntLit(0),
                },
                label: "second_guard".into(),
            }),
            assign("new_from", Expr::Div(
                Box::new(Expr::Var("from_balance".into())),
                Box::new(Expr::Var("x".into())),
            )),
            ret2("new_from", "new_to"),
        ];
        assert!(validate(&f).is_ok());
    }

    // ── BigLit must parse as integer (audit rev3 item 2) ──────────────

    #[test]
    fn t12_reject_biglit_non_integer_string() {
        let mut f = transfer_py();
        f.body = vec![
            assign("new_from", Expr::BigLit("not_a_number".into())),
            ret2("new_from", "new_to"),
        ];
        let errs = validate(&f).unwrap_err();
        assert!(errs.iter().any(|e| e.message.contains("not a valid decimal integer")));
    }

    // ── Loop invalidates pre-loop guards (audit rev4 item 1) ──────────

    fn guarded_div_py() -> IlFunction {
        // Python: Check(s != 0) before the loop, then loop, then Div by s
        let mut f = transfer_py();
        f.locals.push(iv("s"));
        f
    }

    #[test]
    fn t04_reject_guard_lost_when_loop_body_assigns_divisor() {
        // Check(s != 0) → loop assigns s → guard dropped → Div(x, s) rejected
        let mut f = guarded_div_py();
        f.body = vec![
            Stmt::Check(CheckStmt {
                pred: Pred::Cmp {
                    lhs: Expr::Var("s".into()),
                    op: CmpOp::Ne,
                    rhs: Expr::IntLit(0),
                },
                label: "div_guard".into(),
            }),
            loop0("i", vec![
                assign("s", Expr::Var("amount".into())),
            ]),
            assign("new_from", Expr::Div(
                Box::new(Expr::Var("from_balance".into())),
                Box::new(Expr::Var("s".into())),
            )),
            ret2("new_from", "new_to"),
        ];
        let errs = validate(&f).unwrap_err();
        assert!(errs.iter().any(|e| e.message.contains("divisor is not guarded")));
    }

    #[test]
    fn t04_reject_guard_lost_when_loop_if_branch_assigns_divisor() {
        // Guard before loop; If branch inside loop assigns s → guard dropped
        let mut f = guarded_div_py();
        f.body = vec![
            Stmt::Check(CheckStmt {
                pred: Pred::Cmp {
                    lhs: Expr::Var("s".into()),
                    op: CmpOp::Ne,
                    rhs: Expr::IntLit(0),
                },
                label: "div_guard".into(),
            }),
            loop0("i", vec![
                if_amount_gt(
                    vec![assign("s", Expr::IntLit(1))],
                    vec![],
                ),
            ]),
            assign("new_from", Expr::Div(
                Box::new(Expr::Var("from_balance".into())),
                Box::new(Expr::Var("s".into())),
            )),
            ret2("new_from", "new_to"),
        ];
        let errs = validate(&f).unwrap_err();
        assert!(errs.iter().any(|e| e.message.contains("divisor is not guarded")));
    }

    #[test]
    fn t04_accept_recheck_after_loop_that_assigns_divisor() {
        // Guard before loop; loop assigns s; re-Check after loop → accepted
        let mut f = guarded_div_py();
        f.body = vec![
            Stmt::Check(CheckStmt {
                pred: Pred::Cmp {
                    lhs: Expr::Var("s".into()),
                    op: CmpOp::Ne,
                    rhs: Expr::IntLit(0),
                },
                label: "first_guard".into(),
            }),
            loop0("i", vec![
                assign("s", Expr::Var("amount".into())),
            ]),
            // re-establish guard after loop
            Stmt::Check(CheckStmt {
                pred: Pred::Cmp {
                    lhs: Expr::Var("s".into()),
                    op: CmpOp::Ne,
                    rhs: Expr::IntLit(0),
                },
                label: "second_guard".into(),
            }),
            assign("new_from", Expr::Div(
                Box::new(Expr::Var("from_balance".into())),
                Box::new(Expr::Var("s".into())),
            )),
            ret2("new_from", "new_to"),
        ];
        assert!(validate(&f).is_ok());
    }

    #[test]
    fn t03_reject_c_intmin_guard_lost_when_loop_assigns_dividend() {
        // C: INT_MIN guard before loop; loop reassigns dividend → guard dropped
        let mut f = transfer_c();
        f.locals.push(wv("d", 32));
        f.body = vec![
            check_intmin_ne("d", 32),
            loop0("i", vec![
                assign("d", Expr::Var("from_balance".into())),
            ]),
            assign("new_from", Expr::Div(
                Box::new(Expr::Var("d".into())),
                Box::new(Expr::IntLit(-1)),
            )),
            Stmt::Return(ReturnStmt {
                values: vec![Expr::Var("new_from".into())],
            }),
        ];
        let errs = validate(&f).unwrap_err();
        assert!(errs.iter().any(|e| e.message.contains("INT_MIN")));
    }

    // ── BigLit decimal validation and safe_int range (audit rev4 item 2) ─

    // 40-digit integer — valid under Python bigint
    const BIG40: &str = "12345678901234567890123456789012345678901";

    #[test]
    fn t12_accept_biglit_40digit_python() {
        let mut f = transfer_py();
        f.body = vec![
            assign("new_from", Expr::BigLit(BIG40.into())),
            ret2("new_from", "new_to"),
        ];
        assert!(validate(&f).is_ok());
    }

    #[test]
    fn t10_reject_biglit_40digit_safe_int() {
        // Same 40-digit value under TypeScript safe_int must be rejected
        let mut f = transfer_ts();
        f.body = vec![
            assign("newFrom", Expr::BigLit(BIG40.into())),
            assign("newTo", Expr::Var("toBalance".into())),
            ret2("newFrom", "newTo"),
        ];
        let errs = validate(&f).unwrap_err();
        assert!(errs.iter().any(|e| e.message.contains("exceeds safe_int range")));
    }

    // ── JSON round-trips still hold ───────────────────────────────────

    #[test]
    fn t14_roundtrip_all_fixtures() {
        for f in [transfer_py(), transfer_go(), transfer_c(),
                  transfer_ts(), apply_discount_py()] {
            let back = from_json(&to_json(&f).unwrap()).unwrap();
            assert_eq!(back.name, f.name);
            assert_eq!(back.lang, f.lang);
            assert_eq!(back.int_rule, f.int_rule);
            assert_eq!(back.div_rule, f.div_rule);
            assert!(validate(&back).is_ok(), "roundtrip failed for {}", f.name);
        }
    }

    #[test]
    fn t14_json_carries_il_version_and_rules() {
        let j = to_json(&transfer_ts()).unwrap();
        assert!(j.contains("il_version"));
        assert!(j.contains("safe_int"));
        assert!(j.contains("trunc"));
    }
}
