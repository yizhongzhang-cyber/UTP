//! UTP-IL — Unified Intermediate Language, v1
//!
//! Docs: docs/utp-il.md
//!
//! Five front-ends (Python, TypeScript, Go, Java, C) lower source functions
//! into this IL; the semantic layer (P1-2 interpreter, P1-4 VC generator)
//! works only against IL, never against any source language directly.

use serde::{Deserialize, Serialize};
use crate::ir::{Expr, Pred, Ty};

// ---------------------------------------------------------------------------
// Version constant
// ---------------------------------------------------------------------------

pub const IL_VERSION: u32 = 1;

// ---------------------------------------------------------------------------
// Integer arithmetic rules
// ---------------------------------------------------------------------------

/// Per-language integer arithmetic rule.
///
/// Records how the front-end's source language treats integer overflow
/// and must match the `lang` field (see `validate`).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum IntRule {
    /// Mathematical integers, unbounded — Python.
    Bigint,
    /// Two's-complement wrapping at a fixed bit width — Java / Go / TS.
    Wrap { width: u8 },
    /// Signed overflow generates an explicit `Check` node — C.
    CheckedC,
}

/// Per-language division / modulo rule.
///
/// Must match `lang` (python → Floor; others → Trunc).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum DivRule {
    /// Towards −∞; sign of remainder follows divisor — Python.
    Floor,
    /// Towards 0; sign of remainder follows dividend — Java/C/TS/Go.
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
    /// Single-name assignment: `lhs = rhs`.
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
    /// Loop variable name (must not appear in `params` or `locals`).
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
    /// Source language; determines default rule consistency checks.
    pub lang: Lang,
    /// Integer arithmetic rule; must be consistent with `lang`.
    pub int_rule: IntRule,
    /// Division / modulo rule; must be consistent with `lang`.
    pub div_rule: DivRule,
    /// Function parameters (pre-state observables).
    pub params: Vec<IlVar>,
    /// Return slots (post-state observables); named for alignment with spec.
    pub returns: Vec<IlVar>,
    /// Local variables (not visible to spec; type-checked by validator).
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

/// Validate an `IlFunction` against the rules in `docs/utp-il.md`.
///
/// Returns `Ok(())` if all checks pass, or a `Vec` of errors otherwise.
pub fn validate(func: &IlFunction) -> Result<(), Vec<ValidationError>> {
    let mut errors: Vec<ValidationError> = Vec::new();
    let root = "".to_string();

    // 1. il_version must equal IL_VERSION
    if func.il_version != IL_VERSION {
        errors.push(ValidationError {
            path: "il_version".into(),
            message: format!("expected IL_VERSION={}, got {}", IL_VERSION, func.il_version),
        });
    }

    // 2. int_rule / div_rule must match lang
    match &func.lang {
        Lang::Python => {
            if func.int_rule != IntRule::Bigint {
                errors.push(ValidationError {
                    path: "int_rule".into(),
                    message: "Python requires int_rule bigint".into(),
                });
            }
            if func.div_rule != DivRule::Floor {
                errors.push(ValidationError {
                    path: "div_rule".into(),
                    message: "Python requires div_rule floor".into(),
                });
            }
        }
        Lang::TypeScript | Lang::Go | Lang::Java => {
            match &func.int_rule {
                IntRule::Wrap { width } => {
                    if ![8u8, 16, 32, 64].contains(width) {
                        errors.push(ValidationError {
                            path: "int_rule.width".into(),
                            message: format!("WInt width must be 8/16/32/64, got {}", width),
                        });
                    }
                }
                _ => errors.push(ValidationError {
                    path: "int_rule".into(),
                    message: format!("{:?} requires int_rule wrap", func.lang),
                }),
            }
            if func.div_rule != DivRule::Trunc {
                errors.push(ValidationError {
                    path: "div_rule".into(),
                    message: format!("{:?} requires div_rule trunc", func.lang),
                });
            }
        }
        Lang::C => {
            if func.int_rule != IntRule::CheckedC {
                errors.push(ValidationError {
                    path: "int_rule".into(),
                    message: "C requires int_rule checked_c".into(),
                });
            }
            if func.div_rule != DivRule::Trunc {
                errors.push(ValidationError {
                    path: "div_rule".into(),
                    message: "C requires div_rule trunc".into(),
                });
            }
        }
    }

    // 3. returns must be non-empty
    if func.returns.is_empty() {
        errors.push(ValidationError {
            path: "returns".into(),
            message: "IL function must declare at least one return slot".into(),
        });
    }

    // 4. Variable names must be unique across params/returns/locals
    let mut seen_names: std::collections::HashSet<&str> = std::collections::HashSet::new();
    for v in func.params.iter().chain(func.returns.iter()).chain(func.locals.iter()) {
        if !seen_names.insert(v.name.as_str()) {
            errors.push(ValidationError {
                path: "variables".into(),
                message: format!("duplicate variable name '{}'", v.name),
            });
        }
    }

    // 5. WInt widths in variable types
    let all_vars = func.params.iter().chain(func.returns.iter()).chain(func.locals.iter());
    for v in all_vars {
        if let Ty::WInt { width } = &v.ty {
            if ![8u8, 16, 32, 64].contains(width) {
                errors.push(ValidationError {
                    path: format!("variable '{}'", v.name),
                    message: format!("WInt width must be 8/16/32/64, got {}", width),
                });
            }
        }
    }

    // 6. Structural checks on body
    let declared: std::collections::HashSet<&str> = func.params.iter()
        .chain(func.returns.iter())
        .chain(func.locals.iter())
        .map(|v| v.name.as_str())
        .collect();
    let n_returns = func.returns.len();

    // Track whether any path leads to a Return (simple structural check)
    let has_return = body_has_return(&func.body);
    if !has_return && !body_has_unsupported(&func.body) {
        errors.push(ValidationError {
            path: root.clone(),
            message: "function body has no reachable Return statement".into(),
        });
    }

    validate_stmts(&func.body, &declared, n_returns, &root, &mut errors);

    if errors.is_empty() { Ok(()) } else { Err(errors) }
}

fn body_has_return(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|s| match s {
        Stmt::Return(_) => true,
        Stmt::If(i) => body_has_return(&i.then_) || body_has_return(&i.else_),
        _ => false,
    })
}

fn body_has_unsupported(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|s| matches!(s, Stmt::Unsupported(_)))
}

fn validate_stmts(
    stmts: &[Stmt],
    declared: &std::collections::HashSet<&str>,
    n_returns: usize,
    path: &str,
    errors: &mut Vec<ValidationError>,
) {
    for (i, stmt) in stmts.iter().enumerate() {
        let here = format!("{}[{}]", path, i);
        match stmt {
            Stmt::Assign(a) => {
                if !declared.contains(a.lhs.as_str()) {
                    errors.push(ValidationError {
                        path: format!("{}.lhs", here),
                        message: format!("assignment to undeclared variable '{}'", a.lhs),
                    });
                }
            }
            Stmt::If(s) => {
                validate_stmts(&s.then_, declared, n_returns, &format!("{}.then", here), errors);
                validate_stmts(&s.else_, declared, n_returns, &format!("{}.else", here), errors);
            }
            Stmt::Loop(s) => {
                // Loop variable must not shadow a declared variable
                if declared.contains(s.var.as_str()) {
                    errors.push(ValidationError {
                        path: format!("{}.var", here),
                        message: format!("loop variable '{}' shadows declared variable", s.var),
                    });
                }
                // No nested loops
                for (j, body_stmt) in s.body.iter().enumerate() {
                    if matches!(body_stmt, Stmt::Loop(_)) {
                        errors.push(ValidationError {
                            path: format!("{}.body[{}]", here, j),
                            message: "nested Loop is not supported in IL v1 (stage-0 constraint)".into(),
                        });
                    }
                }
                // Build extended set for body validation
                let mut inner: std::collections::HashSet<&str> = declared.clone();
                inner.insert(s.var.as_str());
                validate_stmts(&s.body, &inner, n_returns, &format!("{}.body", here), errors);
            }
            Stmt::Check(_) => {}
            Stmt::Return(r) => {
                if r.values.len() != n_returns {
                    errors.push(ValidationError {
                        path: format!("{}.values", here),
                        message: format!(
                            "Return has {} value(s) but function declares {} return slot(s)",
                            r.values.len(), n_returns
                        ),
                    });
                }
            }
            Stmt::Unsupported(_) => {}
        }
    }
}

// ---------------------------------------------------------------------------
// Round-trip helper (used in tests)
// ---------------------------------------------------------------------------

/// Serialise an `IlFunction` to a JSON string.
pub fn to_json(func: &IlFunction) -> Result<String, serde_json::Error> {
    serde_json::to_string_pretty(func)
}

/// Deserialise an `IlFunction` from a JSON string.
pub fn from_json(s: &str) -> Result<IlFunction, serde_json::Error> {
    serde_json::from_str(s)
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::{CmpOp, Expr, Pred};

    fn transfer_py() -> IlFunction {
        // def transfer(from_balance: int, to_balance: int, amount: int):
        //     new_from = from_balance - amount
        //     new_to   = to_balance + amount
        //     return new_from, new_to
        IlFunction {
            name: "transfer".into(),
            lang: Lang::Python,
            int_rule: IntRule::Bigint,
            div_rule: DivRule::Floor,
            params: vec![
                IlVar { name: "from_balance".into(), ty: Ty::Int },
                IlVar { name: "to_balance".into(), ty: Ty::Int },
                IlVar { name: "amount".into(), ty: Ty::Int },
            ],
            returns: vec![
                IlVar { name: "new_from".into(), ty: Ty::Int },
                IlVar { name: "new_to".into(), ty: Ty::Int },
            ],
            locals: vec![],
            body: vec![
                Stmt::Assign(AssignStmt {
                    lhs: "new_from".into(),
                    rhs: Expr::Sub(
                        Box::new(Expr::Var("from_balance".into())),
                        Box::new(Expr::Var("amount".into())),
                    ),
                }),
                Stmt::Assign(AssignStmt {
                    lhs: "new_to".into(),
                    rhs: Expr::Add(
                        Box::new(Expr::Var("to_balance".into())),
                        Box::new(Expr::Var("amount".into())),
                    ),
                }),
                Stmt::Return(ReturnStmt {
                    values: vec![
                        Expr::Var("new_from".into()),
                        Expr::Var("new_to".into()),
                    ],
                }),
            ],
            il_version: IL_VERSION,
        }
    }

    fn transfer_go() -> IlFunction {
        // func Transfer(fromBalance int, toBalance int, amount int) (int, int)
        let mut f = transfer_py();
        f.name = "Transfer".into();
        f.lang = Lang::Go;
        f.int_rule = IntRule::Wrap { width: 64 };
        f.div_rule = DivRule::Trunc;
        f.params = vec![
            IlVar { name: "fromBalance".into(), ty: Ty::WInt { width: 64 } },
            IlVar { name: "toBalance".into(), ty: Ty::WInt { width: 64 } },
            IlVar { name: "amount".into(), ty: Ty::WInt { width: 64 } },
        ];
        f.returns = vec![
            IlVar { name: "newFrom".into(), ty: Ty::WInt { width: 64 } },
            IlVar { name: "newTo".into(), ty: Ty::WInt { width: 64 } },
        ];
        f.body = vec![
            Stmt::Assign(AssignStmt {
                lhs: "newFrom".into(),
                rhs: Expr::Sub(
                    Box::new(Expr::Var("fromBalance".into())),
                    Box::new(Expr::Var("amount".into())),
                ),
            }),
            Stmt::Assign(AssignStmt {
                lhs: "newTo".into(),
                rhs: Expr::Add(
                    Box::new(Expr::Var("toBalance".into())),
                    Box::new(Expr::Var("amount".into())),
                ),
            }),
            Stmt::Return(ReturnStmt {
                values: vec![
                    Expr::Var("newFrom".into()),
                    Expr::Var("newTo".into()),
                ],
            }),
        ];
        f
    }

    fn apply_discount_py() -> IlFunction {
        // def apply_discount(price, discount_pct):
        //     result = price * (100 - discount_pct) // 100
        //     if result < 0:
        //         return 0
        //     return result
        IlFunction {
            name: "apply_discount".into(),
            lang: Lang::Python,
            int_rule: IntRule::Bigint,
            div_rule: DivRule::Floor,
            params: vec![
                IlVar { name: "price".into(), ty: Ty::Int },
                IlVar { name: "discount_pct".into(), ty: Ty::Int },
            ],
            returns: vec![IlVar { name: "result".into(), ty: Ty::Int }],
            locals: vec![IlVar { name: "_tmp".into(), ty: Ty::Int }],
            body: vec![
                Stmt::Assign(AssignStmt {
                    lhs: "_tmp".into(),
                    rhs: Expr::IntDiv(
                        Box::new(Expr::Mul(
                            Box::new(Expr::Var("price".into())),
                            Box::new(Expr::Sub(
                                Box::new(Expr::IntLit(100)),
                                Box::new(Expr::Var("discount_pct".into())),
                            )),
                        )),
                        Box::new(Expr::IntLit(100)),
                    ),
                }),
                Stmt::If(IfStmt {
                    cond: Pred::Cmp {
                        lhs: Expr::Var("_tmp".into()),
                        op: CmpOp::Lt,
                        rhs: Expr::IntLit(0),
                    },
                    then_: vec![
                        Stmt::Return(ReturnStmt { values: vec![Expr::IntLit(0)] }),
                    ],
                    else_: vec![],
                }),
                Stmt::Return(ReturnStmt {
                    values: vec![Expr::Var("_tmp".into())],
                }),
            ],
            il_version: IL_VERSION,
        }
    }

    // -----------------------------------------------------------------------
    // Validation: valid cases
    // -----------------------------------------------------------------------

    #[test]
    fn test_validate_transfer_py_ok() {
        assert!(validate(&transfer_py()).is_ok());
    }

    #[test]
    fn test_validate_transfer_go_ok() {
        assert!(validate(&transfer_go()).is_ok());
    }

    #[test]
    fn test_validate_apply_discount_py_ok() {
        assert!(validate(&apply_discount_py()).is_ok());
    }

    #[test]
    fn test_validate_unsupported_ok() {
        // A function with Unsupported is structurally valid (no return required).
        let mut f = transfer_py();
        f.body = vec![Stmt::Unsupported(UnsupportedStmt {
            reason: "while-loop not supported".into(),
        })];
        assert!(validate(&f).is_ok());
    }

    // -----------------------------------------------------------------------
    // Validation: lang/rule mismatch
    // -----------------------------------------------------------------------

    #[test]
    fn test_validate_python_needs_bigint() {
        let mut f = transfer_py();
        f.int_rule = IntRule::Wrap { width: 64 };
        let err = validate(&f).unwrap_err();
        assert!(err.iter().any(|e| e.message.contains("bigint")));
    }

    #[test]
    fn test_validate_python_needs_floor() {
        let mut f = transfer_py();
        f.div_rule = DivRule::Trunc;
        let err = validate(&f).unwrap_err();
        assert!(err.iter().any(|e| e.message.contains("floor")));
    }

    #[test]
    fn test_validate_go_needs_wrap() {
        let mut f = transfer_go();
        f.int_rule = IntRule::Bigint;
        let err = validate(&f).unwrap_err();
        assert!(err.iter().any(|e| e.message.contains("wrap")));
    }

    #[test]
    fn test_validate_go_needs_trunc() {
        let mut f = transfer_go();
        f.div_rule = DivRule::Floor;
        let err = validate(&f).unwrap_err();
        assert!(err.iter().any(|e| e.message.contains("trunc")));
    }

    #[test]
    fn test_validate_c_needs_checked_c() {
        let mut f = transfer_py();
        f.lang = Lang::C;
        f.div_rule = DivRule::Trunc;
        // int_rule is Bigint — wrong for C
        let err = validate(&f).unwrap_err();
        assert!(err.iter().any(|e| e.message.contains("checked_c")));
    }

    #[test]
    fn test_validate_bad_wint_width() {
        let mut f = transfer_go();
        f.int_rule = IntRule::Wrap { width: 48 }; // invalid
        let err = validate(&f).unwrap_err();
        assert!(err.iter().any(|e| e.message.contains("8/16/32/64")));
    }

    // -----------------------------------------------------------------------
    // Validation: structural errors
    // -----------------------------------------------------------------------

    #[test]
    fn test_validate_empty_returns() {
        let mut f = transfer_py();
        f.returns = vec![];
        let err = validate(&f).unwrap_err();
        assert!(err.iter().any(|e| e.message.contains("return slot")));
    }

    #[test]
    fn test_validate_duplicate_name() {
        let mut f = transfer_py();
        f.locals.push(IlVar { name: "amount".into(), ty: Ty::Int });
        let err = validate(&f).unwrap_err();
        assert!(err.iter().any(|e| e.message.contains("duplicate")));
    }

    #[test]
    fn test_validate_assign_undeclared() {
        let mut f = transfer_py();
        f.body = vec![
            Stmt::Assign(AssignStmt {
                lhs: "ghost".into(),
                rhs: Expr::IntLit(0),
            }),
            Stmt::Return(ReturnStmt {
                values: vec![Expr::IntLit(0), Expr::IntLit(0)],
            }),
        ];
        let err = validate(&f).unwrap_err();
        assert!(err.iter().any(|e| e.message.contains("undeclared")));
    }

    #[test]
    fn test_validate_return_arity_mismatch() {
        let mut f = transfer_py(); // 2 return slots
        f.body = vec![Stmt::Return(ReturnStmt {
            values: vec![Expr::IntLit(0)], // only 1
        })];
        let err = validate(&f).unwrap_err();
        assert!(err.iter().any(|e| e.message.contains("return slot")));
    }

    #[test]
    fn test_validate_no_return() {
        let mut f = transfer_py();
        f.body = vec![
            Stmt::Assign(AssignStmt {
                lhs: "new_from".into(),
                rhs: Expr::IntLit(0),
            }),
        ];
        let err = validate(&f).unwrap_err();
        assert!(err.iter().any(|e| e.message.contains("Return")));
    }

    #[test]
    fn test_validate_nested_loop_rejected() {
        let inner_loop = LoopStmt {
            var: "j".into(),
            start: Expr::IntLit(0),
            end: Expr::IntLit(3),
            inclusive: false,
            body: vec![],
        };
        let mut f = transfer_py();
        f.body = vec![
            Stmt::Loop(LoopStmt {
                var: "i".into(),
                start: Expr::IntLit(0),
                end: Expr::IntLit(3),
                inclusive: false,
                body: vec![Stmt::Loop(inner_loop)],
            }),
            Stmt::Return(ReturnStmt {
                values: vec![
                    Expr::Var("new_from".into()),
                    Expr::Var("new_to".into()),
                ],
            }),
        ];
        let err = validate(&f).unwrap_err();
        assert!(err.iter().any(|e| e.message.contains("nested Loop")));
    }

    #[test]
    fn test_validate_loop_var_shadows_param() {
        let mut f = transfer_py();
        f.body = vec![
            Stmt::Loop(LoopStmt {
                var: "amount".into(), // shadows param
                start: Expr::IntLit(0),
                end: Expr::IntLit(3),
                inclusive: false,
                body: vec![],
            }),
            Stmt::Return(ReturnStmt {
                values: vec![
                    Expr::Var("new_from".into()),
                    Expr::Var("new_to".into()),
                ],
            }),
        ];
        let err = validate(&f).unwrap_err();
        assert!(err.iter().any(|e| e.message.contains("shadows")));
    }

    // -----------------------------------------------------------------------
    // Round-trip JSON
    // -----------------------------------------------------------------------

    #[test]
    fn test_roundtrip_transfer_py() {
        let orig = transfer_py();
        let json = to_json(&orig).unwrap();
        let back = from_json(&json).unwrap();
        // name and lang survive the round-trip
        assert_eq!(back.name, orig.name);
        assert_eq!(back.lang, orig.lang);
        assert_eq!(back.int_rule, orig.int_rule);
        assert_eq!(back.div_rule, orig.div_rule);
        assert_eq!(back.params.len(), orig.params.len());
        assert_eq!(back.returns.len(), orig.returns.len());
        assert_eq!(back.body.len(), orig.body.len());
    }

    #[test]
    fn test_roundtrip_transfer_go() {
        let orig = transfer_go();
        let json = to_json(&orig).unwrap();
        let back = from_json(&json).unwrap();
        assert_eq!(back.lang, Lang::Go);
        assert_eq!(back.int_rule, IntRule::Wrap { width: 64 });
        assert_eq!(back.div_rule, DivRule::Trunc);
    }

    #[test]
    fn test_roundtrip_apply_discount_py() {
        let orig = apply_discount_py();
        let json = to_json(&orig).unwrap();
        let back = from_json(&json).unwrap();
        assert_eq!(back.name, "apply_discount");
        assert_eq!(back.locals.len(), 1);
        // body: Assign, If, Return
        assert_eq!(back.body.len(), 3);
        assert!(validate(&back).is_ok());
    }

    #[test]
    fn test_json_includes_il_version() {
        let f = transfer_py();
        let json = to_json(&f).unwrap();
        assert!(json.contains("il_version"));
        assert!(json.contains(&IL_VERSION.to_string()));
    }

    #[test]
    fn test_validate_after_roundtrip() {
        for f in [transfer_py(), transfer_go(), apply_discount_py()] {
            let back = from_json(&to_json(&f).unwrap()).unwrap();
            assert!(validate(&back).is_ok(), "failed for {}", back.name);
        }
    }

    // -----------------------------------------------------------------------
    // Check and Unsupported nodes
    // -----------------------------------------------------------------------

    #[test]
    fn test_validate_check_node_ok() {
        let mut f = transfer_py();
        // Insert a div-by-zero check before the return
        let last = f.body.pop().unwrap(); // Return
        f.body.push(Stmt::Check(CheckStmt {
            pred: Pred::Cmp {
                lhs: Expr::Var("amount".into()),
                op: CmpOp::Ne,
                rhs: Expr::IntLit(0),
            },
            label: "div_by_zero".into(),
        }));
        f.body.push(last);
        assert!(validate(&f).is_ok());
    }

    #[test]
    fn test_unsupported_serialises_cleanly() {
        let f = IlFunction {
            name: "while_loop".into(),
            lang: Lang::Python,
            int_rule: IntRule::Bigint,
            div_rule: DivRule::Floor,
            params: vec![IlVar { name: "n".into(), ty: Ty::Int }],
            returns: vec![IlVar { name: "r".into(), ty: Ty::Int }],
            locals: vec![],
            body: vec![Stmt::Unsupported(UnsupportedStmt {
                reason: "while-loop not supported in IL v1".into(),
            })],
            il_version: IL_VERSION,
        };
        assert!(validate(&f).is_ok());
        let json = to_json(&f).unwrap();
        assert!(json.contains("Unsupported"));
        assert!(json.contains("while-loop"));
    }
}
