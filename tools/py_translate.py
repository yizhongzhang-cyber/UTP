"""
py_translate.py — Deterministic Python function body → UTP Design JSON (no LLM).

Supported subset
----------------
- Params : int, bool, str (unannotated → int, _inferred=True)
- Statements: assignment (=, +=, -=, *=, //=, %=), if/elif/else, return,
  bounded for-range loops (//= and %= are sound only with a positive
  integer-literal divisor — B2)
- Loop heads: range(n), range(a, b), range(a, b, 1)
- Loop bodies: simple/annotated assignment, '+=' accumulation.
  Nested for-loops are UNSUPPORTED (B-nested): the outer iteration count
  would be dropped. Loop bodies that modify the loop variable or a
  variable referenced by the range bound are UNSUPPORTED.
- Loop closed forms (m = iteration count, a = start, v = loop variable):
    acc += c    → acc + m*c
    acc += v    → acc + (m*a + m*(m-1)//2)
    acc += k*v  → acc + k*(m*a + m*(m-1)//2)
    var = expr  → Implies(count>0, var'=expr) ∧ Implies(count≤0, var'=pre)
                 (B1: zero iterations must preserve the pre-loop value; the
                 variable may only be returned directly afterwards — any use
                 inside a larger expression, any later '+=' on it, and any
                 second loop re-assigning it raise TranslationError)
- Expressions: +, -, *, //, % (positive literal divisor only — B2), unary minus,
               comparisons (==, !=, <, <=, >, >=), bool ops (and, or, not),
               int/bool literals, variable names,
               pure builtins len(x), abs(x), min(a, b), max(a, b)

Unsupported (raises TranslationError immediately):
- while loops, for-loops over anything but the range heads above,
  loop bodies mixing assignment and '+=' on the same variable, loop bodies
  whose accumulation terms reference a loop-modified variable,
  function calls other than the pure builtins above,
  list/dict/set literals, attribute access,
  class, exception, comprehension, import, with, assert, global, nonlocal

Usage
-----
    from py_translate import translate_python_function, strip_meta, TranslationError
    impl = translate_python_function("payments.py", "transfer", spec=None)
    clean = strip_meta(impl)
"""

import ast
import copy
from pathlib import Path
from typing import Optional


class TranslationError(Exception):
    pass


class _CondExpr:
    """Conditional expression produced by 'var = expr' in a for-loop body.

    When the loop executes at least once (count > 0) the variable equals
    ``rhs_ir``; when the loop is skipped entirely (count ≤ 0) the variable
    retains its pre-loop value ``pre_ir``.

    A ``_CondExpr`` stored in ``symtab`` cannot be used as an IR sub-expression
    in a larger expression (the IR has no ITE node).  Any attempt to do so
    raises ``TranslationError`` with guidance on how to restructure.
    """
    __slots__ = ("count_ir", "rhs_ir", "pre_ir")

    def __init__(self, count_ir, rhs_ir, pre_ir):
        self.count_ir = count_ir
        self.rhs_ir   = rhs_ir
        self.pre_ir   = pre_ir


# Module-level set of Str-typed variable names (refreshed per translation call).
_STR_VARS: set = set()
# Module-level set of Bool-typed parameter names (refreshed per translation call).
# Used by _pred_to_ir to allow bare-name boolean conditions while rejecting
# integer-as-truth-value patterns such as 'if a:' where a is an Int.
_BOOL_VARS: set = set()

# Loop translation context: stack of active loop variables, and the set of
# loop variables whose loops have finished (referencing them later is a
# TranslationError — their post-loop value is not tracked).
_LOOP_CTX = {"stack": [], "closed": set()}


# ---------------------------------------------------------------------------
# Public API
# ---------------------------------------------------------------------------

def translate_python_function(file_path: str, func_name: str,
                               spec: Optional[dict] = None) -> dict:
    """Translate a Python function body to a UTP Design JSON dict.

    Parameters
    ----------
    file_path : str
        Path to the Python source file.
    func_name : str
        Name of the function to translate.
    spec : dict or None
        Optional spec Design JSON.  When given, its ``returns`` list is used
        to name result variables so they align with the spec.

    Returns
    -------
    dict
        UTP Design JSON with extra ``_translator`` and ``_source`` metadata
        keys.  Call :func:`strip_meta` before passing to ``utp-verify``.

    Raises
    ------
    TranslationError
        When the function uses language features outside the supported subset.
    """
    source = Path(file_path).read_text(encoding="utf-8", errors="replace")
    tree = ast.parse(source)

    func_node = None
    for node in ast.walk(tree):
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)) \
                and node.name == func_name:
            func_node = node
            break
    if func_node is None:
        raise TranslationError(f"Function '{func_name}' not found in {file_path}")

    # ── 1. Scan for unsupported constructs ────────────────────────────────────
    _scan_unsupported(func_node)

    # ── 2. Extract parameters ─────────────────────────────────────────────────
    params = _extract_params(func_node)
    # Populate _STR_VARS so the expression translator can emit StrLen.
    global _STR_VARS, _BOOL_VARS
    _STR_VARS  = {p["name"] for p in params if p.get("ty") == "Str"}
    _BOOL_VARS = {p["name"] for p in params if p.get("ty") == "Bool"}
    # Reset the loop-variable lifecycle context per translation call.
    _LOOP_CTX["stack"] = []
    _LOOP_CTX["closed"] = set()
    symtab = {p["name"]: {"Var": p["name"]} for p in params}

    # ── 3. Determine return variable names ────────────────────────────────────
    return_names = _determine_return_names(func_node, spec)

    # ── 4. Walk statements and collect paths ──────────────────────────────────
    paths = _stmts_to_paths(func_node.body, symtab, [])

    if not paths:
        raise TranslationError(
            f"No return statement found in '{func_name}' — cannot translate"
        )
    # Validate uniform arity
    arities = {_ret_arity(p["ret"]) for p in paths}
    if len(arities) > 1:
        raise TranslationError(
            f"'{func_name}' returns different tuple arities across branches: {arities}"
        )
    arity = next(iter(arities))
    if len(return_names) != arity:
        return_names = [f"result_{i}" for i in range(arity)] if arity > 1 else ["result"]

    # ── 5. Build post predicate ───────────────────────────────────────────────
    post = _paths_to_post(paths, return_names)

    # ── 6. Build returns list ─────────────────────────────────────────────────
    returns = []
    ret_ann = _return_annotation_tys(func_node, arity)
    for i, name in enumerate(return_names):
        returns.append({"name": name, "ty": ret_ann[i] if i < len(ret_ann) else "Int"})

    return {
        "name": func_name,
        "params": params,
        "returns": returns,
        "pre": "True",
        "post": post,
        "invariants": [],
        "_translator": "python-ast-v1",
        "_source": f"{file_path}:{func_name}",
    }


def strip_meta(d: dict) -> dict:
    """Return a shallow copy of *d* with all keys starting with '_' removed."""
    return {k: v for k, v in d.items() if not k.startswith("_")}


# ---------------------------------------------------------------------------
# Unsupported node scanner
# ---------------------------------------------------------------------------

_UNSUPPORTED_NODES = (
    ast.While, ast.AsyncFor, ast.AsyncWith,
    ast.With, ast.ClassDef, ast.Import, ast.ImportFrom,
    ast.Global, ast.Nonlocal, ast.Raise, ast.Try,
    ast.Assert, ast.Delete,
    ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp,
    ast.Lambda,
)

# Pure builtins we translate to IR nodes (all others remain forbidden).
# 'range' is allowed only as the iterator of a bounded for-loop; any other
# use still fails later in _expr_to_ir with a TranslationError.
_PURE_BUILTINS = {"len", "abs", "min", "max", "int", "bool", "str", "range"}


def _scan_unsupported(func_node: ast.FunctionDef) -> None:
    """Walk the entire AST of the function and raise TranslationError early."""
    for node in ast.walk(func_node):
        if isinstance(node, _UNSUPPORTED_NODES):
            kind = type(node).__name__
            raise TranslationError(
                f"Unsupported construct '{kind}' in '{func_node.name}' — "
                f"cannot translate deterministically"
            )
        # ast.For is handled later in _stmts_to_paths (bounded range only);
        # a bare for that is NOT range-bounded will be caught there.
        # Function calls: allow pure builtins only.
        if isinstance(node, ast.Call):
            func = node.func
            if not (isinstance(func, ast.Name) and func.id in _PURE_BUILTINS):
                name = getattr(func, "id", None) or getattr(func, "attr", "?")
                raise TranslationError(
                    f"Function call '{name}(...)' in '{func_node.name}' — "
                    f"cannot translate (only {sorted(_PURE_BUILTINS)} allowed)"
                )
        # Attribute access
        if isinstance(node, ast.Attribute):
            raise TranslationError(
                f"Attribute access '.{node.attr}' in '{func_node.name}' — "
                f"cannot translate"
            )
        # List / dict / set literals
        if isinstance(node, (ast.List, ast.Dict, ast.Set, ast.Tuple)):
            if not isinstance(node, ast.Tuple):
                raise TranslationError(
                    f"Collection literal {type(node).__name__} in '{func_node.name}' — "
                    f"cannot translate"
                )


# ---------------------------------------------------------------------------
# Parameter extraction
# ---------------------------------------------------------------------------

def _ty_from_annotation(ann) -> str:
    """Convert an AST annotation node to a UTP Ty JSON string."""
    if ann is None:
        return "Int"
    if isinstance(ann, ast.Name):
        mapping = {"int": "Int", "bool": "Bool", "str": "Str",
                   "float": "Float"}
        return mapping.get(ann.id, "Int")
    if isinstance(ann, ast.Constant):
        if ann.value == "int":   return "Int"
        if ann.value == "bool":  return "Bool"
        if ann.value == "str":   return "Str"
    return "Int"


def _extract_params(func_node: ast.FunctionDef) -> list:
    params = []
    args = func_node.args
    n = len(args.args)
    defaults_offset = n - len(args.defaults)
    for i, arg in enumerate(args.args):
        ty = _ty_from_annotation(arg.annotation)
        p = {"name": arg.arg, "ty": ty}
        if arg.annotation is None:
            p["_inferred"] = True
        params.append(p)
    return params


# ---------------------------------------------------------------------------
# Return annotation → list of Ty strings
# ---------------------------------------------------------------------------

def _return_annotation_tys(func_node: ast.FunctionDef, arity: int) -> list:
    ann = func_node.returns
    if ann is None:
        return ["Int"] * arity
    if isinstance(ann, ast.Tuple):
        return [_ty_from_annotation(e) for e in ann.elts]
    return [_ty_from_annotation(ann)]


# ---------------------------------------------------------------------------
# Determine return variable names
# ---------------------------------------------------------------------------

def _determine_return_names(func_node: ast.FunctionDef,
                              spec: Optional[dict]) -> list:
    """Pick return variable names from spec, then annotation, then defaults."""
    if spec and spec.get("returns"):
        return [r["name"] for r in spec["returns"]]

    ann = func_node.returns
    if ann is None:
        return ["result"]
    if isinstance(ann, ast.Tuple):
        n = len(ann.elts)
        return [f"result_{i}" for i in range(n)]
    return ["result"]


# ---------------------------------------------------------------------------
# Expression translation: AST expr → UTP Expr JSON
# ---------------------------------------------------------------------------

def _expr_to_ir(node, symtab: dict):
    """Translate an AST expression node to UTP Expr JSON.

    Variable names that have been assigned (tracked in symtab) are
    substituted with their current expression.  Parameter names map to
    Var nodes.  Post-state references are only created when building the
    return equations.
    """
    if isinstance(node, ast.Name):
        name = node.id
        if name in ("True", "False"):
            return {"BoolLit": name == "True"}
        if name in _LOOP_CTX["closed"]:
            raise TranslationError(
                f"Loop variable '{name}' referenced after its loop — "
                f"post-loop values of loop variables are not translated"
            )
        if name in symtab:
            val = symtab[name]
            # B1: a _CondExpr cannot appear inside a larger arithmetic expression
            # (the IR has no ITE node at the Expr level). The variable may only
            # be used in a direct return statement — that path is handled by
            # _ret_equations.
            if isinstance(val, _CondExpr):
                raise TranslationError(
                    f"Variable '{name}' received a conditional assignment inside a "
                    f"for-loop ('var = expr' where the loop may execute 0 times) — "
                    f"cannot be used inside a larger expression. "
                    f"Return '{name}' directly, or restructure to use '+=' accumulation."
                )
            return copy.deepcopy(val)
        return {"Var": name}

    if isinstance(node, ast.Constant):
        v = node.value
        if isinstance(v, bool):
            return {"BoolLit": v}
        if isinstance(v, int):
            return {"IntLit": v}
        if isinstance(v, str):
            return {"StrLit": v}
        if isinstance(v, float):
            return {"FloatLit": v}
        raise TranslationError(f"Unsupported constant type {type(v).__name__}: {v!r}")

    if isinstance(node, ast.BinOp):
        op  = type(node.op).__name__
        # B2: Python '//' (floor division) and '%' (floor modulo) match Z3
        # euclidean div/mod ONLY when the divisor is a positive integer literal.
        # For negative literals or variable expressions the semantics diverge
        # (e.g. 7 // -3 == -3 in Python but (div 7 -3) == -2 in Z3). UNSUPPORTED.
        if op in ("FloorDiv", "Mod"):
            rhs_node = node.right
            is_pos_lit = (isinstance(rhs_node, ast.Constant)
                          and isinstance(rhs_node.value, int)
                          and not isinstance(rhs_node.value, bool)
                          and rhs_node.value > 0)
            if not is_pos_lit:
                sym = "//" if op == "FloorDiv" else "%"
                raise TranslationError(
                    f"Python '{sym}' — divisor must be a positive integer literal. "
                    f"Floor-division semantics match Z3 euclidean div/mod only for "
                    f"positive divisors (got {ast.dump(node.right)!r}). UNSUPPORTED (B2)."
                )
        lhs = _expr_to_ir(node.left,  symtab)
        rhs = _expr_to_ir(node.right, symtab)
        mapping = {
            "Add": "Add", "Sub": "Sub", "Mult": "Mul",
            "FloorDiv": "IntDiv", "Mod": "Mod",
        }
        if op not in mapping:
            raise TranslationError(f"Unsupported binary operator {op}")
        return {mapping[op]: [lhs, rhs]}

    if isinstance(node, ast.UnaryOp):
        if isinstance(node.op, ast.USub):
            operand = _expr_to_ir(node.operand, symtab)
            return {"Neg": operand}
        if isinstance(node.op, ast.Not):
            operand = _pred_to_ir(node.operand, symtab)
            return {"Not": operand}
        raise TranslationError(f"Unsupported unary operator {type(node.op).__name__}")

    # Pure builtin calls: len, abs, min, max, int, bool, str
    if isinstance(node, ast.Call):
        func = node.func
        fname = func.id if isinstance(func, ast.Name) else None
        args = node.args

        if fname == "len":
            if len(args) != 1:
                raise TranslationError("len() requires exactly one argument")
            inner = _expr_to_ir(args[0], symtab)
            # len of a Str variable → StrLen; len of anything else → SeqLen
            var_name = args[0].id if isinstance(args[0], ast.Name) else None
            if var_name in _STR_VARS:
                return {"StrLen": inner}
            return {"SeqLen": inner}

        if fname == "abs":
            if len(args) != 1:
                raise TranslationError("abs() requires exactly one argument")
            return {"Abs": _expr_to_ir(args[0], symtab)}

        if fname in ("min", "max"):
            if len(args) != 2:
                raise TranslationError(f"{fname}() requires exactly two arguments")
            a = _expr_to_ir(args[0], symtab)
            b = _expr_to_ir(args[1], symtab)
            # min(a,b) → ite(a <= b, a, b); max(a,b) → ite(a >= b, a, b)
            # Encoded as: Sub(a, Abs(Sub(a,b))) / 2  for min — but UTP IR
            # has no ite at Expr level.  Use the arithmetic identity:
            #   min(a,b) = (a + b - |a - b|) / 2
            #   max(a,b) = (a + b + |a - b|) / 2
            diff = {"Sub": [copy.deepcopy(a), copy.deepcopy(b)]}
            sumab = {"Add": [copy.deepcopy(a), copy.deepcopy(b)]}
            absdiff = {"Abs": diff}
            if fname == "min":
                return {"IntDiv": [{"Sub": [sumab, absdiff]}, {"IntLit": 2}]}
            else:
                return {"IntDiv": [{"Add": [sumab, absdiff]}, {"IntLit": 2}]}

        if fname in ("int", "bool", "str"):
            return _expr_to_ir(args[0], symtab) if args else {"IntLit": 0}

        raise TranslationError(
            f"Function call '{fname}' in expression — cannot translate"
        )

    raise TranslationError(
        f"Unsupported expression node {type(node).__name__} — cannot translate"
    )


def _pred_to_ir(node, symtab: dict):
    """Translate a boolean AST expression node to UTP Pred JSON."""
    if isinstance(node, ast.Compare):
        if len(node.comparators) != 1:
            raise TranslationError("Chained comparisons not supported")
        lhs = _expr_to_ir(node.left,          symtab)
        rhs = _expr_to_ir(node.comparators[0], symtab)
        op  = type(node.ops[0]).__name__
        op_map = {
            "Eq": "Eq", "NotEq": "Ne",
            "Lt": "Lt", "LtE": "Le",
            "Gt": "Gt", "GtE": "Ge",
        }
        if op not in op_map:
            raise TranslationError(f"Unsupported comparison operator {op}")
        return {"Cmp": {"lhs": lhs, "op": op_map[op], "rhs": rhs}}

    if isinstance(node, ast.BoolOp):
        values = [_pred_to_ir(v, symtab) for v in node.values]
        if isinstance(node.op, ast.And):
            return {"And": values}
        if isinstance(node.op, ast.Or):
            return {"Or": values}

    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.Not):
        return {"Not": _pred_to_ir(node.operand, symtab)}

    if isinstance(node, ast.Constant):
        if node.value is True:  return "True"
        if node.value is False: return "False"
    if isinstance(node, ast.Name):
        if node.id == "True":  return "True"
        if node.id == "False": return "False"
        # B-truthy: a bare variable in condition position is only sound when
        # it is a declared Bool parameter or its symtab value is a known
        # BoolLit. For an Int parameter this would otherwise encode
        # 'var == true', which is semantically wrong.
        val = symtab.get(node.id)
        if node.id in _BOOL_VARS or (isinstance(val, dict) and "BoolLit" in val):
            return {"Cmp": {"lhs": _expr_to_ir(node, symtab), "op": "Eq",
                            "rhs": {"BoolLit": True}}}
        raise TranslationError(
            f"Variable '{node.id}' used as a boolean condition — "
            "implicit integer/variable truthiness is not supported. "
            "Use an explicit comparison (e.g. 'if a != 0:'). UNSUPPORTED."
        )

    # Fallback: treat as expression equality check
    raise TranslationError(
        f"Cannot convert {type(node).__name__} to a predicate"
    )


# ---------------------------------------------------------------------------
# Statement → paths
# ---------------------------------------------------------------------------

def _augmented_to_binop(op) -> str:
    mapping = {
        ast.Add: "Add", ast.Sub: "Sub", ast.Mult: "Mul",
        ast.FloorDiv: "IntDiv", ast.Mod: "Mod",
    }
    t = type(op)
    if t not in mapping:
        raise TranslationError(f"Unsupported augmented-assign operator {t.__name__}")
    return mapping[t]


def _stmts_to_paths(stmts: list, symtab: dict, path_cond: list) -> list:
    """Walk a list of statements and collect all execution paths.

    Returns a list of dicts:
        {"cond": [pred, ...], "symtab": {...}, "ret": expr_or_tuple}
    One dict per ``return`` statement reached.
    """
    # We use a stack-based simulation: a list of (remaining_stmts, local_symtab, conds)
    # to handle if/else branching.
    # For simplicity we walk linearly and handle if/else by recursion.
    paths = []
    local_sym = copy.deepcopy(symtab)

    for i, stmt in enumerate(stmts):
        if isinstance(stmt, ast.Return):
            ret_val = stmt.value
            if ret_val is None:
                raise TranslationError("'return' without a value is not supported")
            # B1: a bare `return name` where the returned variable holds a
            # _CondExpr must bypass _expr_to_ir (which rejects _CondExpr inside
            # larger expressions) and be carried to _ret_equations, which emits
            # the two guarded equalities preserving zero-iteration semantics.
            if (isinstance(ret_val, ast.Name)
                    and isinstance(local_sym.get(ret_val.id), _CondExpr)):
                ret = local_sym[ret_val.id]
            elif isinstance(ret_val, ast.Tuple):
                ret = [_expr_to_ir(elt, local_sym) for elt in ret_val.elts]
            else:
                ret = _expr_to_ir(ret_val, local_sym)
            paths.append({
                "cond": list(path_cond),
                "symtab": copy.deepcopy(local_sym),
                "ret": ret,
            })
            return paths  # stop — this path is done

        elif isinstance(stmt, (ast.Assign, ast.AugAssign, ast.AnnAssign)):
            _apply_assign(stmt, local_sym)

        elif isinstance(stmt, ast.If):
            cond_pred = _pred_to_ir(stmt.test, local_sym)
            neg_pred  = {"Not": copy.deepcopy(cond_pred)}
            rest = stmts[i + 1:]

            then_paths = _stmts_to_paths(
                stmt.body + rest, copy.deepcopy(local_sym), path_cond + [cond_pred]
            )
            else_stmts = stmt.orelse if stmt.orelse else []
            else_paths = _stmts_to_paths(
                else_stmts + rest, copy.deepcopy(local_sym), path_cond + [neg_pred]
            )
            paths.extend(then_paths)
            paths.extend(else_paths)
            return paths  # branching consumed the rest via recursion

        elif isinstance(stmt, ast.For):
            # Only ``for <var> in range(<expr>):`` is supported.
            # The loop body must consist solely of simple assignments and
            # augmented assignments; control flow inside the loop body is
            # rejected.  We compute the closed-form effect on each
            # loop-modified variable and update symtab before continuing
            # with the remaining statements.
            _apply_for_range(stmt, local_sym)
            # fall through to process the rest of stmts normally

        elif isinstance(stmt, ast.Expr):
            # Bare expression (usually a string — ignore docstrings, etc.)
            if not isinstance(stmt.value, ast.Constant):
                raise TranslationError(
                    f"Bare expression statement {ast.dump(stmt.value)[:60]} — "
                    "cannot translate"
                )
        else:
            raise TranslationError(
                f"Unsupported statement {type(stmt).__name__} — cannot translate"
            )

    # Any path that reaches this point falls off the end of the statement
    # list without a `return` (D8).  A translated function must return on
    # every path — a missing else branch or trailing fall-through would be
    # silently dropped otherwise, producing an unsound postcondition.
    raise TranslationError(
        "Function may fall through without returning a value on every path — "
        "missing return or missing else branch (D8)"
    )


# ---------------------------------------------------------------------------
# Bounded for-range loop: closed-form translation (v0.6.0)
# ---------------------------------------------------------------------------

def _expr_mentions_var(ir, var_name: str) -> bool:
    """Return True if the UTP Expr JSON references var_name as a Var."""
    if isinstance(ir, _CondExpr):
        return (_expr_mentions_var(ir.count_ir, var_name)
                or _expr_mentions_var(ir.rhs_ir, var_name)
                or _expr_mentions_var(ir.pre_ir, var_name))
    if isinstance(ir, dict):
        if ir == {"Var": var_name}:
            return True
        return any(_expr_mentions_var(v, var_name) for v in ir.values())
    if isinstance(ir, list):
        return any(_expr_mentions_var(x, var_name) for x in ir)
    return False


def _parse_range_head(iter_node, symtab: dict):
    """Parse a range() call and return (start_ir, end_ir, iteration_count_ir).

    Accepts:
      range(n)         → start=0, end=n, count=n
      range(a, b)      → start=a, end=b, count=max(0, b-a)  (non-negative assumed)
      range(a, b, 1)   → same as range(a, b)

    Raises TranslationError for other forms.
    Returns (start_ir, end_ir, count_ir) as UTP Expr JSON dicts.
    """
    if not (isinstance(iter_node, ast.Call)
            and isinstance(iter_node.func, ast.Name)
            and iter_node.func.id == "range"
            and not iter_node.keywords):
        raise TranslationError(
            f"Only range(n) / range(a,b) / range(a,b,1) are supported — "
            f"got {ast.dump(iter_node)[:60]}"
        )
    args = iter_node.args
    def clamp_nonneg(raw_ir):
        # max(0, raw) = (raw + |raw|) // 2 — sound for any integer raw.
        return {"IntDiv": [{"Add": [copy.deepcopy(raw_ir),
                                    {"Abs": copy.deepcopy(raw_ir)}]},
                           {"IntLit": 2}]}
    if len(args) == 1:
        end_ir   = _expr_to_ir(args[0], symtab)
        start_ir = {"IntLit": 0}
        count_ir = clamp_nonneg(end_ir)          # count = max(0, n)
    elif len(args) == 2:
        start_ir = _expr_to_ir(args[0], symtab)
        end_ir   = _expr_to_ir(args[1], symtab)
        raw      = {"Sub": [copy.deepcopy(end_ir), copy.deepcopy(start_ir)]}
        count_ir = clamp_nonneg(raw)             # count = max(0, b-a)
    elif len(args) == 3:
        step = args[2]
        if not (isinstance(step, ast.Constant) and step.value == 1):
            raise TranslationError(
                "Only range(a, b, 1) is supported (step must be literal 1)"
            )
        start_ir = _expr_to_ir(args[0], symtab)
        end_ir   = _expr_to_ir(args[1], symtab)
        raw      = {"Sub": [copy.deepcopy(end_ir), copy.deepcopy(start_ir)]}
        count_ir = clamp_nonneg(raw)
    else:
        raise TranslationError(
            f"range() with {len(args)} arguments is not supported"
        )
    return start_ir, end_ir, count_ir


def _apply_for_range(stmt: ast.For, symtab: dict) -> None:
    """Translate ``for i in range(...):`` to closed-form symtab updates.

    Supports:
      range(n)        — i ∈ [0, n)
      range(a, b)     — i ∈ [a, b)
      range(a, b, 1)  — same

    Closed-form rules (m = iteration count, a = range start):
      acc += c            → acc + m*c          (c free of loop var)
      acc += i            → acc + (m*a + m*(m-1)//2)
      acc += k*i          → acc + k*(m*a + m*(m-1)//2)   (k free of i)
      var = expr          → expr   (expr free of i and loop-modified vars)
      nested for-range    → inner loop translated recursively; its closed-form
                            result becomes the outer loop body expression

    Raises TranslationError for anything else.
    """
    if not isinstance(stmt.target, ast.Name):
        raise TranslationError(
            "Only 'for <var> in range(...):' loops are supported"
        )
    loop_var = stmt.target.id

    # Push onto the active-loops stack.
    _LOOP_CTX["stack"].append(loop_var)

    try:
        start_ir, _end_ir, count_ir = _parse_range_head(stmt.iter, symtab)

        # B-nested: nested for-loops are UNSUPPORTED — the outer iteration
        # count is dropped by the closed form, producing a WRONG verdict.
        for body_stmt in stmt.body:
            if isinstance(body_stmt, ast.For):
                raise TranslationError(
                    "Nested for-loop — the outer iteration count cannot be "
                    "represented soundly in the closed form. UNSUPPORTED (B-nested)."
                )
            if not isinstance(body_stmt,
                              (ast.Assign, ast.AugAssign, ast.AnnAssign)):
                raise TranslationError(
                    f"Unsupported statement '{type(body_stmt).__name__}' inside "
                    f"for-loop body — only assignments are allowed"
                )

        # Collect loop-modified variable names.
        loop_modified = set()
        for body_stmt in stmt.body:
            if isinstance(body_stmt, ast.Assign):
                for t in body_stmt.targets:
                    if isinstance(t, ast.Name):
                        loop_modified.add(t.id)
            elif isinstance(body_stmt, ast.AugAssign):
                if isinstance(body_stmt.target, ast.Name):
                    loop_modified.add(body_stmt.target.id)
            elif isinstance(body_stmt, ast.AnnAssign):
                if body_stmt.value and isinstance(body_stmt.target, ast.Name):
                    loop_modified.add(body_stmt.target.id)
        # B-loopvar: the loop variable must be read-only inside the body.
        if loop_var in loop_modified:
            raise TranslationError(
                f"Loop body modifies the loop variable '{loop_var}' — "
                "closed-form translation requires the loop variable to be "
                "read-only. UNSUPPORTED."
            )

        # ── Helper: arithmetic sum of i ∈ [a, a+m) ────────────────────────
        # sum_{k=0}^{m-1}(a + k) = m*a + m*(m-1)//2
        def sum_of_loop_var(m_ir, a_ir):
            tri = {"IntDiv": [
                {"Mul": [copy.deepcopy(m_ir), {"Sub": [copy.deepcopy(m_ir), {"IntLit": 1}]}]},
                {"IntLit": 2}
            ]}
            m_a = {"Mul": [copy.deepcopy(m_ir), copy.deepcopy(a_ir)]}
            if a_ir == {"IntLit": 0}:
                return tri
            return {"Add": [m_a, tri]}

        # Triangular sums for D6:
        #   tri_minus(m) = m*(m-1)//2  (sum k for k=0..m-1, v not yet updated)
        #   tri_plus(m)  = m*(m+1)//2  (sum k+1 for k=0..m-1, v already updated)
        def tri_minus(m_ir):
            return {"IntDiv": [
                {"Mul": [copy.deepcopy(m_ir),
                         {"Sub": [copy.deepcopy(m_ir), {"IntLit": 1}]}]},
                {"IntLit": 2}
            ]}
        def tri_plus(m_ir):
            return {"IntDiv": [
                {"Mul": [copy.deepcopy(m_ir),
                         {"Add": [copy.deepcopy(m_ir), {"IntLit": 1}]}]},
                {"IntLit": 2}
            ]}

        # ── Snapshot of symtab before this loop ────────────────────────────
        pre_symtab = copy.deepcopy(symtab)
        # per_iter[v] = constant per-iteration increment of v when it was
        # updated by Pattern 1 earlier in the body walk; None when non-const.
        per_iter = {}  # type: dict[str, object]
        # updated_in_body: vars already updated earlier in this iteration
        # (determines whether we use tri_plus or tri_minus for D6 summation).
        updated_in_body = set()
        # seen_updates: all vars touched in the body so far (for DX detection).
        seen_updates = set()
        per_iter_position = {}  # unused; kept for future ordering checks
        # eval_sym: pre-loop values, loop-modified vars left symbolic so
        # cross-variable accumulations (D6) stay detectable.
        eval_sym = {k: v for k, v in pre_symtab.items()
                    if k not in loop_modified}

        for body_stmt in stmt.body:
            # B-nested: nested for-loops were rejected above; this branch is
            # dead but kept for defensive completeness.
            if isinstance(body_stmt, ast.For):
                raise TranslationError(
                    "Nested for-loop — UNSUPPORTED (B-nested)."
                )

            if isinstance(body_stmt, ast.AugAssign):
                if not isinstance(body_stmt.target, ast.Name):
                    raise TranslationError("Augmented assignment to non-name inside for-loop")
                acc_name = body_stmt.target.id
                if not isinstance(body_stmt.op, ast.Add):
                    raise TranslationError(
                        f"Only '+=' is supported inside a for-range loop body "
                        f"(got {type(body_stmt.op).__name__})"
                    )
                rhs_ir = _expr_to_ir(body_stmt.value, eval_sym)
                # DX2: s += s (self-referential accumulation) — undeclared in closed form
                if _expr_mentions_var(rhs_ir, acc_name):
                    raise TranslationError(
                        f"'{acc_name} += {acc_name}' in for-loop is self-referential "
                        f"accumulation — cannot produce a sound closed form. UNSUPPORTED.")
                # Accumulator base: the running iteration-local value (D5).
                cur = copy.deepcopy(symtab.get(acc_name,
                      pre_symtab.get(acc_name, {"Var": acc_name})))
                # B1: a _CondExpr cannot be accumulated — it would leak into
                # the IR dict as a non-JSON-serialisable Python object.
                if isinstance(cur, _CondExpr):
                    raise TranslationError(
                        f"Variable '{acc_name}' holds a conditional assignment from a "
                        "previous loop ('var = expr') and cannot be accumulated with "
                        "'+=' inside or after another loop. UNSUPPORTED."
                    )

                if not _expr_mentions_var(rhs_ir, loop_var):
                    rhs_ref_modified = [mv for mv in loop_modified
                                        if mv != acc_name
                                        and _expr_mentions_var(rhs_ir, mv)]
                    if not rhs_ref_modified:
                        # Pattern 1: acc += c (c free of i and other modified vars)
                        symtab[acc_name] = {"Add": [cur, {"Mul": [copy.deepcopy(count_ir),
                                                                   copy.deepcopy(rhs_ir)]}]}
                        prev = per_iter.get(acc_name)
                        per_iter[acc_name] = (copy.deepcopy(rhs_ir) if prev is None
                                              else {"Add": [copy.deepcopy(prev),
                                                            copy.deepcopy(rhs_ir)]})
                    elif (len(rhs_ref_modified) == 1
                          and rhs_ir == {"Var": rhs_ref_modified[0]}):
                        # D6: acc += v where v has known constant per-iter delta δv.
                        ref_var = rhs_ref_modified[0]
                        delta_v = per_iter.get(ref_var)
                        if delta_v is None:
                            raise TranslationError(
                                f"'{acc_name} += {ref_var}' in for-loop: "
                                f"per-iteration growth of '{ref_var}' is unknown — "
                                "cannot produce a closed form")
                        v0_ir = copy.deepcopy(pre_symtab.get(ref_var, {"Var": ref_var}))
                        # tri: Σ k  depending on whether v was updated earlier in body
                        tri = (tri_plus(count_ir) if ref_var in updated_in_body
                               else tri_minus(count_ir))
                        sigma = {"Add": [
                            {"Mul": [copy.deepcopy(count_ir), copy.deepcopy(v0_ir)]},
                            {"Mul": [copy.deepcopy(delta_v),  copy.deepcopy(tri)]},
                        ]}
                        symtab[acc_name] = {"Add": [cur, sigma]}
                        per_iter[acc_name] = None
                        updated_in_body.add(acc_name)
                    else:
                        raise TranslationError(
                            f"'{acc_name} += ...' inside for-loop references "
                            f"loop-modified variable(s) {rhs_ref_modified} in an "
                            f"unsupported way — cannot produce a closed form")

                elif rhs_ir == {"Var": loop_var}:
                    # Pattern 2: acc += i → acc + (m*a + m*(m-1)//2)
                    symtab[acc_name] = {"Add": [cur, sum_of_loop_var(count_ir, start_ir)]}
                    per_iter[acc_name] = None
                    updated_in_body.add(acc_name)

                elif (isinstance(rhs_ir, dict) and "Mul" in rhs_ir
                      and isinstance(rhs_ir["Mul"], list) and len(rhs_ir["Mul"]) == 2):
                    a_ir, b_ir = rhs_ir["Mul"]
                    if (a_ir == {"Var": loop_var}
                            and not _expr_mentions_var(b_ir, loop_var)):
                        k_ir = b_ir
                    elif (b_ir == {"Var": loop_var}
                          and not _expr_mentions_var(a_ir, loop_var)):
                        k_ir = a_ir
                    else:
                        raise TranslationError(
                            f"acc += k*i: both operands reference loop variable '{loop_var}'"
                        )
                    # Pattern 3: acc += k*i → acc + k*(m*a + m*(m-1)//2)
                    symtab[acc_name] = {
                        "Add": [cur, {"Mul": [copy.deepcopy(k_ir),
                                              sum_of_loop_var(count_ir, start_ir)]}]
                    }
                    per_iter[acc_name] = None
                    updated_in_body.add(acc_name)
                else:
                    raise TranslationError(
                        f"Loop body '{ast.dump(body_stmt)[:80]}' references loop "
                        f"variable '{loop_var}' in an unsupported way"
                    )
                seen_updates.add(acc_name)
                updated_in_body.add(acc_name)

            elif isinstance(body_stmt, (ast.Assign, ast.AnnAssign)):
                # Pattern 4: var = expr (loop-var-free, loop-modified-var-free)
                if isinstance(body_stmt, ast.Assign):
                    target   = body_stmt.targets[0]
                    val_node = body_stmt.value
                else:
                    target   = body_stmt.target
                    val_node = body_stmt.value
                if not isinstance(target, ast.Name):
                    raise TranslationError("Assignment to non-name inside for-loop not supported")
                var_name = target.id
                rhs_ir   = _expr_to_ir(val_node, eval_sym)
                if _expr_mentions_var(rhs_ir, loop_var):
                    raise TranslationError(
                        f"Cannot translate '{var_name} = ...' inside for-loop: "
                        f"RHS references loop variable '{loop_var}'"
                    )
                # DX: self-referential assignment (s = s + 1 inside loop)
                if _expr_mentions_var(rhs_ir, var_name):
                    raise TranslationError(
                        f"'{var_name} = {var_name} ...' inside for-loop is "
                        f"self-referential — use '{var_name} += ...' instead (DX)"
                    )
                if any(_expr_mentions_var(rhs_ir, mv)
                       for mv in loop_modified if mv != var_name):
                    raise TranslationError(
                        f"Cannot translate '{var_name} = ...' inside for-loop: "
                        f"RHS depends on another loop-modified variable"
                    )
                # B1: 'var = expr' inside a loop — when the loop is skipped
                # (count ≤ 0) the variable must keep its pre-loop value.
                # Encode as a _CondExpr and emit Implies-based postconditions
                # from _ret_equations.  Any attempt to use the variable inside
                # a larger expression after the loop raises TranslationError.
                pre_val = copy.deepcopy(pre_symtab.get(var_name, {"Var": var_name}))
                # B1: chaining a second conditional assignment on top of an
                # earlier _CondExpr would nest non-serialisable objects.
                if isinstance(pre_val, _CondExpr):
                    raise TranslationError(
                        f"Variable '{var_name}' already holds a conditional assignment "
                        "from a previous loop and cannot be re-assigned inside another "
                        "loop. UNSUPPORTED."
                    )
                symtab[var_name] = _CondExpr(
                    copy.deepcopy(count_ir), rhs_ir, pre_val
                )
                per_iter[var_name] = None   # reset kills known delta

    finally:
        # Pop from active-loops stack and mark the loop variable as closed.
        _LOOP_CTX["stack"].pop()
        _LOOP_CTX["closed"].add(loop_var)


def _apply_assign(stmt, symtab: dict) -> None:
    """Update symtab with the effect of a simple assignment."""
    if isinstance(stmt, ast.Assign):
        if len(stmt.targets) != 1:
            raise TranslationError("Multi-target assignment not supported")
        target = stmt.targets[0]
        if not isinstance(target, ast.Name):
            raise TranslationError(
                f"Assignment to non-name target {type(target).__name__} not supported"
            )
        symtab[target.id] = _expr_to_ir(stmt.value, symtab)

    elif isinstance(stmt, ast.AugAssign):
        if not isinstance(stmt.target, ast.Name):
            raise TranslationError(
                f"Augmented assignment to non-name not supported"
            )
        name = stmt.target.id
        cur  = symtab.get(name, {"Var": name})
        # B1: a _CondExpr cannot feed an augmented assignment — the resulting
        # IR dict would embed a non-JSON-serialisable Python object.
        if isinstance(cur, _CondExpr):
            raise TranslationError(
                f"Variable '{name}' received a conditional assignment inside a "
                f"for-loop ('var = expr') and cannot be used with augmented "
                f"assignment afterwards. UNSUPPORTED."
            )
        # B2: //= and %= are floor-division; they match Z3 euclidean div/mod
        # only when the divisor is a positive integer literal.
        op_name = type(stmt.op).__name__
        if op_name in ("FloorDiv", "Mod"):
            is_pos_lit = (isinstance(stmt.value, ast.Constant)
                          and isinstance(stmt.value.value, int)
                          and not isinstance(stmt.value.value, bool)
                          and stmt.value.value > 0)
            if not is_pos_lit:
                sym = "//=" if op_name == "FloorDiv" else "%="
                raise TranslationError(
                    f"Python '{sym}' — divisor must be a positive integer literal. "
                    f"Floor-division semantics match Z3 euclidean div/mod only for "
                    f"positive divisors. UNSUPPORTED (B2)."
                )
        rhs  = _expr_to_ir(stmt.value, symtab)
        op   = _augmented_to_binop(stmt.op)
        symtab[name] = {op: [copy.deepcopy(cur), rhs]}

    elif isinstance(stmt, ast.AnnAssign):
        if stmt.value is None:
            return  # bare annotation — no effect
        if not isinstance(stmt.target, ast.Name):
            raise TranslationError("Annotated assignment to non-name not supported")
        symtab[stmt.target.id] = _expr_to_ir(stmt.value, symtab)


# ---------------------------------------------------------------------------
# Paths → post predicate
# ---------------------------------------------------------------------------

def _ret_arity(ret) -> int:
    return 1 if isinstance(ret, _CondExpr) else (len(ret) if isinstance(ret, list) else 1)


def _cond_expr_to_pred(rv_ir: dict, ce: _CondExpr) -> dict:
    """Emit Implies-based postcondition for a _CondExpr.

    Produces:
      And(Implies(count > 0,  rv = rhs),
          Implies(count <= 0, rv = pre))
    """
    count_pos  = {"Cmp": {"lhs": copy.deepcopy(ce.count_ir),
                          "op": "Gt", "rhs": {"IntLit": 0}}}
    count_zero = {"Cmp": {"lhs": copy.deepcopy(ce.count_ir),
                          "op": "Le", "rhs": {"IntLit": 0}}}
    eq_rhs = {"Cmp": {"lhs": copy.deepcopy(rv_ir), "op": "Eq",
                      "rhs": copy.deepcopy(ce.rhs_ir)}}
    eq_pre = {"Cmp": {"lhs": copy.deepcopy(rv_ir), "op": "Eq",
                      "rhs": copy.deepcopy(ce.pre_ir)}}
    return {"And": [
        {"Implies": [count_pos,  eq_rhs]},
        {"Implies": [count_zero, eq_pre]},
    ]}


def _ret_equations(ret, return_names: list) -> list:
    """Build equality predicates binding return variables to their expressions."""
    if isinstance(ret, list):
        eqs = []
        for i, r in enumerate(ret):
            rv = {"PrimedVar": return_names[i]}
            if isinstance(r, _CondExpr):
                eqs.append(_cond_expr_to_pred(rv, r))
            else:
                eqs.append({"Cmp": {"lhs": rv, "op": "Eq", "rhs": r}})
        return eqs
    elif isinstance(ret, _CondExpr):
        rv = {"PrimedVar": return_names[0]}
        return [_cond_expr_to_pred(rv, ret)]
    else:
        return [
            {"Cmp": {"lhs": {"PrimedVar": return_names[0]}, "op": "Eq", "rhs": ret}}
        ]


def _paths_to_post(paths: list, return_names: list):
    """Combine execution paths into a single post predicate.

    - Single path → And of the return equations (no guard needed).
    - Multiple paths → Or of guarded conjunctions.
    """
    if len(paths) == 1:
        p = paths[0]
        eqs = _ret_equations(p["ret"], return_names)
        if len(eqs) == 1:
            return eqs[0]
        return {"And": eqs}

    branches = []
    for p in paths:
        eqs = _ret_equations(p["ret"], return_names)
        guard_preds = p["cond"]
        if guard_preds:
            if len(guard_preds) == 1:
                guard = guard_preds[0]
            else:
                guard = {"And": guard_preds}
            if len(eqs) == 1:
                rhs = eqs[0]
            else:
                rhs = {"And": eqs}
            branches.append({"Implies": [guard, rhs]})
        else:
            # No guard (unreachable in multi-path, but handle gracefully)
            if len(eqs) == 1:
                branches.append(eqs[0])
            else:
                branches.append({"And": eqs})

    if len(branches) == 1:
        return branches[0]
    return {"And": branches}
