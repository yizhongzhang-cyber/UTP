"""
py_translate.py — Deterministic Python function body → UTP Design JSON (no LLM).

Supported subset
----------------
- Params : int, bool, str (unannotated → int, _inferred=True)
- Statements: assignment (=, +=, -=, *=, //=, %=), if/elif/else, return
- Expressions: +, -, *, //, %, unary minus, comparisons (==, !=, <, <=, >, >=),
               bool ops (and, or, not), int/bool literals, variable names

Unsupported (raises TranslationError immediately):
- for, while, function calls, list/dict/set literals, attribute access,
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
    ast.For, ast.While, ast.AsyncFor, ast.AsyncWith,
    ast.With, ast.ClassDef, ast.Import, ast.ImportFrom,
    ast.Global, ast.Nonlocal, ast.Raise, ast.Try,
    ast.Assert, ast.Delete,
    ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp,
    ast.Lambda,
)


def _scan_unsupported(func_node: ast.FunctionDef) -> None:
    """Walk the entire AST of the function and raise TranslationError early."""
    for node in ast.walk(func_node):
        if isinstance(node, _UNSUPPORTED_NODES):
            kind = type(node).__name__
            raise TranslationError(
                f"Unsupported construct '{kind}' in '{func_node.name}' — "
                f"cannot translate deterministically"
            )
        # Function calls are not in _UNSUPPORTED_NODES (they're Expr nodes),
        # detect them here.
        if isinstance(node, ast.Call):
            # Allow int() / bool() / str() casts only — everything else fails
            func = node.func
            if not (isinstance(func, ast.Name) and func.id in ("int", "bool", "str")):
                name = getattr(func, "id", None) or getattr(func, "attr", "?")
                raise TranslationError(
                    f"Function call '{name}(...)' in '{func_node.name}' — "
                    f"cannot translate (only int/bool/str casts allowed)"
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
        if name in symtab:
            return copy.deepcopy(symtab[name])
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
        lhs = _expr_to_ir(node.left,  symtab)
        rhs = _expr_to_ir(node.right, symtab)
        op  = type(node.op).__name__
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

    # int() / bool() / str() casts — treat as identity (already screened)
    if isinstance(node, ast.Call):
        return _expr_to_ir(node.args[0], symtab) if node.args else {"IntLit": 0}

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
        # boolean variable — wrap as Cmp(var == True)
        return {"Cmp": {"lhs": _expr_to_ir(node, symtab), "op": "Eq",
                        "rhs": {"BoolLit": True}}}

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
            if isinstance(ret_val, ast.Tuple):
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

    # Fell off the end without a return
    return paths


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
    return len(ret) if isinstance(ret, list) else 1


def _ret_equations(ret, return_names: list) -> list:
    """Build equality predicates binding return variables to their expressions."""
    if isinstance(ret, list):
        return [
            {"Cmp": {"lhs": {"PrimedVar": return_names[i]}, "op": "Eq", "rhs": ret[i]}}
            for i in range(len(ret))
        ]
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
