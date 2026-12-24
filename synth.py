"""
utp-synth: Python helper that extracts function signatures and
calls the Claude API to synthesize a UTP Design spec.

Usage:
    python synth.py --file mymodule.py --func transfer --req "moves amount from from_acc to to_acc, neither balance goes negative"

Output: a Design JSON that utp-verify can consume via `utp-verify check --spec out.json`
"""
import ast
import copy
import json
import re
import subprocess
import sys
import os
import argparse
import tempfile
from pathlib import Path
from typing import Any

# ---------------------------------------------------------------------------
# 1. Extract function signature from Python source
# ---------------------------------------------------------------------------

def extract_function(source: str, func_name: str) -> dict:
    tree = ast.parse(source)
    for node in ast.walk(tree):
        if isinstance(node, ast.FunctionDef) and node.name == func_name:
            params = []
            for arg in node.args.args:
                ann = ""
                if arg.annotation:
                    ann = ast.unparse(arg.annotation)
                params.append({"name": arg.arg, "annotation": ann})
            # Infer return vars from return annotation or return statements
            ret_ann = ""
            if node.returns:
                ret_ann = ast.unparse(node.returns)
            # Only pass signature to LLM — NOT the body.
            # The spec must be derived from requirements, not from code.
            # Passing the body risks the LLM encoding the bug into the spec.
            body_lines = f"def {func_name}({', '.join(arg.arg for arg in node.args.args)}): ..."
            return {
                "name": func_name,
                "params": params,
                "return_annotation": ret_ann,
                "source": body_lines,
            }
    raise ValueError(f"Function '{func_name}' not found in source")


# ---------------------------------------------------------------------------
# 1b. Extract function signature from TypeScript source (regex-based)
# ---------------------------------------------------------------------------

TS_TYPE_MAP = {
    "number": "Int",
    "bigint": "Int",
    "boolean": "Bool",
    "string": "Str",
}

def _ts_params_to_info(param_names: list, param_types: list, func_name: str,
                       ret_ann: str) -> dict:
    """Build the common func_info dict from parsed TS pieces."""
    params = []
    for name, ts_ty in zip(param_names, param_types):
        params.append({
            "name": name,
            "annotation": TS_TYPE_MAP.get(ts_ty.strip(), "Int"),
        })
    # Signature-only source: never expose the body to the LLM.
    body_lines = f"function {func_name}({', '.join(param_names)}): {ret_ann or 'void'} {{ ... }}"
    return {
        "name": func_name,
        "params": params,
        "return_annotation": ret_ann,
        "source": body_lines,
    }


def extract_function_ts(source: str, func_name: str) -> dict:
    """Extract a TypeScript function signature by regex.

    Supports:
      export? function foo(a: number, b: string): number { ... }
      export? const foo = (a: number, b: string): number => { ... }
      export? const foo = function (a: number): number { ... }
    Only the signature is returned (no body), matching the Python path's
    policy of deriving specs from requirements, not code.
    """
    # --- Form 1: function declaration ---
    pat_fn = re.compile(
        r"(?:export\s+)?(?:async\s+)?function\s+" + re.escape(func_name) +
        r"\s*\(([^)]*)\)\s*(?::\s*([^{=>]+?)\s*)?\{",
        re.DOTALL,
    )
    m = pat_fn.search(source)
    if m:
        params_src, ret = m.group(1), (m.group(2) or "").strip()
        names, types = _split_ts_params(params_src)
        return _ts_params_to_info(names, types, func_name, ret)

    # --- Form 2: const arrow function ---
    pat_arrow = re.compile(
        r"(?:export\s+)?const\s+" + re.escape(func_name) +
        r"\s*=\s*(?:async\s*)?\(([^)]*)\)\s*(?::\s*([^{=>]+?)\s*)?=>",
        re.DOTALL,
    )
    m = pat_arrow.search(source)
    if m:
        params_src, ret = m.group(1), (m.group(2) or "").strip()
        names, types = _split_ts_params(params_src)
        return _ts_params_to_info(names, types, func_name, ret)

    # --- Form 3: const function expression ---
    pat_fexpr = re.compile(
        r"(?:export\s+)?const\s+" + re.escape(func_name) +
        r"\s*=\s*(?:async\s+)?function\s*\(([^)]*)\)\s*(?::\s*([^{=>]+?)\s*)?\{",
        re.DOTALL,
    )
    m = pat_fexpr.search(source)
    if m:
        params_src, ret = m.group(1), (m.group(2) or "").strip()
        names, types = _split_ts_params(params_src)
        return _ts_params_to_info(names, types, func_name, ret)

    raise ValueError(f"TypeScript function '{func_name}' not found in source")


def _split_ts_params(params_src: str):
    """Split a TS parameter list into (names, types). Handles optional
    markers, defaults and destructuring loosely; untyped params map to Int."""
    names, types = [], []
    for chunk in _split_top_level(params_src):
        chunk = chunk.strip()
        if not chunk:
            continue
        # drop modifiers like "readonly" / rest "..." keep the name intact
        chunk = re.sub(r"^(readonly\s+)", "", chunk)
        if ":" in chunk:
            name_part, ty_part = chunk.split(":", 1)
            name = name_part.strip().lstrip(".").lstrip("...").strip()
            ty = ty_part.split("=")[0].strip()
            # strip generic args and union tails for the coarse map
            ty_base = ty.split("<")[0].split("|")[0].strip()
        else:
            name = chunk.split("=")[0].strip().lstrip("...")
            ty_base = "number"  # untyped numeric default
        names.append(name)
        types.append(ty_base)
    return names, types


def _split_top_level(s: str):
    """Split a comma-separated TS parameter string at top level only
    (respecting (), [], {} nesting)."""
    parts, depth, cur = [], 0, []
    for ch in s:
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth -= 1
        if ch == "," and depth == 0:
            parts.append("".join(cur))
            cur = []
        else:
            cur.append(ch)
    parts.append("".join(cur))
    return parts


def _balanced_parens(src: str, pos: int) -> tuple:
    """Extract balanced-parenthesis content starting at src[pos] (must be '(').

    Returns (content_between_parens, index_of_closing_paren).
    Raises ValueError if parentheses are unbalanced.
    """
    if pos >= len(src) or src[pos] != "(":
        raise ValueError(f"Expected '(' at position {pos}, got {src[pos:pos+1]!r}")
    depth = 0
    for i in range(pos, len(src)):
        if src[i] == "(":
            depth += 1
        elif src[i] == ")":
            depth -= 1
            if depth == 0:
                return src[pos + 1:i], i
    raise ValueError(f"Unbalanced parentheses starting at position {pos}")


# ---------------------------------------------------------------------------
# 1c. Go
# ---------------------------------------------------------------------------

GO_TYPE_MAP = {
    "int": "Int", "int8": "Int", "int16": "Int", "int32": "Int", "int64": "Int",
    "uint": "Int", "uint8": "Int", "uint16": "Int", "uint32": "Int", "uint64": "Int",
    "float32": "Int", "float64": "Int",
    "bool": "Bool", "string": "Str",
}


def extract_function_go(source: str, func_name: str) -> dict:
    """Extract a Go function signature.

    Handles:
      func FuncName(a int, b int) int { ... }
      func FuncName(a, b int) (int, error) { ... }
    """
    pat = re.compile(
        r"func\s+" + re.escape(func_name) +
        r"\s*\(([^)]*)\)\s*(\([^)]*\)|[\w\[\]*.]+)?\s*\{",
        re.DOTALL,
    )
    m = pat.search(source)
    if not m:
        raise ValueError(f"Go function '{func_name}' not found in source")

    params_src = m.group(1).strip()
    ret_ann = (m.group(2) or "").strip()
    params = _parse_go_params(params_src)
    sig = f"func {func_name}({params_src}) {ret_ann} {{ ... }}"
    return {"name": func_name, "params": params, "return_annotation": ret_ann, "source": sig}


def _parse_go_params(params_src: str) -> list:
    """Parse Go parameter list, handling 'a, b int' grouped form."""
    params = []
    if not params_src.strip():
        return params
    for chunk in params_src.split(","):
        chunk = chunk.strip()
        if not chunk:
            continue
        parts = chunk.split()
        if len(parts) == 1:
            # Unnamed type or continuing from previous group
            params.append({"name": f"p{len(params)}", "annotation": GO_TYPE_MAP.get(parts[0], "Int")})
        else:
            # Last part is the type, all others are names
            ty = GO_TYPE_MAP.get(parts[-1], "Int")
            for name in parts[:-1]:
                params.append({"name": name, "annotation": ty})
    return params


# ---------------------------------------------------------------------------
# 1d. Java / Kotlin
# ---------------------------------------------------------------------------

JVM_TYPE_MAP = {
    "int": "Int", "long": "Int", "short": "Int", "byte": "Int",
    "float": "Int", "double": "Int",
    "boolean": "Bool", "Boolean": "Bool",
    "String": "Str", "string": "Str",
    "Integer": "Int", "Long": "Int", "Double": "Int", "Float": "Int",
    "Int": "Int", "Long": "Int",          # Kotlin
}


def extract_function_java(source: str, func_name: str) -> dict:
    """Extract a Java/Kotlin function/method signature.

    Handles:
      [modifiers] ReturnType funcName(Type a, Type b) { ... }   -- Java
      fun funcName(a: Type, b: Type): ReturnType { ... }        -- Kotlin
    """
    # Kotlin form
    pat_kt = re.compile(
        r"fun\s+" + re.escape(func_name) +
        r"\s*\(([^)]*)\)\s*(?::\s*([\w<>\[\]?.]+))?\s*\{",
        re.DOTALL,
    )
    m = pat_kt.search(source)
    if m:
        params = _parse_ts_style_params(m.group(1))
        ret = (m.group(2) or "").strip()
        sig = f"fun {func_name}({m.group(1).strip()}): {ret} {{ ... }}"
        return {"name": func_name, "params": params, "return_annotation": ret, "source": sig}

    # Java form
    pat_java = re.compile(
        r"(?:public|private|protected|static|final|synchronized|\s)*"
        r"([\w<>\[\]]+)\s+" + re.escape(func_name) +
        r"\s*\(([^)]*)\)\s*(?:throws\s+[\w,\s]+)?\s*\{",
        re.DOTALL,
    )
    m = pat_java.search(source)
    if not m:
        raise ValueError(f"Java/Kotlin function '{func_name}' not found in source")

    ret = m.group(1).strip()
    params = _parse_java_params(m.group(2))
    sig = f"{ret} {func_name}({m.group(2).strip()}) {{ ... }}"
    return {"name": func_name, "params": params, "return_annotation": ret, "source": sig}


def _parse_java_params(params_src: str) -> list:
    params = []
    for chunk in _split_top_level(params_src):
        chunk = re.sub(r"@\w+", "", chunk).strip()
        chunk = re.sub(r"\s+", " ", chunk)
        if not chunk:
            continue
        parts = chunk.split()
        if len(parts) >= 2:
            ty = JVM_TYPE_MAP.get(parts[-2].split("<")[0], "Int")
            name = parts[-1].strip(")")
            params.append({"name": name, "annotation": ty})
    return params


def _parse_ts_style_params(params_src: str) -> list:
    """Parse 'name: Type' style params (TypeScript / Kotlin)."""
    params = []
    for chunk in _split_top_level(params_src):
        chunk = chunk.strip()
        if not chunk:
            continue
        if ":" in chunk:
            name, ty = chunk.split(":", 1)
            ty_base = ty.strip().split("<")[0].split("?")[0].split("|")[0].strip()
            mapped = JVM_TYPE_MAP.get(ty_base) or TS_TYPE_MAP.get(ty_base) or "Int"
            params.append({"name": name.strip(), "annotation": mapped})
        else:
            params.append({"name": chunk.strip(), "annotation": "Int"})
    return params


# ---------------------------------------------------------------------------
# 1e. C# (also covers basic C)
# ---------------------------------------------------------------------------

CS_TYPE_MAP = {
    "int": "Int", "long": "Int", "short": "Int", "byte": "Int", "sbyte": "Int",
    "uint": "Int", "ulong": "Int", "ushort": "Int",
    "float": "Int", "double": "Int", "decimal": "Int",
    "bool": "Bool", "boolean": "Bool",
    "string": "Str", "String": "Str", "char": "Str",
}


def extract_function_cs(source: str, func_name: str) -> dict:
    """Extract a C# method signature.

    Handles:
      [modifiers] ReturnType MethodName(Type a, Type b) { ... }
      [modifiers] (Type a, Type b) MethodName(Type x, Type y) { ... }  ← tuple return
      [modifiers] ReturnType MethodName(Type a, Type b) => expr;
    """
    # Allow tuple return types like (int a, int b) by matching balanced parens
    # for the return type, or a plain word type.
    pat = re.compile(
        r"(?:(?:public|private|protected|internal|static|virtual|override|async)\s+)+"
        r"(\([^)]+\)|[\w<>\[\]?]+)\s+" + re.escape(func_name) +
        r"\s*\(([^)]*)\)\s*(?:=>|\n?\s*\{)",
        re.DOTALL,
    )
    m = pat.search(source)
    if not m:
        raise ValueError(f"C# method '{func_name}' not found in source")
    ret = m.group(1).strip()
    params = _parse_cs_params(m.group(2))
    sig = f"{ret} {func_name}({m.group(2).strip()}) {{ ... }}"
    return {"name": func_name, "params": params, "return_annotation": ret, "source": sig}


def _parse_cs_params(params_src: str) -> list:
    params = []
    for chunk in _split_top_level(params_src):
        chunk = re.sub(r"\[[\w,\s]*\]", "", chunk).strip()   # strip attributes
        chunk = re.sub(r"\s+", " ", chunk).strip()
        if not chunk:
            continue
        parts = chunk.split()
        if len(parts) >= 2:
            ty = CS_TYPE_MAP.get(parts[-2].split("<")[0].rstrip("?"), "Int")
            name = parts[-1].lstrip("@")
            params.append({"name": name, "annotation": ty})
    return params


# ---------------------------------------------------------------------------
# 1f. C / C++  (regex, covers common patterns)
# ---------------------------------------------------------------------------

C_TYPE_MAP = {
    "int": "Int", "long": "Int", "short": "Int", "char": "Int",
    "unsigned": "Int", "size_t": "Int", "ssize_t": "Int",
    "int8_t": "Int", "int16_t": "Int", "int32_t": "Int", "int64_t": "Int",
    "uint8_t": "Int", "uint16_t": "Int", "uint32_t": "Int", "uint64_t": "Int",
    "float": "Int", "double": "Int",
    "bool": "Bool", "_Bool": "Bool",
}


def extract_function_c(source: str, func_name: str) -> dict:
    """Extract a C/C++ function signature (declaration or definition).

    Handles common forms:
      ReturnType func_name(Type a, Type b) { ... }
      ReturnType func_name(Type a, Type b);
      static inline ReturnType func_name(...)
    Does NOT handle macro-based signatures or C++ templates with
    complex specialisations (those require a full AST parser).
    """
    # Strip C++ template prefix to avoid confusion
    pat = re.compile(
        r"(?:(?:static|inline|extern|__attribute__\s*\([^)]*\)|\w+)\s+)*"
        r"([\w*&:<>]+(?:\s*\*+)?)\s+" + re.escape(func_name) +
        r"\s*\(([^)]*)\)\s*(?:const\s*)?(?:noexcept\s*)?(?:override\s*)?(?:\{|;)",
        re.DOTALL,
    )
    m = pat.search(source)
    if not m:
        raise ValueError(f"C/C++ function '{func_name}' not found in source")
    ret = m.group(1).strip()
    params = _parse_c_params(m.group(2))
    sig = f"{ret} {func_name}({m.group(2).strip()}) {{ ... }}"
    return {"name": func_name, "params": params, "return_annotation": ret, "source": sig}


def _parse_c_params(params_src: str) -> list:
    params = []
    if params_src.strip() in ("void", ""):
        return params
    for chunk in _split_top_level(params_src):
        chunk = chunk.strip()
        if not chunk or chunk == "void":
            continue
        # Drop pointer/ref qualifiers for the name, keep base type
        chunk = re.sub(r"const\s+", "", chunk)
        chunk = re.sub(r"\s+", " ", chunk).strip()
        parts = chunk.split()
        if not parts:
            continue
        # Last token is the name (possibly with * or [] decorations)
        raw_name = parts[-1].lstrip("*&").rstrip("[]")
        # Base type is everything before the name
        base_ty = parts[0].lstrip("*")
        ty = C_TYPE_MAP.get(base_ty, "Int")
        params.append({"name": raw_name or f"p{len(params)}", "annotation": ty})
    return params


# ---------------------------------------------------------------------------
# 1g. Verilog / VHDL  (skeleton — extracts module ports as params)
# ---------------------------------------------------------------------------

def extract_module_verilog(source: str, module_name: str) -> dict:
    """Extract a Verilog module interface (input/output ports).

    Returns a func_info where:
    - params  = input ports
    - returns annotation = output port list as string
    - source  = reconstructed module header (signature only)

    NOTE: Verilog semantics are reactive/hardware, not sequential.
    The synthesised spec models the combinational or clocked behaviour
    as a UTP Design with pre = input constraints, post = output relation.
    For full sequential/temporal semantics use StateMachine synthesis.
    """
    pat = re.compile(
        r"module\s+" + re.escape(module_name) +
        r"\s*(?:#\([^)]*\))?\s*\(([^;]*)\)\s*;",
        re.DOTALL,
    )
    m = pat.search(source)
    if not m:
        raise ValueError(f"Verilog module '{module_name}' not found in source")

    port_body = m.group(1)
    inputs, outputs = [], []
    for line in port_body.splitlines():
        line = re.sub(r"//.*", "", line).strip().rstrip(",")
        if not line:
            continue
        if re.match(r"input\b", line):
            name = line.split()[-1].rstrip(";,")
            inputs.append({"name": name, "annotation": "Int"})
        elif re.match(r"output\b", line):
            name = line.split()[-1].rstrip(";,")
            outputs.append({"name": name, "annotation": "Int"})

    ret_str = ", ".join(v["name"] for v in outputs)
    sig = f"module {module_name}(inputs: {[v['name'] for v in inputs]}, outputs: {[v['name'] for v in outputs]})"
    return {"name": module_name, "params": inputs, "return_annotation": ret_str, "source": sig}


def extract_module_vhdl(source: str, entity_name: str) -> dict:
    """Extract a VHDL entity interface (generic/port declarations).

    Returns the same func_info format as the Verilog extractor.
    Port type mapping: std_logic/std_ulogic → Int (bit-level),
    integer/natural → Int, boolean → Bool.
    """
    vhdl_ty = {
        "std_logic": "Int", "std_ulogic": "Int",
        "std_logic_vector": "Int", "unsigned": "Int", "signed": "Int",
        "integer": "Int", "natural": "Int", "positive": "Int",
        "boolean": "Bool",
    }

    pat = re.compile(
        r"entity\s+" + re.escape(entity_name) + r"\s+is\s+port\s*\((.+?)\)\s*;",
        re.DOTALL | re.IGNORECASE,
    )
    m = pat.search(source)
    if not m:
        raise ValueError(f"VHDL entity '{entity_name}' not found in source")

    inputs, outputs = [], []
    for stmt in re.split(r";", m.group(1)):
        stmt = re.sub(r"--.*", "", stmt).strip()
        if not stmt:
            continue
        m2 = re.match(r"(\w+)\s*:\s*(in|out|inout)\s+([\w_]+)", stmt, re.IGNORECASE)
        if not m2:
            continue
        name, direction, ty_raw = m2.group(1), m2.group(2).lower(), m2.group(3).lower()
        ty = vhdl_ty.get(ty_raw, "Int")
        port = {"name": name, "annotation": ty}
        if direction == "in":
            inputs.append(port)
        else:
            outputs.append(port)

    ret_str = ", ".join(v["name"] for v in outputs)
    sig = f"entity {entity_name} port(in: {[v['name'] for v in inputs]}, out: {[v['name'] for v in outputs]})"
    return {"name": entity_name, "params": inputs, "return_annotation": ret_str, "source": sig}


# ---------------------------------------------------------------------------
# 1h. Rust
# ---------------------------------------------------------------------------

RUST_TYPE_MAP = {
    "i8": "Int", "i16": "Int", "i32": "Int", "i64": "Int", "i128": "Int", "isize": "Int",
    "u8": "Int", "u16": "Int", "u32": "Int", "u64": "Int", "u128": "Int", "usize": "Int",
    "f32": "Int", "f64": "Int",              # approximate floats as Int
    "bool": "Bool",
    "String": "Str", "&str": "Str", "str": "Str",
}


def _rust_base_type(ty: str) -> str:
    """Map a raw Rust type string to a UTP type annotation."""
    ty = ty.strip()
    # Result<T, _> / Option<T> -> T
    for wrapper in ("Result<", "Option<"):
        if ty.startswith(wrapper):
            inner = ty[len(wrapper):]
            # close matching '>' roughly: take up to first ',' at depth 0
            depth = 1
            out = []
            for ch in inner:
                if ch == "<":
                    depth += 1
                elif ch == ">":
                    depth -= 1
                    if depth == 0:
                        break
                elif ch == "," and depth == 1:
                    break
                out.append(ch)
            return _rust_base_type("".join(out))
    # strip lifetimes / references
    ty = ty.replace("&", "").strip()
    ty = ty.lstrip("'").strip()
    ty = ty.split("<")[0].strip()  # Vec<T> etc. fall back on base
    return RUST_TYPE_MAP.get(ty, "Int")


def extract_function_rust(source: str, func_name: str) -> dict:
    """Extract a Rust function signature by regex.

    Handles:
      pub fn name(a: i64, b: i64) -> (i64, i64) { ... }
      async fn name(...) -> Result<i64, Error> { ... }
      pub(crate) unsafe extern "C" fn name(...) { ... }
    Only the signature is returned (no body) — same spec-from-requirement
    policy as the other extractors.
    """
    pat = re.compile(
        r"(?:pub(?:\s*\([^)]*\))?\s+)?(?:async\s+)?(?:unsafe\s+)?(?:extern\s+\"[^\"]*\"\s*)?"
        r"fn\s+" + re.escape(func_name) +
        # generics: optional <'a, T: Bound>
        r"(?:\s*<[^>]*>)?\s*" +
        r"\(([^)]*)\)\s*(?:->\s*([^{]+?))?\s*\{",
        re.DOTALL,
    )
    m = pat.search(source)
    if not m:
        raise ValueError(f"Rust function '{func_name}' not found in source")

    params_src = m.group(1).strip()
    ret_ann = (m.group(2) or "").strip()

    params = []
    if params_src:
        for chunk in _split_top_level(params_src):
            chunk = chunk.strip()
            if not chunk or chunk == "&self" or chunk == "self" or chunk == "mut self":
                continue
            if ":" not in chunk:
                continue  # malformed piece; skip
            name, ty = chunk.split(":", 1)
            name = name.strip().replace("mut ", "").strip()
            params.append({"name": name, "annotation": _rust_base_type(ty)})

    sig = f"fn {func_name}({params_src}) -> {ret_ann or '()'} {{ ... }}"
    return {"name": func_name, "params": params, "return_annotation": ret_ann, "source": sig}


# ---------------------------------------------------------------------------
# 1i. Solidity smart contract  (regex-based)
# ---------------------------------------------------------------------------

SOL_TYPE_MAP = {
    # unsigned integers (all map to Int; unsigned constraint goes in pre)
    "uint": "Int", "uint256": "Int", "uint128": "Int", "uint64": "Int",
    "uint32": "Int", "uint16": "Int", "uint8": "Int",
    # signed integers
    "int": "Int", "int256": "Int", "int128": "Int", "int64": "Int",
    "int32": "Int", "int16": "Int", "int8": "Int",
    # address is a 20-byte integer
    "address": "Int",
    # bool
    "bool": "Bool",
    # variable-length string / bytes
    "string": "Str", "bytes": "Str",
}

_SOL_WIDE_BYTES = frozenset({"bytes32", "bytes16", "bytes8", "bytes4", "bytes2", "bytes1"})


def _sol_utp_ty(sol_type: str):
    """Map a Solidity type string to a UTP type (string or dict)."""
    t = sol_type.strip()
    # mapping(K => V)
    mm = re.match(r"mapping\s*\(\s*(.+?)\s*=>\s*(.+?)\s*\)$", t, re.IGNORECASE)
    if mm:
        return {"MapT": {"key": _sol_utp_ty(mm.group(1)), "val": _sol_utp_ty(mm.group(2))}}
    # Fixed-size bytes approximated as 256-bit integer
    if t in _SOL_WIDE_BYTES:
        return {"WInt": {"width": 256}}
    # Strip array suffix for type look-up
    base = re.split(r"\[", t)[0].strip()
    return SOL_TYPE_MAP.get(base, "Int")


def _sol_parse_params(params_src: str) -> list:
    """Parse a Solidity parameter list into UTP param dicts with 'ty' key."""
    params = []
    for chunk in _split_top_level(params_src):
        chunk = chunk.strip()
        if not chunk:
            continue
        # Strip Solidity data-location and visibility qualifiers on parameters
        chunk = re.sub(r"\b(memory|storage|calldata|payable|indexed)\b", "", chunk)
        chunk = re.sub(r"\s+", " ", chunk).strip()
        parts = chunk.split()
        if not parts:
            continue
        if len(parts) == 1:
            # Only type, unnamed parameter
            params.append({"name": f"p{len(params)}", "ty": _sol_utp_ty(parts[0])})
        else:
            # Everything except the last token is the type; last is the name.
            # For "mapping(addr => uint256) balances", re-joining all-but-last
            # reconstructs the full type string correctly.
            ty_str = " ".join(parts[:-1])
            name = parts[-1]
            params.append({"name": name, "ty": _sol_utp_ty(ty_str)})
    return params


def extract_function_sol(source: str, func_name: str) -> dict:
    """Extract a Solidity function signature.

    Handles:
      function name(type param, ...) [visibility] [mutability] [returns (type)] { ... }

    Returns func_info with keys: name, params (using 'ty'), return_annotation,
    source (signature only, no body), _lang, _security_notes.

    Type mapping:
      uint/uint256/... → Int   (unsigned — precondition ≥ 0 is added as security note)
      int/int256/...   → Int
      address          → Int   (20-byte integer)
      bool             → Bool
      string/bytes     → Str
      mapping(K => V)  → {"MapT": {"key": utp_ty(K), "val": utp_ty(V)}}
      bytes32/bytes16  → {"WInt": {"width": 256}}
      anything else    → Int
    """
    pat = re.compile(r"\bfunction\s+" + re.escape(func_name) + r"\s*\(", re.DOTALL)
    m = pat.search(source)
    if not m:
        raise ValueError(f"Solidity function '{func_name}' not found in source")

    paren_start = m.end() - 1          # index of opening '(' in source
    params_str, params_end = _balanced_parens(source, paren_start)

    # Modifiers/returns are between params ')' and the opening '{' or ';'
    after = source[params_end + 1:]
    header_rest = re.match(r"([^{;]*)", after, re.DOTALL).group(1)

    visibility_mods = re.findall(
        r"\b(public|private|internal|external|pure|view|payable)\b", header_rest
    )

    # Extract returns(...)
    ret_ann = ""
    rm = re.search(r"\breturns\s*\(", header_rest)
    if rm:
        ret_paren_in_rest = header_rest.index("(", rm.start())
        abs_paren = params_end + 1 + ret_paren_in_rest
        try:
            ret_ann, _ = _balanced_parens(source, abs_paren)
            ret_ann = ret_ann.strip()
        except ValueError:
            ret_ann = ""

    params = _sol_parse_params(params_str)

    # Build security notes
    security_notes: list = []
    if "payable" in visibility_mods:
        security_notes.append(
            "Function is payable: it can receive Ether — verify msg.value handling."
        )
    if "external" in visibility_mods:
        security_notes.append(
            "Function is external: exposed to all external callers"
            " — validate inputs and guard against reentrancy."
        )
    elif "public" in visibility_mods:
        security_notes.append(
            "Function is public: exposed to external callers — validate all inputs."
        )
    # Warn on uint params (potential underflow when subtracted)
    for chunk in _split_top_level(params_str):
        chunk = re.sub(r"\b(memory|storage|calldata|payable|indexed)\b", "", chunk).strip()
        chunk = re.sub(r"\s+", " ", chunk)
        parts = chunk.split()
        if not parts:
            continue
        sol_ty = parts[0]
        pname = parts[-1] if len(parts) >= 2 else f"p{len(security_notes)}"
        if re.match(r"^uint", sol_ty):
            security_notes.append(
                f"Parameter '{pname}' is unsigned (uint):"
                " add a precondition to prevent underflow on subtraction."
            )

    vis_str = " ".join(visibility_mods)
    ret_str = f" returns ({ret_ann})" if ret_ann else ""
    sig = f"function {func_name}({params_str.strip()}) {vis_str}{ret_str} {{ ... }}".strip()

    return {
        "name": func_name,
        "params": params,
        "return_annotation": ret_ann,
        "source": sig,
        "_lang": "sol",
        "_security_notes": security_notes,
    }


# ---------------------------------------------------------------------------
# Universal dispatcher
# ---------------------------------------------------------------------------

LANG_EXT_MAP = {
    ".py":   ("python",     extract_function),
    ".ts":   ("typescript", extract_function_ts),
    ".tsx":  ("typescript", extract_function_ts),
    ".js":   ("typescript", extract_function_ts),   # JS treated as untyped TS
    ".go":   ("go",         extract_function_go),
    ".rs":   ("rust",       extract_function_rust),
    ".java": ("java",       extract_function_java),
    ".kt":   ("kotlin",     extract_function_java),  # Kotlin uses same extractor
    ".cs":   ("csharp",     extract_function_cs),
    ".c":    ("c",          extract_function_c),
    ".cpp":  ("cpp",        extract_function_c),
    ".cc":   ("cpp",        extract_function_c),
    ".cxx":  ("cpp",        extract_function_c),
    ".h":    ("c",          extract_function_c),
    ".hpp":  ("cpp",        extract_function_c),
    ".v":    ("verilog",    extract_module_verilog),
    ".sv":   ("verilog",    extract_module_verilog),
    ".vhd":  ("vhdl",       extract_module_vhdl),
    ".vhdl": ("vhdl",       extract_module_vhdl),
    ".sol":  ("sol",        extract_function_sol),
}


def extract_any(file_path: str, func_name: str) -> dict:
    """Auto-detect language from file extension and extract the signature."""
    import pathlib
    ext = pathlib.Path(file_path).suffix.lower()
    if ext not in LANG_EXT_MAP:
        raise ValueError(
            f"Unsupported file extension '{ext}'. "
            f"Supported: {', '.join(LANG_EXT_MAP)}"
        )
    lang, extractor = LANG_EXT_MAP[ext]
    source = open(file_path, encoding="utf-8", errors="replace").read()
    info = extractor(source, func_name)
    info["_lang"] = lang
    return info


# ---------------------------------------------------------------------------
# E3a: Function body extraction (for impl-side synthesis)
# ---------------------------------------------------------------------------

def extract_function_body(file_path: str, func_name: str) -> str:
    """Extract the full function source text (signature + body) from a file.

    Python uses the AST for precise line ranges. Other languages use a
    balanced-brace scan starting from the signature line.
    Returns the raw source text, preserving indentation.
    """
    import pathlib
    source = open(file_path, encoding="utf-8", errors="replace").read()
    ext = pathlib.Path(file_path).suffix.lower()
    lines = source.splitlines()

    if ext == ".py":
        try:
            tree = ast.parse(source)
            for node in ast.walk(tree):
                if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)) \
                        and node.name == func_name:
                    start = node.lineno - 1
                    end   = node.end_lineno
                    return "\n".join(lines[start:end])
        except SyntaxError:
            pass
        raise ValueError(f"Python function '{func_name}' not found in {file_path}")

    # Non-Python: find signature line then scan balanced braces.
    sig_pats = [
        re.compile(r"(?:pub(?:\s*\([^)]*\))?\s+)?(?:async\s+)?(?:unsafe\s+)?"
                   r"(?:extern\s*\"[^\"]*\"\s*)?fn\s+" + re.escape(func_name) + r"\b"),
        re.compile(r"(?:export\s+)?(?:async\s+)?function\s+" + re.escape(func_name) + r"\s*\("),
        re.compile(r"(?:export\s+)?const\s+" + re.escape(func_name)
                   + r"\s*=\s*(?:async\s*)?\("),
        re.compile(r"\bfunc\s+" + re.escape(func_name) + r"\s*\("),
        re.compile(r"\bfun\s+" + re.escape(func_name) + r"\s*\("),
        re.compile(r"(?:(?:public|private|protected|internal|static|final|override"
                   r"|async|virtual|synchronized)\s+)*[\w<>\[\]?]+\s+"
                   + re.escape(func_name) + r"\s*\("),
    ]
    sig_idx = None
    for idx, line in enumerate(lines):
        for pat in sig_pats:
            if pat.search(line):
                sig_idx = idx
                break
        if sig_idx is not None:
            break
    if sig_idx is None:
        raise ValueError(f"Function '{func_name}' not found in {file_path}")
    depth, end_idx, found_open = 0, sig_idx, False
    for i in range(sig_idx, len(lines)):
        for ch in lines[i]:
            if ch == '{':
                depth += 1
                found_open = True
            elif ch == '}':
                depth -= 1
        if found_open and depth == 0:
            end_idx = i
            break
    return "\n".join(lines[sig_idx:end_idx + 1])

# ---------------------------------------------------------------------------
# E3: Docstring / leading-comment extraction
# ---------------------------------------------------------------------------

def extract_docstring(source: str, func_name: str, lang: str = "auto") -> str:
    """Extract the docstring or leading comment block for func_name in source.

    Python: uses ast.get_docstring (robust).
    For ts/js/go/java/kotlin/cs/c/cpp/rust/verilog/vhdl: grabs the
    /** ... */ block or consecutive // or # lines immediately before the
    function signature line. Returns stripped text, or '' when nothing found.
    lang may be 'auto' (inferred from presence of def/fn/func keywords).
    """
    _lang = lang
    if _lang == "auto":
        if re.search(r"(?m)^(?:async\s+)?def\s+" + re.escape(func_name) + r"\s*\(", source):
            _lang = "python"
        else:
            _lang = "other"

    if _lang == "python":
        try:
            tree = ast.parse(source)
            for node in ast.walk(tree):
                if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)) \
                        and node.name == func_name:
                    doc = ast.get_docstring(node)
                    return doc.strip() if doc else ""
        except SyntaxError:
            pass
        return ""

    # Non-Python: find the signature line then scan backward for comment block.
    lines = source.splitlines()
    sig_pats = [
        re.compile(r"(?:pub(?:\([^)]*\))?\s+)?(?:async\s+)?(?:unsafe\s+)?"
                   r"(?:extern\s*\"[^\"]*\"\s*)?fn\s+" + re.escape(func_name) + r"\b"),
        re.compile(r"(?:export\s+)?(?:async\s+)?function\s+" + re.escape(func_name) + r"\s*\("),
        re.compile(r"(?:export\s+)?const\s+" + re.escape(func_name) + r"\s*=\s*(?:async\s*)?\("),
        re.compile(r"\bfunc\s+" + re.escape(func_name) + r"\s*\("),
        re.compile(r"\bfun\s+" + re.escape(func_name) + r"\s*\("),
        re.compile(r"\b" + re.escape(func_name) + r"\s*\([^)]*\)\s*(?:\{|;|=>|throws)"),
    ]
    sig_idx = None
    for idx, line in enumerate(lines):
        for pat in sig_pats:
            if pat.search(line):
                sig_idx = idx
                break
        if sig_idx is not None:
            break
    if sig_idx is None:
        return ""

    i = sig_idx - 1
    if i >= 0 and lines[i].strip() == "":
        i -= 1          # skip one blank line between comment and signature

    # Case 1: block comment ending with */
    if i >= 0 and lines[i].strip().endswith("*/"):
        raw, j = [], i
        while j >= 0:
            stripped = lines[j].strip()
            raw.insert(0, stripped)
            if "/*" in stripped:
                break
            j -= 1
        collected = []
        for ln in raw:
            ln = re.sub(r"^/\*+!?\s*", "", ln)
            ln = re.sub(r"\s*\*+/$", "", ln)
            ln = re.sub(r"^\*+\s?", "", ln)
            if ln.strip():
                collected.append(ln.strip())
        return "\n".join(collected).strip()

    # Case 2: consecutive // or # lines
    collected = []
    while i >= 0:
        stripped = lines[i].strip()
        if stripped.startswith("//"):
            collected.insert(0, re.sub(r"^//+!?\s*", "", stripped).strip())
            i -= 1
        elif stripped.startswith("#") and not stripped.startswith("#!"):
            collected.insert(0, re.sub(r"^#+\s?", "", stripped).strip())
            i -= 1
        else:
            break
    return "\n".join(collected).strip()


# ---------------------------------------------------------------------------
# E4: Fake-LLM canned spec (returned when UTP_FAKE_LLM=1; no relay call).
# Mirrors examples/transfer_req_spec.json and is known to check-pass.
# ---------------------------------------------------------------------------
_FAKE_LLM_TRANSFER_SPEC: dict = {
    "name": "transfer",
    "params": [
        {"name": "from_balance", "ty": "Int"},
        {"name": "to_balance",   "ty": "Int"},
        {"name": "amount",        "ty": "Int"},
    ],
    "returns": [
        {"name": "new_from", "ty": "Int"},
        {"name": "new_to",   "ty": "Int"},
    ],
    "pre": {"And": [
        {"Cmp": {"lhs": {"Var": "from_balance"}, "op": "Ge", "rhs": {"IntLit": 0}}},
        {"Cmp": {"lhs": {"Var": "to_balance"},   "op": "Ge", "rhs": {"IntLit": 0}}},
        {"Cmp": {"lhs": {"Var": "amount"},       "op": "Ge", "rhs": {"IntLit": 0}}},
        {"Cmp": {"lhs": {"Var": "amount"},       "op": "Le", "rhs": {"Var": "from_balance"}}},
    ]},
    "post": {"And": [
        {"Cmp": {"lhs": {"PrimedVar": "new_from"}, "op": "Eq",
                 "rhs": {"Sub": [{"Var": "from_balance"}, {"Var": "amount"}]}}},
        {"Cmp": {"lhs": {"PrimedVar": "new_to"},   "op": "Eq",
                 "rhs": {"Add": [{"Var": "to_balance"}, {"Var": "amount"}]}}},
        {"Cmp": {"lhs": {"PrimedVar": "new_from"}, "op": "Ge", "rhs": {"IntLit": 0}}},
        {"Cmp": {"lhs": {"PrimedVar": "new_to"},   "op": "Ge", "rhs": {"IntLit": 0}}},
    ]},
    "invariants": [
        {"Cmp": {"lhs": {"PrimedVar": "new_from"}, "op": "Ge", "rhs": {"IntLit": 0}}},
        {"Cmp": {"lhs": {"PrimedVar": "new_to"},   "op": "Ge", "rhs": {"IntLit": 0}}},
    ],
}

# ---------------------------------------------------------------------------
# LLM configuration — loaded once at startup
# Priority (highest first):
#   1. .utp-config.json  (project root or home dir)
#   2. Environment variables: UTP_API_BASE, UTP_MODEL, UTP_API_KEY
#   3. Legacy .anthropic-key file for the key
#   4. Built-in defaults (OpenAI-compatible endpoint)
#
# .utp-config.json format:
#   { "llm": { "api_base": "...", "api_key": "...", "model": "...", "timeout": 120 },
#     "tools": { "z3_path": "...", "lean_path": "..." } }
# ---------------------------------------------------------------------------

def _load_utp_config() -> dict:
    """Load .utp-config.json from project root or home dir, return dict (empty if missing)."""
    here = os.path.dirname(os.path.abspath(__file__))
    candidates = [
        os.path.join(here, ".utp-config.json"),
        os.path.join(os.path.expanduser("~"), ".utp-config.json"),
    ]
    for path in candidates:
        if os.path.isfile(path):
            try:
                return json.loads(open(path, encoding="utf-8").read())
            except Exception:
                pass
    return {}

_UTP_CONFIG = _load_utp_config()


def _verify_exe() -> Path:
    """Locate the utp-verify binary (release preferred, debug fallback).
    Cross-platform: .exe on Windows, no extension on Linux/macOS.
    Returns the path regardless of whether it exists (callers check .exists()).
    """
    here = Path(__file__).resolve().parent
    exe_name = "utp-verify.exe" if os.name == "nt" else "utp-verify"
    for profile in ("release", "debug"):
        cand = here / "utp-verify" / "target" / profile / exe_name
        if cand.exists():
            return cand
    return here / "utp-verify" / "target" / "release" / exe_name

# API base URL — .utp-config.json > env var > default
API_BASE = (
    (_UTP_CONFIG.get("llm") or {}).get("api_base")
    or os.environ.get("UTP_API_BASE")
    or "https://api.openai.com/v1/chat/completions"
)

# Model — .utp-config.json > env var > default
API_MODEL = (
    (_UTP_CONFIG.get("llm") or {}).get("model")
    or os.environ.get("UTP_MODEL")
    or "gpt-4o"
)

# Timeout
API_TIMEOUT = int(
    (_UTP_CONFIG.get("llm") or {}).get("timeout")
    or os.environ.get("UTP_TIMEOUT", "120")
)


def _relay_error(e: "requests.HTTPError") -> str:  # type: ignore[name-defined]
    """Translate HTTP errors into actionable messages instead of raw abort."""
    sc = e.response.status_code
    if sc == 401:
        return (
            f"Relay returned HTTP 401 (Unauthorized). "
            f"Your API key is missing or invalid.\n"
            f"  Fix: add a valid key to .anthropic-key (or .utp-config.json → llm.api_key)."
        )
    if sc == 403:
        return (
            f"Relay returned HTTP 403 (Forbidden). "
            f"Your key lacks access to model '{API_MODEL}'.\n"
            f"  Fix: check quota/model access in your API provider dashboard."
        )
    if sc == 429:
        return (
            f"Relay returned HTTP 429 (Rate limit). "
            f"Too many requests or quota exhausted.\n"
            f"  Fix: wait a moment and retry, or check your usage limits."
        )
    return f"Relay returned HTTP {sc}: {e.response.text[:400]}"

SYSTEM_PROMPT = """You are a formal methods expert specialising in UTP (Unifying Theories of Programming).
Given a function signature and a natural-language requirement, you produce a UTP Design as JSON.

The Design JSON schema:
{
  "name": "<function name>",
  "params":     [{"name": "<var>", "ty": <Ty>}],
  "returns":    [{"name": "<var>", "ty": <Ty>}],
  "pre":        <Pred>,
  "post":       <Pred>,
  "invariants": [<Pred>, ...],
  "frame":      ["<var>", ...]   (optional — vars this design MAY modify; unmentioned params/returns keep their pre-state value)
}

── Ty values ───────────────────────────────────────────────────────────────
  "Int" | "Bool" | "Float" | "Str" | "Char"
  {"WInt": {"width": 8|16|32|64}}          fixed-width wrapping integer
  {"List":   <Ty>}                          sequence / array
  {"Option": <Ty>}                          nullable value
  {"ResultT":{"ok":<Ty>,"err":<Ty>}}       Result / Either
  {"Tuple":  {"fields":[<Ty>,...]}}         product type
  {"EnumT":  {"name":"<Name>"}}             named enumeration
  {"StructT":{"name":"<Name>"}}             named record
  {"MapT":   {"key":<Ty>,"val":<Ty>}}      dictionary / hash-map  (Z3 Array)
  {"SetT":   {"elem":<Ty>}}                 set  (Z3 Array Bool)

── Pred schema ─────────────────────────────────────────────────────────────
  "True" | "False"
  {"Cmp":          {"lhs":<Expr>,"op":"Eq"|"Ne"|"Lt"|"Le"|"Gt"|"Ge","rhs":<Expr>}}
  {"And":          [<Pred>, ...]}
  {"Or":           [<Pred>, ...]}
  {"Not":           <Pred>}
  {"Implies":      [<Pred>, <Pred>]}
  {"StrContains":  {"haystack":<Expr>,"needle":<Expr>}}
  {"StrPrefix":    {"prefix":<Expr>,"s":<Expr>}}
  {"StrSuffix":    {"suffix":<Expr>,"s":<Expr>}}
  {"SeqContains":  {"seq":<Expr>,"elem":<Expr>}}
  {"ForAll":       {"var":"<v>","bound":<Expr>,"body":<Pred>}}   bounded ∀v∈[0..bound)
  {"Exists":       {"var":"<v>","bound":<Expr>,"body":<Pred>}}   bounded ∃v∈[0..bound)
  {"IsSome":       {"opt":<Expr>}}
  {"IsNone":       {"opt":<Expr>}}
  {"IsOk":         {"res":<Expr>}}
  {"IsErr":        {"res":<Expr>}}
  -- Map predicates (sentinel is the "absent" marker, e.g. 0 for Int-valued maps) --
  {"MapHasKey":    {"map":<Expr>,"key":<Expr>,"sentinel":<Expr>}}
  {"MapHasKey":    {"map":<Expr>,"key":<Expr>,"sentinel":<Expr>,"bound":<Expr>}}
                    bound: expand over keys [0..n) as finite disjunction, quantifier-free
  {"MapEmpty":     {"map":<Expr>,"sentinel":<Expr>}}
  {"MapForAll":    {"map":<Expr>,"key_var":"<k>","sentinel":<Expr>,"body":<Pred>,
                    "bound":<Expr>?}}   bound: expand over keys [0..n) quantifier-free
  {"MapExists":    {"map":<Expr>,"key_var":"<k>","sentinel":<Expr>,"body":<Pred>,
                    "bound":<Expr>?}}
  -- Set predicates --
  {"SetContains":  {"set":<Expr>,"elem":<Expr>}}
  {"SetSubset":    {"sub":<Expr>,"sup":<Expr>,"bound":<Expr>?}}
  {"SetEmpty":     {"set":<Expr>,"bound":<Expr>?}}
  {"SetExists":    {"set":<Expr>,"elem_var":"<k>","body":<Pred>,"bound":<Expr>?}}

── Expr schema ─────────────────────────────────────────────────────────────
  {"Var":        "<name>"}           pre-state variable
  {"PrimedVar":  "<name>"}           post-state variable (value AFTER the call)
  {"IntLit":     <integer>}
  {"BigLit":     "<decimal string>"} arbitrary-precision integer (e.g. uint256 bounds)
  {"FloatLit":   <float>}
  {"BoolLit":    true|false}
  {"StrLit":     "<string>"}
  {"CharLit":    "<char>"}
  {"Add":[<E>,<E>]}, {"Sub":[...]}, {"Mul":[...]}, {"Div":[...]}, {"Mod":[...]}, {"Neg":<E>}
  {"IntDiv":[<E>,<E>]}               Euclidean integer division
  {"Abs":<E>}, {"Floor":<E>}, {"Ceil":<E>}
  {"StrLen":<E>}, {"StrConcat":[<E>,<E>]}, {"StrIndexOf":[<E>,<E>]},
  {"StrSubstr":[<E>,<E>,<E>]}, {"StrReplace":[<E>,<E>,<E>]}, {"StrAt":{"s":<E>,"i":<E>}}
  {"SeqLen":<E>}, {"SeqNth":[<E>,<E>]}, {"SeqConcat":[<E>,<E>]}
  {"BitAnd":[<E>,<E>]}, {"BitOr":[<E>,<E>]}, {"BitXor":[<E>,<E>]},
  {"Shl":[<E>,<E>]}, {"Shr":[<E>,<E>]}
  {"TupleLit":   {"elems":[<E>,...]}}
  {"TupleGet":   {"tup":<E>,"index":<integer>}}
  {"OkVal":<E>}, {"ErrVal":<E>}
  {"EnumVal":    {"ty":"<Name>","variant":"<Variant>"}}
  {"FieldGet":   {"rec":<E>,"field":"<field>"}}
  -- Map/Set operations --
  {"MapGet":     {"map":<E>,"key":<E>}}
  {"MapSet":     {"map":<E>,"key":<E>,"val":<E>}}
  {"MapDelete":  {"map":<E>,"key":<E>,"sentinel":<E>}}
  {"SetAdd":     {"set":<E>,"elem":<E>}}
  {"SetRemove":  {"set":<E>,"elem":<E>}}

── Rules ───────────────────────────────────────────────────────────────────
- Use Int arithmetic for integer values; Float for real-number values.
- Post-state values use PrimedVar; pre-state values use Var.
- For MapT/SetT: choose a sentinel (conventionally 0 for Int-valued maps, "" for Str).
  MapForAll key_var and MapExists key_var are SMT bound variables — give them a fresh name
  that does NOT clash with any param/return name (e.g. "k_", "uid_", "i_").
- Keep the spec minimal: capture essential correctness, not implementation details.
- Invariants are properties that must hold after every call.  Always include safety
  invariants (non-negativity, bounds) implied by the requirement.
- Return variable NAMES must mirror the semantic outcome (e.g. for a transfer,
  return vars may be named after the params they update).
- Output ONLY valid JSON, no markdown fences, no explanation.
"""

INTENT_SYSTEM_PROMPT = """You are a software engineer reading a function.
Your job: write ONE sentence describing what this function is SUPPOSED to do,
based on its name, parameters, return values, and body.
The sentence must be a natural-language requirement usable as a formal spec
input, e.g.:
  "Transfers amount from from_balance to to_balance; neither balance goes negative."
Output ONLY that sentence, no JSON, no explanation, no prefix."""


PROJECT_SYSTEM_PROMPT = """You are a senior software architect reviewing an unfamiliar repository.
You receive: the project's directory tree (function signatures only, NO bodies),
any README/package manifest text, and per-function summary counts.

Return STRICT JSON, nothing else, with exactly these keys:
{
  "project_summary": "one or two sentences: what this project IS and does",
  "modules": [{"name": "auth", "purpose": "issues and validates session tokens"}],
  "function_assignments": {"auth::issue_token": {"module": "auth", "priority": "critical"}}
}
Rules:
- function_assignments keys are "<file_rel>::<func_name>" exactly as given in the input.
- priority is "critical" for money/auth/state-migration/safety paths, else "normal".
- If a function's signature does not fit any module you can infer from names,
  README, or directory semantics, still assign your best guess module but mark
  priority "normal" and add key "orphan": true to that entry.
- Never invent files or functions not listed."""


def infer_project(manifest: dict, api_key: str) -> dict:
    """Project-level understanding pass (one LLM call).

    Input `manifest` is directory tree + README excerpt + function SIGNATURES
    only — function bodies are never sent, mirroring the spec-synthesis rule.
    Returns parsed JSON: project_summary, modules[], function_assignments{}.
    Falls back to a degraded single-module result when no key/relay.
    """
    import requests

    if os.environ.get("UTP_FAKE_LLM") == "1":
        return {
            "project_summary": manifest.get("readme_excerpt")
            or "Application under formal audit.",
            "modules": [{"name": "app", "purpose": "application logic"}],
            "function_assignments": {
                fid: {"module": "app", "priority": "normal"}
                for fid in manifest.get("function_ids", [])
            },
        }

    user_msg = (
        "Project root: " + manifest.get("project_root", "?") + "\n\n"
        "Directory tree (signatures only):\n"
        + manifest.get("tree_text", "") + "\n\n"
        "README / manifest excerpt:\n"
        + (manifest.get("readme_excerpt") or "(none found)") + "\n\n"
        "Function ids to assign:\n"
        + "\n".join(manifest.get("function_ids", []))
    )

    fallback = {
        "project_summary": "Application under formal audit.",
        "modules": [{"name": "app", "purpose": "unclassified"}],
        "function_assignments": {
            fid: {"module": "app", "priority": "normal"}
            for fid in manifest.get("function_ids", [])
        },
    }
    try:
        resp = requests.post(
            API_BASE,
            headers={
                "Content-Type": "application/json",
                "Authorization": f"Bearer {api_key}",
            },
            json={
                "model": API_MODEL,
                "messages": [
                    {"role": "system", "content": PROJECT_SYSTEM_PROMPT},
                    {"role": "user", "content": user_msg},
                ],
            },
            timeout=API_TIMEOUT,
        )
        resp.raise_for_status()
        text = (resp.json().get("choices") or [{}])[0] \
            .get("message", {}).get("content", "").strip()
        if text.startswith("```"):
            text = "\n".join(text.split("\n")[1:])
        if text.endswith("```"):
            text = "\n".join(text.split("\n")[:-1])
        data = json.loads(text)
        if isinstance(data, dict) and "project_summary" in data:
            return data
    except Exception as e:
        print(f"  project inference relay unavailable ({e}); using fallback")
    return fallback


def infer_intent(func_info: dict, func_body: str, api_key: str,
                 module_ctx: str = "") -> str:
    """Read the function body and infer a one-sentence requirement via LLM.

    Used by --infer-intent when no --req and no docstring is available.
    The body IS sent to the LLM here (intent reading), but the subsequent
    spec synthesis still only receives the signature — the body never
    reaches the spec prompt. On relay failure a generic fallback sentence
    is returned so the pipeline can continue.
    """
    import requests

    if os.environ.get("UTP_FAKE_LLM") == "1":
        return f"Computes the result of {func_info['name']} correctly on valid inputs."

    lang = func_info.get("_lang", "python")
    ctx_line = (f"Project context: {module_ctx}\n" if module_ctx else "")
    user_msg = (
        f"{ctx_line}"
        f"Language: {lang}\n"
        f"Function signature:\n{func_info['source']}\n\n"
        f"Function body:\n{func_body}\n\n"
        "What is this function supposed to do? One sentence."
    )
    try:
        resp = requests.post(
            API_BASE,
            headers={
                "Content-Type": "application/json",
                "Authorization": f"Bearer {api_key}",
            },
            json={
                "model": API_MODEL,
                "messages": [
                    {"role": "system", "content": INTENT_SYSTEM_PROMPT},
                    {"role": "user", "content": user_msg},
                ],
            },
            timeout=API_TIMEOUT,
        )
        resp.raise_for_status()
        body = resp.json()
        text = (body.get("choices") or [{}])[0] \
            .get("message", {}).get("content", "").strip()
        if text.startswith("```"):
            text = "\n".join(text.split("\n")[1:])
        if text.endswith("```"):
            text = "\n".join(text.split("\n")[:-1])
        if text:
            return text.strip()
    except Exception as e:
        print(f"  intent inference relay unavailable ({e}); using fallback")
    return f"Performs {func_info['name']} correctly on valid inputs."

def synthesize_spec(func_info: dict, requirement: str, api_key: str) -> dict:
    import requests

    # Fake-LLM offline mode (UTP_FAKE_LLM=1): return canned spec, no relay call.
    if os.environ.get("UTP_FAKE_LLM") == "1":
        return copy.deepcopy(_FAKE_LLM_TRANSFER_SPEC)

    _sol_appendix = ""
    if func_info.get("_lang") == "sol":
        notes = func_info.get("_security_notes", [])
        notes_text = "\n".join(f"- {n}" for n in notes) if notes else "(none)"
        _sol_appendix = (
            f"\n\nSecurity notes:\n{notes_text}"
            "\n\nImportant    : Solidity uint types are unsigned (\u2265 0);"
            " integer overflow wraps at 2^256."
            "\nAdd preconditions ensuring no overflow where amounts are added."
            "\nAdd an invariant that balances remain non-negative."
        )

    user_msg = f"""Python function:
```python
{func_info['source']}
```

Parameters: {json.dumps(func_info['params'])}
Return annotation: {func_info['return_annotation']}

Requirement: {requirement}{_sol_appendix}

Produce the UTP Design JSON for this function."""

    try:
        resp = requests.post(
            API_BASE,
            headers={
                "Content-Type": "application/json",
                "Authorization": f"Bearer {api_key}",
            },
            json={
                "model": API_MODEL,
                "messages": [
                    {"role": "system", "content": SYSTEM_PROMPT},
                    {"role": "user", "content": user_msg},
                ],
            },
            timeout=API_TIMEOUT,
        )
        resp.raise_for_status()
        body = resp.json()
    except requests.HTTPError as e:
        raise SystemExit(_relay_error(e))
    except requests.RequestException as e:
        raise SystemExit(f"Could not reach relay at {API_BASE}: {e}")

    content = (body.get("choices") or [{}])[0] \
        .get("message", {}).get("content", "")
    raw = content.strip()
    if not raw:
        raise SystemExit(f"Empty response from relay: {json.dumps(body)[:500]}")
    # Strip markdown fences if model added them despite instructions
    if raw.startswith("```"):
        raw = "\n".join(raw.split("\n")[1:])
    if raw.endswith("```"):
        raw = "\n".join(raw.split("\n")[:-1])
    return json.loads(raw)


def synthesize_spec_verified(func_info: dict, requirement: str, api_key: str,
                              z3_path: str = "", max_rounds: int = 3) -> dict:
    """Synthesise a spec then verify it with Z3, retrying up to max_rounds times.

    Returns the spec dict with an extra '_verified': bool field.
    On each failure the Z3 error details are fed back to the LLM as a
    continuation of the same conversation (not a fresh request).
    """
    import requests

    # Fake-LLM offline mode (UTP_FAKE_LLM=1): return canned spec, no relay call.
    if os.environ.get("UTP_FAKE_LLM") == "1":
        spec = copy.deepcopy(_FAKE_LLM_TRANSFER_SPEC)
        spec["_verified"] = True
        # Run completeness check on the canned spec so _complete flag is set.
        vexe_fake = _verify_exe()
        if vexe_fake.exists():
            eff_z3 = z3_path or os.environ.get("UTP_Z3", "z3")
            env_fake = os.environ.copy()
            env_fake["UTP_Z3"] = eff_z3
            with tempfile.NamedTemporaryFile(suffix=".json", delete=False,
                                             mode="w", encoding="utf-8") as _tf:
                json.dump(spec, _tf)
                _tp = _tf.name
            try:
                _cr = subprocess.run(
                    [str(vexe_fake), "complete", "--spec", _tp,
                     "--output", "json", "--no-cache"],
                    capture_output=True, encoding="utf-8", errors="replace",
                    env=env_fake, timeout=60,
                )
                spec["_complete"] = (_cr.returncode == 0)
            except Exception:
                spec["_complete"] = False
            finally:
                try:
                    os.unlink(_tp)
                except OSError:
                    pass
        else:
            spec["_complete"] = False
        return spec

    verify_exe = _verify_exe()

    effective_z3 = z3_path or os.environ.get("UTP_Z3", "z3")

    # Build initial message list
    user_msg = (
        f"Python function:\n```python\n{func_info['source']}\n```\n\n"
        f"Parameters: {json.dumps(func_info['params'])}\n"
        f"Return annotation: {func_info['return_annotation']}\n\n"
        f"Requirement: {requirement}\n\n"
        "Produce the UTP Design JSON for this function."
    )
    messages = [
        {"role": "system", "content": SYSTEM_PROMPT},
        {"role": "user",   "content": user_msg},
    ]

    last_design = None
    for round_num in range(1, max_rounds + 1):
        # Call LLM
        try:
            resp = requests.post(
                API_BASE,
                headers={"Content-Type": "application/json",
                         "Authorization": f"Bearer {api_key}"},
                json={"model": API_MODEL, "messages": messages},
                timeout=API_TIMEOUT,
            )
            resp.raise_for_status()
            body = resp.json()
        except requests.HTTPError as e:
            raise SystemExit(_relay_error(e))
        except Exception as e:
            raise SystemExit(f"Relay error (round {round_num}): {e}")

        raw = (body.get("choices") or [{}])[0].get("message", {}).get("content", "").strip()
        if not raw:
            raise SystemExit(f"Empty LLM response (round {round_num})")
        if raw.startswith("```"):
            raw = "\n".join(raw.split("\n")[1:])
        if raw.endswith("```"):
            raw = "\n".join(raw.split("\n")[:-1])

        # Append assistant reply to conversation history
        messages.append({"role": "assistant", "content": raw})

        try:
            design = json.loads(raw)
        except json.JSONDecodeError as e:
            details = f"JSON parse error: {e}"
            messages.append({"role": "user",
                              "content": f"The spec failed Z3 consistency check with these errors:\n{details}\n\nPlease fix the spec and return corrected JSON only."})
            continue

        design = normalise_design(design)
        last_design = design

        # Write to temp file and run Z3 check
        if not verify_exe.exists():
            # Can't check, return as-is
            design["_verified"] = False
            return design

        env = os.environ.copy()
        env["UTP_Z3"] = effective_z3
        with tempfile.NamedTemporaryFile(suffix=".json", delete=False,
                                         mode="w", encoding="utf-8") as tf:
            json.dump(design, tf)
            tmp_path = tf.name

        try:
            result = subprocess.run(
                [str(verify_exe), "check", "--spec", tmp_path, "--output", "json"],
                capture_output=True, encoding="utf-8", errors="replace",
                env=env, timeout=60,
            )
        finally:
            try:
                os.unlink(tmp_path)
            except OSError:
                pass

        if result.returncode == 0:
            # check passed — also verify completeness (pre not over-strong, post not trivial)
            with tempfile.NamedTemporaryFile(suffix=".json", delete=False,
                                             mode="w", encoding="utf-8") as tf2:
                json.dump(design, tf2)
                tmp_comp = tf2.name
            try:
                comp = subprocess.run(
                    [str(verify_exe), "complete", "--spec", tmp_comp,
                     "--output", "json", "--no-cache"],
                    capture_output=True, encoding="utf-8", errors="replace",
                    env=env, timeout=60,
                )
            finally:
                try:
                    os.unlink(tmp_comp)
                except OSError:
                    pass

            if comp.returncode == 0:
                design["_verified"] = True
                design["_complete"] = True
                return design

            comp_details = (comp.stdout + comp.stderr).strip()
            try:
                cr = json.loads(comp.stdout.strip())
                comp_details = "\n".join(cr.get("details", [comp_details]))
            except (json.JSONDecodeError, ValueError):
                pass

            design["_verified"] = True
            design["_complete"] = False
            last_design = design
            if round_num < max_rounds:
                messages.append({
                    "role": "user",
                    "content": (
                        f"The spec passed Z3 consistency but failed completeness:\n{comp_details}\n\n"
                        "Common causes:\n"
                        "- A precondition clause is removable (too strong)\n"
                        "- Postcondition is too weak or trivially True\n"
                        "- Invariants are not implied by pre \u2227 post\n\n"
                        "Tighten the postcondition or relax the precondition "
                        "and return corrected JSON only."
                    ),
                })
            continue
        # check failed: extract details for feedback
        details = (result.stdout + result.stderr).strip()
        try:
            check_result = json.loads(result.stdout.strip())
            details = "\n".join(check_result.get("details", [details]))
        except (json.JSONDecodeError, ValueError):
            pass

        if round_num < max_rounds:
            messages.append({
                "role": "user",
                "content": (
                    f"The spec failed Z3 consistency check with these errors:\n{details}\n\n"
                    "Please fix the spec and return corrected JSON only."
                ),
            })

    if last_design is not None:
        if "_verified" not in last_design:
            last_design["_verified"] = False
        return last_design
    raise SystemExit("synthesize_spec_verified: all rounds failed to produce valid JSON")


def _call_llm(messages: list, api_key: str, model: str) -> str:
    """Single relay call returning raw assistant text (fences stripped)."""
    import requests
    try:
        resp = requests.post(
            API_BASE,
            headers={"Content-Type": "application/json",
                     "Authorization": f"Bearer {api_key}"},
            json={"model": model, "messages": messages},
            timeout=API_TIMEOUT,
        )
        resp.raise_for_status()
        body = resp.json()
    except Exception as e:
        raise RuntimeError(f"relay call to model {model!r} failed: {e}")
    raw = (body.get("choices") or [{}])[0].get("message", {}).get("content", "").strip()
    if not raw:
        raise RuntimeError(f"empty response from model {model!r}")
    if raw.startswith("```"):
        raw = "\n".join(raw.split("\n")[1:])
    if raw.endswith("```"):
        raw = "\n".join(raw.split("\n")[:-1])
    return raw


def _vote_signature(design: dict) -> str:
    """Canonical signature of a design for majority voting: name, params,
    returns, pre/post/invariants serialised with sorted keys."""
    core = {
        "name": design.get("name"),
        "params": design.get("params"),
        "returns": design.get("returns"),
        "pre": design.get("pre"),
        "post": design.get("post"),
        "invariants": design.get("invariants", []),
    }
    return json.dumps(core, sort_keys=True)


def synthesize_spec_voted(func_info: dict, requirement: str, api_key: str,
                          z3_path: str = "", models: list = None) -> dict:
    """Multi-model voting: query several models (UTP_MODELS, comma-separated,
    default just API_MODEL) for a Design spec and pick the majority answer.

    A spec vote counts only when it parses, normalises, and passes the Z3
    consistency check. If no candidate passes, the most frequent parsed
    candidate is returned with '_verified': False. Ties are broken by the
    order models are listed.
    """
    if models is None:
        env_models = os.environ.get("UTP_MODELS", "")
        models = [m.strip() for m in env_models.split(",") if m.strip()] or [API_MODEL]

    user_msg = (
        f"Python function:\n```python\n{func_info['source']}\n```\n\n"
        f"Parameters: {json.dumps(func_info['params'])}\n"
        f"Return annotation: {func_info['return_annotation']}\n\n"
        f"Requirement: {requirement}\n\n"
        "Produce the UTP Design JSON for this function."
    )
    messages = [
        {"role": "system", "content": SYSTEM_PROMPT},
        {"role": "user",   "content": user_msg},
    ]

    candidates: list = []
    errors: list = []
    for model in models:
        try:
            raw = _call_llm(messages, api_key, model)
            design = normalise_design(json.loads(raw))
            candidates.append({"model": model, "design": design})
        except Exception as e:
            errors.append(f"{model}: {e}")

    if not candidates:
        raise SystemExit(
            "synthesize_spec_voted: every model failed to produce a spec:\n  "
            + "\n  ".join(errors)
        )

    # Group parsed candidates by canonical signature
    groups: dict = {}
    order: list = []
    for c in candidates:
        sig = _vote_signature(c["design"])
        if sig not in groups:
            groups[sig] = {"design": c["design"], "models": [], "count": 0}
            order.append(sig)
        groups[sig]["models"].append(c["model"])
        groups[sig]["count"] += 1

    # Prefer groups whose design passes the Z3 check, then larger count.
    verify_exe = _verify_exe()
    effective_z3 = z3_path or os.environ.get("UTP_Z3", "z3")

    def z3_ok(design: dict) -> bool:
        if not verify_exe.exists():
            return False
        import tempfile
        env = os.environ.copy()
        env["UTP_Z3"] = effective_z3
        with tempfile.NamedTemporaryFile(suffix=".json", delete=False,
                                         mode="w", encoding="utf-8") as tf:
            json.dump(design, tf)
            tmp_path = tf.name
        try:
            result = subprocess.run(
                [str(verify_exe), "check", "--spec", tmp_path, "--output", "json"],
                capture_output=True, encoding="utf-8", errors="replace",
                env=env, timeout=60,
            )
        except Exception:
            return False
        finally:
            try:
                os.unlink(tmp_path)
            except OSError:
                pass
        return result.returncode == 0

    verified_sigs = [sig for sig in order if z3_ok(groups[sig]["design"])]
    if verified_sigs:
        best = max(
            verified_sigs,
            key=lambda sig: (groups[sig]["count"], -order.index(sig)),
        )
        chosen = groups[best]
        chosen["design"]["_verified"] = True
    else:
        best = max(order, key=lambda sig: (groups[sig]["count"], -order.index(sig)))
        chosen = groups[best]
        chosen["design"]["_verified"] = False

    chosen["design"]["_vote"] = {
        "models": chosen["models"],
        "votes": chosen["count"],
        "total_candidates": len(candidates),
        "distinct_specs": len(groups),
        "errors": errors,
    }
    return chosen["design"]


# ---------------------------------------------------------------------------
# I1: Impl-side synthesis — LLM encodes what code ACTUALLY COMPUTES
# ---------------------------------------------------------------------------

IMPL_SYSTEM_PROMPT = """You are a formal methods expert specialising in UTP (Unifying Theories of Programming).
Given a function IMPLEMENTATION (source code), produce a UTP Design JSON that precisely encodes
what the code ACTUALLY COMPUTES — not what it should do.

This impl Design will be used in a refinement check: spec must be refined by this implementation.
If the code has a bug (e.g. balance goes negative), encode THAT — this is the impl, not the spec.

Use the same Design JSON schema as the spec: name, params, returns, pre, post, invariants.
Ty values, Pred schema, Expr schema: same as standard UTP Design format.

Impl-specific rules:
- Pre: encode what inputs the code accepts without error or undefined behaviour.
- Post: encode the EXACT relationship the code establishes between inputs and outputs.
- Do NOT invent safety properties not derivable from the code.
- Use PrimedVar for post-state values; Var for pre-state values.
- Output ONLY valid JSON, no markdown fences, no explanation.
"""

_FAKE_LLM_TRANSFER_IMPL: dict = {
    "name": "transfer_impl",
    "params": [
        {"name": "from_balance", "ty": "Int"},
        {"name": "to_balance",   "ty": "Int"},
        {"name": "amount",       "ty": "Int"},
    ],
    "returns": [
        {"name": "new_from", "ty": "Int"},
        {"name": "new_to",   "ty": "Int"},
    ],
    "pre": {"And": [
        {"Cmp": {"lhs": {"Var": "from_balance"}, "op": "Ge", "rhs": {"IntLit": 0}}},
        {"Cmp": {"lhs": {"Var": "to_balance"},   "op": "Ge", "rhs": {"IntLit": 0}}},
        {"Cmp": {"lhs": {"Var": "amount"},       "op": "Ge", "rhs": {"IntLit": 0}}},
        {"Cmp": {"lhs": {"Var": "amount"},       "op": "Le", "rhs": {"Var": "from_balance"}}},
    ]},
    "post": {"And": [
        {"Cmp": {"lhs": {"PrimedVar": "new_from"}, "op": "Eq",
                 "rhs": {"Sub": [{"Var": "from_balance"}, {"Var": "amount"}]}}},
        {"Cmp": {"lhs": {"PrimedVar": "new_to"},   "op": "Eq",
                 "rhs": {"Add": [{"Var": "to_balance"}, {"Var": "amount"}]}}},
    ]},
    "invariants": [],
}

def synthesize_impl(func_info: dict, api_key: str, z3_path: str = "") -> dict:
    """Encode the function BODY as a UTP Design (implementation side of refinement).

    func_info should include a 'body' key (from extract_function_body); if absent,
    'source' (signature only) is used as a fallback.
    Returns the design dict with a '_verified' flag from a Z3 check pass.
    """
    import requests

    if os.environ.get("UTP_FAKE_LLM") == "1":
        impl = copy.deepcopy(_FAKE_LLM_TRANSFER_IMPL)
        impl["_verified"] = True
        return impl

    user_msg = (
        f"Implementation ({func_info.get('_lang', 'unknown')}):\n"
        f"```{func_info.get('_lang', '')}\n"
        f"{func_info.get('body', func_info['source'])}\n```\n\n"
        f"Parameters: {json.dumps(func_info['params'])}\n"
        f"Return annotation: {func_info['return_annotation']}\n\n"
        "Encode what this implementation actually computes as a UTP Design JSON."
    )
    messages = [
        {"role": "system", "content": IMPL_SYSTEM_PROMPT},
        {"role": "user",   "content": user_msg},
    ]

    verify_exe = _verify_exe()
    effective_z3 = z3_path or os.environ.get("UTP_Z3", "z3")

    last_impl = None
    for round_num in range(1, 3):
        try:
            resp = requests.post(
                API_BASE,
                headers={"Content-Type": "application/json",
                         "Authorization": f"Bearer {api_key}"},
                json={"model": API_MODEL, "messages": messages},
                timeout=API_TIMEOUT,
            )
            resp.raise_for_status()
            body_resp = resp.json()
        except Exception as e:
            raise RuntimeError(f"impl synthesis relay error: {e}")
        raw = (body_resp.get("choices") or [{}])[0].get("message", {}).get("content", "").strip()
        if not raw:
            raise RuntimeError("empty impl response from LLM")
        if raw.startswith("```"):
            raw = "\n".join(raw.split("\n")[1:])
        if raw.endswith("```"):
            raw = "\n".join(raw.split("\n")[:-1])

        messages.append({"role": "assistant", "content": raw})
        try:
            impl = json.loads(raw)
        except json.JSONDecodeError as e:
            messages.append({"role": "user",
                              "content": f"JSON parse error: {e}. Return corrected JSON only."})
            continue

        impl = normalise_design(impl)
        last_impl = impl

        if not verify_exe.exists():
            impl["_verified"] = False
            return impl

        env = os.environ.copy()
        env["UTP_Z3"] = effective_z3
        with tempfile.NamedTemporaryFile(suffix=".json", delete=False,
                                         mode="w", encoding="utf-8") as tf:
            json.dump(impl, tf)
            tmp_path = tf.name
        try:
            result = subprocess.run(
                [str(verify_exe), "check", "--spec", tmp_path,
                 "--output", "json", "--no-cache"],
                capture_output=True, encoding="utf-8", errors="replace",
                env=env, timeout=60,
            )
        finally:
            try:
                os.unlink(tmp_path)
            except OSError:
                pass

        if result.returncode == 0:
            impl["_verified"] = True
            return impl

        details = (result.stdout + result.stderr).strip()
        try:
            cr = json.loads(result.stdout.strip())
            details = "\n".join(cr.get("details", [details]))
        except (json.JSONDecodeError, ValueError):
            pass

        if round_num < 2:
            messages.append({
                "role": "user",
                "content": (f"The impl Design failed Z3 consistency: {details}\n\n"
                            "Fix and return corrected JSON only."),
            })

    if last_impl is not None:
        if "_verified" not in last_impl:
            last_impl["_verified"] = False
        return last_impl
    raise RuntimeError("synthesize_impl: failed to produce valid JSON")

# ---------------------------------------------------------------------------
# 3. Convert Claude's JSON format to Rust serde format
# ---------------------------------------------------------------------------

def pred_to_rust_json(p: Any) -> Any:
    """Claude produces {"Cmp": {...}} style; Rust serde_json uses the same
    adjacently tagged enum format, so this is mostly a passthrough.
    We just validate structure and normalise."""
    if isinstance(p, dict):
        if "True" in p:
            return "True"
        if "False" in p:
            return "False"
        if "Cmp" in p:
            return {"Cmp": p["Cmp"]}
        if "And" in p:
            return {"And": [pred_to_rust_json(x) for x in p["And"]]}
        if "Or" in p:
            return {"Or": [pred_to_rust_json(x) for x in p["Or"]]}
        if "Not" in p:
            return {"Not": pred_to_rust_json(p["Not"])}
        if "Implies" in p:
            a, b = p["Implies"]
            return {"Implies": [pred_to_rust_json(a), pred_to_rust_json(b)]}
        # Map predicates
        if "MapHasKey" in p:
            return {"MapHasKey": p["MapHasKey"]}
        if "MapEmpty" in p:
            return {"MapEmpty": p["MapEmpty"]}
        if "MapForAll" in p:
            return {"MapForAll": p["MapForAll"]}
        if "MapExists" in p:
            return {"MapExists": p["MapExists"]}
        # Set predicates
        if "SetContains" in p:
            return {"SetContains": p["SetContains"]}
        if "SetSubset" in p:
            return {"SetSubset": p["SetSubset"]}
        if "SetEmpty" in p:
            return {"SetEmpty": p["SetEmpty"]}
        if "SetExists" in p:
            return {"SetExists": p["SetExists"]}
        # Option / Result predicates
        if "IsSome" in p:
            return {"IsSome": p["IsSome"]}
        if "IsNone" in p:
            return {"IsNone": p["IsNone"]}
        if "IsOk" in p:
            return {"IsOk": p["IsOk"]}
        if "IsErr" in p:
            return {"IsErr": p["IsErr"]}
        # Quantifiers
        if "ForAll" in p:
            return {"ForAll": p["ForAll"]}
        if "Exists" in p:
            return {"Exists": p["Exists"]}
        # String / Seq predicates
        if "StrContains" in p:
            return {"StrContains": p["StrContains"]}
        if "StrPrefix" in p:
            return {"StrPrefix": p["StrPrefix"]}
        if "StrSuffix" in p:
            return {"StrSuffix": p["StrSuffix"]}
        if "SeqContains" in p:
            return {"SeqContains": p["SeqContains"]}
    if isinstance(p, str) and p in ("True", "False"):
        return p
    return p


def _strip_prime(name: str) -> str:
    """Remove trailing apostrophes LLMs append to post-state names."""
    return name.rstrip("'’")


def _clean_pred_names(p: Any) -> Any:
    """Recursively strip trailing apostrophes from every Var/PrimedVar name."""
    if isinstance(p, dict):
        if "Var" in p and isinstance(p["Var"], str):
            p["Var"] = _strip_prime(p["Var"])
        if "PrimedVar" in p and isinstance(p["PrimedVar"], str):
            p["PrimedVar"] = _strip_prime(p["PrimedVar"])
        for v in p.values():
            _clean_pred_names(v)
    elif isinstance(p, list):
        for item in p:
            _clean_pred_names(item)
    return p


def normalise_design(d: dict) -> dict:
    d["pre"] = _clean_pred_names(pred_to_rust_json(d["pre"]))
    d["post"] = _clean_pred_names(pred_to_rust_json(d["post"]))
    d["invariants"] = [_clean_pred_names(pred_to_rust_json(x))
                       for x in d.get("invariants", [])]
    # Clean parameter/return variable names too
    for section in ("params", "returns"):
        for v in d.get(section, []):
            if isinstance(v, dict) and isinstance(v.get("name"), str):
                v["name"] = _strip_prime(v["name"])
    return d


# ---------------------------------------------------------------------------
# 3b. State machine synthesis
# ---------------------------------------------------------------------------

SM_SYSTEM_PROMPT = """You are a formal methods expert specialising in UTP (Unifying Theories of Programming).
Given a natural-language description of a system, you produce a UTP StateMachine as JSON.

StateMachine JSON schema:
{
  "name": "<system name>",
  "states": ["<state1>", "<state2>", ...],
  "initial": "<initial state>",
  "transitions": [
    {
      "label": "<action name>",
      "from": "<state>",
      "to": "<state>",
      "guard": <Pred>,      (optional, default: "True")
      "update": [<Pred>, ...]  (optional, default: [])
    }
  ],
  "forbidden": ["<state>", ...],
  "reachable": ["<state>", ...],
  "vars": [{"name": "<var>", "ty": "Int"}],
  "invariants": [<Pred>, ...]
}

CRITICAL SEMANTICS:
- "forbidden": states that must NEVER appear in ANY execution trace at all.
  Use ONLY for genuinely unreachable error states, not for states the system
  eventually reaches legitimately. If the description says "X must not happen
  without Y first", express that by NOT adding a direct transition from before-Y
  to X — do NOT list X in forbidden if X is a normal part of the flow.
- "reachable": states that MUST be reachable from the initial state.
  These are verified by checking that at least one valid path leads there.
  A state cannot be both forbidden and reachable — that is a contradiction.
- To encode a path restriction such as "shipped requires payment first":
  simply do NOT add a transition from unpaid states to shipped.
  The absence of that transition IS the safety property.

Pred schema (same as Design):
  "True" | "False"
  {"Cmp": {"lhs": <Expr>, "op": "Eq"|"Ne"|"Lt"|"Le"|"Gt"|"Ge", "rhs": <Expr>}}
  {"And": [<Pred>, ...]}, {"Or": [...]}, {"Not": <Pred>}, {"Implies": [<Pred>, <Pred>]}

Expr schema:
  {"Var": "<name>"}       -- current variable value
  {"PrimedVar": "<name>"} -- next variable value (for updates)
  {"IntLit": <integer>}
  {"Add":[<Expr>,<Expr>]}, {"Sub":[...]}, {"Mul":[...]}, {"Div":[...]}, {"Neg":<Expr>}

Rules:
- States are short snake_case names.
- For simple control-flow machines with no data, leave vars and invariants empty.
- Output ONLY valid JSON, no markdown fences, no explanation.
"""


def synthesize_machine(description: str, api_key: str) -> dict:
    import requests
    user_msg = f"""System description:
{description}

Produce the UTP StateMachine JSON for this system."""

    try:
        resp = requests.post(
            API_BASE,
            headers={
                "Content-Type": "application/json",
                "Authorization": f"Bearer {api_key}",
            },
            json={
                "model": API_MODEL,
                "messages": [
                    {"role": "system", "content": SM_SYSTEM_PROMPT},
                    {"role": "user",   "content": user_msg},
                ],
            },
            timeout=API_TIMEOUT,
        )
        resp.raise_for_status()
        body = resp.json()
    except requests.HTTPError as e:
        raise SystemExit(_relay_error(e))
    except Exception as e:
        raise SystemExit(f"Relay error: {e}")

    content = (body.get("choices") or [{}])[0].get("message", {}).get("content", "")
    raw = content.strip()
    if not raw:
        raise SystemExit(f"Empty response: {json.dumps(body)[:300]}")
    if raw.startswith("```"):
        raw = "\n".join(raw.split("\n")[1:])
    if raw.endswith("```"):
        raw = "\n".join(raw.split("\n")[:-1])
    return json.loads(raw)


def _vars_to_primed(p: Any) -> Any:
    """Rewrite Var → PrimedVar in a Pred tree.

    State machine invariants describe post-state constraints, so Var references
    to data variables should be PrimedVar. LLMs often use Var instead.
    """
    if isinstance(p, dict):
        if "Var" in p and isinstance(p["Var"], str):
            return {"PrimedVar": p["Var"]}
        return {k: _vars_to_primed(v) for k, v in p.items()}
    if isinstance(p, list):
        return [_vars_to_primed(x) for x in p]
    return p


def normalise_machine(m: dict) -> dict:
    """Normalise Pred values in a StateMachine dict."""
    def norm_pred(p):
        return pred_to_rust_json(p) if p is not None else "True"

    for t in m.get("transitions", []):
        if "guard" in t:
            t["guard"] = norm_pred(t["guard"])
        t["update"] = [norm_pred(u) for u in t.get("update", [])]
    # Invariants are post-state constraints: rewrite Var → PrimedVar
    m["invariants"] = [norm_pred(_vars_to_primed(x)) for x in m.get("invariants", [])]
    return m


# ---------------------------------------------------------------------------
# 3c. Hardware (Verilog/VHDL) StateMachine synthesis
# ---------------------------------------------------------------------------

HW_SM_SYSTEM_PROMPT = """You are a formal methods expert specialising in UTP and hardware verification.
Given a Verilog/VHDL module's port interface and a natural-language description of its behaviour,
produce a UTP StateMachine JSON modelling the module's behavioural interface.

Conventions:
- States model the module's operation modes (idle, running, done, error, etc.)
- Transitions model control flow between modes, guarded by input signal
  conditions expressed as integer comparisons (signals are Int variables)
- Data variables model key output signals or internal registers (Int)
- Invariants encode output-signal constraints that must hold per state
- forbidden: error/illegal states that must never be reached in normal operation
- reachable: end states the module must eventually reach in normal operation

Schema:
{
  "name": "<module name>",
  "states": ["idle", "running", "done"],
  "initial": "idle",
  "transitions": [
    {"label": "start", "from": "idle", "to": "running",
     "guard": {"Cmp": {"lhs": {"Var": "enable"}, "op": "Eq", "rhs": {"IntLit": 1}}},
     "update": [{"Cmp": {"lhs": {"PrimedVar": "count"}, "op": "Eq",
                            "rhs": {"Add": [{"Var": "count"}, {"IntLit": 1}]}}}]}
  ],
  "forbidden": [],
  "reachable": ["done"],
  "vars": [{"name": "count", "ty": "Int"}],
  "invariants": []
}

Pred schema: "True" | "False" | {"Cmp": {"lhs": <Expr>, "op": "Eq"|"Ne"|"Lt"|"Le"|"Gt"|"Ge", "rhs": <Expr>}}
  | {"And": [<Pred>]} | {"Or": [<Pred>]} | {"Not": <Pred>} | {"Implies": [<Pred>, <Pred>]}
Expr schema: {"Var": "<name>"} | {"PrimedVar": "<name>"} | {"IntLit": <int>}
  | {"Add":[<E>,<E>]} | {"Sub":[<E>,<E>]} | {"Mul":[<E>,<E>]} | {"Neg":<E>}

States are snake_case. Output ONLY valid JSON, no markdown fences, no explanation.
"""


def synthesize_hw_machine(interface_desc: str, behaviour_desc: str, api_key: str) -> dict:
    """Synthesise a StateMachine for a hardware module from its ports + behaviour."""
    import requests
    user_msg = (f"Hardware module interface:\n{interface_desc}\n\n"
                f"Behaviour description:\n{behaviour_desc}\n\n"
                f"Produce the UTP StateMachine JSON for this module.")
    try:
        resp = requests.post(
            API_BASE,
            headers={
                "Content-Type": "application/json",
                "Authorization": f"Bearer {api_key}",
            },
            json={
                "model": API_MODEL,
                "messages": [
                    {"role": "system", "content": HW_SM_SYSTEM_PROMPT},
                    {"role": "user",   "content": user_msg},
                ],
            },
            timeout=API_TIMEOUT,
        )
        resp.raise_for_status()
        body = resp.json()
    except requests.HTTPError as e:
        raise SystemExit(_relay_error(e))
    except Exception as e:
        raise SystemExit(f"Relay error: {e}")

    content = (body.get("choices") or [{}])[0].get("message", {}).get("content", "")
    raw = content.strip()
    if not raw:
        raise SystemExit(f"Empty response: {json.dumps(body)[:300]}")
    if raw.startswith("```"):
        raw = "\n".join(raw.split("\n")[1:])
    if raw.endswith("```"):
        raw = "\n".join(raw.split("\n")[:-1])
    return json.loads(raw)


# ---------------------------------------------------------------------------
# 3d. Concurrent system synthesis
# ---------------------------------------------------------------------------

CONCURRENT_SYSTEM_PROMPT = """You are a formal methods expert specialising in UTP concurrent systems.
Given a description of a concurrent system with multiple interacting components,
produce a ConcurrentSystem JSON for bounded interleaving verification.

ConcurrentSystem JSON schema:
{
  "name": "<system name>",
  "components": [
    {
      "name": "<component name>",
      "machine": {
        "name": "<same as component>",
        "states": ["idle", "waiting", "critical"],
        "initial": "idle",
        "transitions": [
          {"label": "acquire", "from": "waiting", "to": "critical",
           "guard": {"Cmp": {"lhs": {"Var": "lock"}, "op": "Eq", "rhs": {"IntLit": 0}}},
           "update": [{"Cmp": {"lhs": {"PrimedVar": "lock"}, "op": "Eq", "rhs": {"IntLit": 1}}}]}
        ],
        "forbidden": [], "reachable": [], "vars": [], "invariants": []
      }
    }
  ],
  "vars": [{"name": "lock", "ty": "Int"}],
  "joint_invariants": [<Pred>, ...]
}

Semantics:
- Each component is a StateMachine running in interleaving with the others
- Shared vars (Int) are readable/writable by all components' guards and updates
- At each step exactly ONE component fires one transition; the others stutter
- joint_invariants must hold at every reachable step, across ALL components

To reference a component's current state inside a joint invariant:
  {"MachineRef": "<component name>"}                     → current state index
  {"StateRef": {"machine": "<component>", "state": "<s>"}} → that state's index constant
Example mutual exclusion:
  {"Not": {"And": [
    {"Cmp": {"lhs": {"MachineRef": "A"}, "op": "Eq", "rhs": {"StateRef": {"machine": "A", "state": "critical"}}}},
    {"Cmp": {"lhs": {"MachineRef": "B"}, "op": "Eq", "rhs": {"StateRef": {"machine": "B", "state": "critical"}}}}
  ]]}}

Pred/Expr schema is the same as StateMachine specs (Var/PrimedVar/IntLit/Cmp/And/Or/Not/Implies).
Output ONLY valid JSON, no markdown fences, no explanation.
"""


def synthesize_concurrent(description: str, api_key: str) -> dict:
    """Synthesise a ConcurrentSystem spec from a natural-language description."""
    import requests
    user_msg = f"Concurrent system description:\n{description}\n\nProduce the ConcurrentSystem JSON."
    try:
        resp = requests.post(
            API_BASE,
            headers={
                "Content-Type": "application/json",
                "Authorization": f"Bearer {api_key}",
            },
            json={
                "model": API_MODEL,
                "messages": [
                    {"role": "system", "content": CONCURRENT_SYSTEM_PROMPT},
                    {"role": "user",   "content": user_msg},
                ],
            },
            timeout=API_TIMEOUT,
        )
        resp.raise_for_status()
        body = resp.json()
    except requests.HTTPError as e:
        raise SystemExit(_relay_error(e))
    except Exception as e:
        raise SystemExit(f"Relay error: {e}")

    content = (body.get("choices") or [{}])[0].get("message", {}).get("content", "")
    raw = content.strip()
    if not raw:
        raise SystemExit(f"Empty response: {json.dumps(body)[:300]}")
    if raw.startswith("```"):
        raw = "\n".join(raw.split("\n")[1:])
    if raw.endswith("```"):
        raw = "\n".join(raw.split("\n")[:-1])
    return json.loads(raw)


def _fix_expr(e: Any) -> Any:
    """Fix LLM mistakes in Expr nodes.

    LLMs use several wrong forms for arithmetic:
    1. {"Cmp": {"lhs": ..., "op": "Add", "rhs": ...}}  → {"Add": [lhs, rhs]}
    2. {"Add": {"lhs": ..., "rhs": ...}}                → {"Add": [lhs, rhs]}
    3. {"BinOp": {"op": "Add", "lhs": ..., "rhs": ...}} → {"Add": [lhs, rhs]}
    """
    if not isinstance(e, dict):
        return e
    ARITH_OPS = {"Add", "Sub", "Mul", "Div", "Mod", "SeqConcat", "StrConcat", "SeqNth"}

    # Case 3: {"BinOp": {"op": "Add", ...}}
    if "BinOp" in e and isinstance(e["BinOp"], dict):
        inner = e["BinOp"]
        op = inner.get("op", "Add")
        if op in ARITH_OPS:
            lhs = _fix_expr(inner.get("lhs", {"IntLit": 0}))
            rhs = _fix_expr(inner.get("rhs", {"IntLit": 0}))
            return {op: [lhs, rhs]}

    # Case 1: Cmp whose op is arithmetic
    if "Cmp" in e and isinstance(e["Cmp"], dict):
        inner = e["Cmp"]
        op = inner.get("op", "")
        if op in ARITH_OPS:
            lhs = _fix_expr(inner.get("lhs", {"IntLit": 0}))
            rhs = _fix_expr(inner.get("rhs", {"IntLit": 0}))
            return {op: [lhs, rhs]}

    # Case 2: Arithmetic op as dict with lhs/rhs keys instead of list
    for op in ARITH_OPS:
        if op in e and isinstance(e[op], dict) and "lhs" in e[op]:
            lhs = _fix_expr(e[op]["lhs"])
            rhs = _fix_expr(e[op].get("rhs", {"IntLit": 0}))
            return {op: [lhs, rhs]}

    # Recurse into all values
    return {k: (_fix_expr(v) if isinstance(v, dict)
                else [_fix_expr(x) for x in v] if isinstance(v, list)
                else v)
            for k, v in e.items()}


def _fix_pred(p: Any) -> Any:
    """Fix LLM structural mistakes in Pred trees.

    1. Arithmetic in Cmp.op (Add/Sub/Mul) → rewrite as Expr node.
    2. Nested Cmp in Cmp.lhs/rhs position → keep as Pred (wrapping not needed,
       just recurse so inner arithmetic gets fixed).
    """
    if not isinstance(p, dict):
        return p
    ARITH_OPS = {"Add", "Sub", "Mul", "Div", "Mod"}
    # Case: Cmp whose op is arithmetic — rewrite the whole thing as an Expr
    if "Cmp" in p and isinstance(p["Cmp"], dict):
        inner = p["Cmp"]
        op = inner.get("op", "")
        if op in ARITH_OPS:
            return _fix_expr(p)
        # Normal Cmp: fix lhs and rhs as Expr
        fixed = dict(inner)
        fixed["lhs"] = _fix_expr(inner.get("lhs", {"IntLit": 0}))
        fixed["rhs"] = _fix_expr(inner.get("rhs", {"IntLit": 0}))
        return {"Cmp": fixed}
    if "And" in p:
        return {"And": [_fix_pred(x) for x in p["And"]]}
    if "Or" in p:
        return {"Or": [_fix_pred(x) for x in p["Or"]]}
    if "Not" in p:
        return {"Not": _fix_pred(p["Not"])}
    if "Implies" in p:
        a, b = p["Implies"]
        return {"Implies": [_fix_pred(a), _fix_pred(b)]}
    return p


def normalise_concurrent(cs: dict) -> dict:
    """Normalise Pred values inside every component machine and joint invariants.
    Also fixes common LLM mistakes: arithmetic in Cmp.op, bare expr as guard.
    """
    def norm_pred(p):
        if p is None:
            return "True"
        if isinstance(p, dict) and "IntLit" in p:
            return "True"   # LLM used an Expr literal where a Pred is required
        return pred_to_rust_json(_fix_pred(p))

    for comp in cs.get("components", []):
        if isinstance(comp.get("machine"), dict):
            m = comp["machine"]
            for t in m.get("transitions", []):
                if "guard" in t:
                    t["guard"] = norm_pred(t["guard"])
                t["update"] = [norm_pred(u) for u in t.get("update", [])]
            m["invariants"] = [norm_pred(x) for x in m.get("invariants", [])]
    cs["joint_invariants"] = [norm_pred(x) for x in cs.get("joint_invariants", [])]
    return cs


# ---------------------------------------------------------------------------
# 3e. Spec inference from test cases
# ---------------------------------------------------------------------------

FROM_TESTS_SYSTEM_PROMPT = """You are a formal methods expert specialising in UTP (Unifying Theories of Programming).
Given a function name, its parameter names, and a set of concrete input/output test cases,
infer the MINIMAL UTP Design spec that is consistent with every given test case.

Design JSON schema:
{
  "name": "<function name>",
  "params": [{"name": "<var>", "ty": "Int"|"Bool"|"Float"|"Str"}],
  "returns": [{"name": "<var>", "ty": "Int"}],
  "pre": <Pred>,
  "post": <Pred>,
  "invariants": [<Pred>, ...]
}

Pred schema:
  "True" | "False"
  {"Cmp": {"lhs": <Expr>, "op": "Eq"|"Ne"|"Lt"|"Le"|"Gt"|"Ge", "rhs": <Expr>}}
  {"And": [<Pred>, ...]}, {"Or": [...]}, {"Not": <Pred>}, {"Implies": [<Pred>, <Pred>]}

Expr schema:
  {"Var": "<name>"}       -- input variable (pre-state)
  {"PrimedVar": "<name>"} -- output variable (post-state)
  {"IntLit": <integer>}
  {"Add":[<Expr>,<Expr>]}, {"Sub":[...]}, {"Mul":[...]}, {"Div":[...]}, {"Neg":<Expr>}

Rules:
- The spec MUST hold for every given test case: for each case, its inputs must
  satisfy the precondition, and the postcondition evaluated with pre-state =
  inputs and post-state = outputs must be true.
- Keep it minimal: generalise the relationship between inputs and outputs
  (e.g. result0' = from_balance - amount), do not enumerate cases.
- Ground the precondition only in properties every test input satisfies
  (e.g. non-negativity if all inputs are non-negative); avoid overfitting to
  exact values.
- Use only Int arithmetic. Output ONLY valid JSON, no markdown fences.
"""


def _infer_param_names(test_cases: list) -> list:
    """Union of input keys across cases, preserving first-seen order."""
    names = []
    seen = set()
    for case in test_cases:
        for k in (case.get("inputs") or {}):
            if k not in seen:
                seen.add(k)
                names.append(k)
    return names


def _infer_output_names(test_cases: list) -> list:
    names = []
    seen = set()
    for case in test_cases:
        for k in (case.get("outputs") or {}):
            if k not in seen:
                seen.add(k)
                names.append(k)
    return names


def synthesize_from_tests(func_name: str, test_cases: list, api_key: str) -> dict:
    """Infer a UTP Design spec consistent with all given test cases."""
    import requests

    param_names = _infer_param_names(test_cases)
    out_names = _infer_output_names(test_cases)

    user_msg = (
        f"Function name: {func_name}\n"
        f"Input parameter order: {param_names}\n"
        f"Output variable order: {out_names}\n\n"
        f"Test cases (inputs -> outputs), the spec must hold for ALL of them:\n"
        f"{json.dumps(test_cases, indent=2)}\n\n"
        "Produce the minimal UTP Design JSON consistent with every test case."
    )
    try:
        resp = requests.post(
            API_BASE,
            headers={
                "Content-Type": "application/json",
                "Authorization": f"Bearer {api_key}",
            },
            json={
                "model": API_MODEL,
                "messages": [
                    {"role": "system", "content": FROM_TESTS_SYSTEM_PROMPT},
                    {"role": "user",   "content": user_msg},
                ],
            },
            timeout=API_TIMEOUT,
        )
        resp.raise_for_status()
        body = resp.json()
    except requests.HTTPError as e:
        raise SystemExit(_relay_error(e))
    except Exception as e:
        raise SystemExit(f"Relay error: {e}")

    content = (body.get("choices") or [{}])[0].get("message", {}).get("content", "")
    raw = content.strip()
    if not raw:
        raise SystemExit(f"Empty response: {json.dumps(body)[:300]}")
    if raw.startswith("```"):
        raw = "\n".join(raw.split("\n")[1:])
    if raw.endswith("```"):
        raw = "\n".join(raw.split("\n")[:-1])
    return json.loads(raw)


# ---------------------------------------------------------------------------
# 4. CLI
# ---------------------------------------------------------------------------

def load_api_key() -> str:
    """Read the API key.

    Priority (highest first):
      1. llm.api_key in .utp-config.json
      2. UTP_API_KEY env var
      3. UTP_KEY_FILE env var (path to key file)
      4. .anthropic-key file next to synth.py
      5. ~/.anthropic-key
      6. ANTHROPIC_API_KEY env var (legacy)
    """
    # 1. Config file
    cfg_key = ((_UTP_CONFIG.get("llm") or {}).get("api_key") or "").strip()
    if cfg_key and cfg_key != "YOUR_API_KEY_HERE":
        return cfg_key
    # 2. Env var
    env_key = os.environ.get("UTP_API_KEY", "").strip()
    if env_key:
        return env_key
    # 3-5. Key files
    here = os.path.dirname(os.path.abspath(__file__))
    home = os.path.expanduser("~")
    candidates = []
    env_file = os.environ.get("UTP_KEY_FILE")
    if env_file:
        candidates.append(env_file)
    candidates.append(os.path.join(here, ".anthropic-key"))
    candidates.append(os.path.join(home, ".anthropic-key"))
    for path in candidates:
        if os.path.isfile(path):
            key = open(path, encoding="utf-8").read().strip()
            lines = [l.strip() for l in key.splitlines()
                     if l.strip() and not l.strip().startswith("#")]
            if lines and lines[0] not in ("sk-ant-PASTE-YOUR-KEY-HERE", "YOUR_API_KEY_HERE"):
                return lines[0]
    # 6. Legacy env
    legacy = os.environ.get("ANTHROPIC_API_KEY", "").strip()
    if legacy:
        return legacy
    raise SystemExit(
        "No API key found.\n"
        "Option A (recommended): create .utp-config.json with:\n"
        '  {"llm": {"api_base": "https://...", "api_key": "sk-...", "model": "gpt-4o"}}\n'
        "Option B: set env var UTP_API_KEY=sk-...\n"
        "Option C: create .anthropic-key with your key on one line."
    )


# ---------------------------------------------------------------------------
# E1: LLM counterexample explanation
# ---------------------------------------------------------------------------

def explain_counterexample(spec_name: str, details_lines: str, api_key: str) -> str:
    """Call the relay LLM to produce 2-4 plain-language sentences explaining a
    verifier counterexample.

    Raises RuntimeError on network/HTTP failure — callers should catch and
    print 'explanation unavailable: <err>' without aborting the pipeline.
    """
    import requests
    prompt = (
        f"A formal verifier found a counterexample for spec '{spec_name}'.\n\n"
        f"Failure details (variable assignments and failing obligation):\n"
        f"```\n{details_lines.strip()}\n```\n\n"
        "In 2 to 4 concise plain-language sentences, explain:\n"
        "1. The concrete values that triggered the failure (name each variable and its value).\n"
        "2. What the program computed with those values.\n"
        "3. Which obligation (precondition, postcondition, or invariant) was violated and why.\n"
        "No code, no JSON — only plain prose."
    )
    try:
        resp = requests.post(
            API_BASE,
            headers={"Content-Type": "application/json",
                     "Authorization": f"Bearer {api_key}"},
            json={
                "model": API_MODEL,
                "messages": [
                    {"role": "system",
                     "content": "You are a formal-methods assistant that explains "
                                "verifier counterexamples in clear plain language."},
                    {"role": "user", "content": prompt},
                ],
            },
            timeout=API_TIMEOUT,
        )
        resp.raise_for_status()
        body = resp.json()
    except Exception as e:
        raise RuntimeError(str(e)) from e
    content = (body.get("choices") or [{}])[0].get("message", {}).get("content", "").strip()
    if content.startswith("```"):
        content = "\n".join(content.split("\n")[1:])
    if content.endswith("```"):
        content = "\n".join(content.split("\n")[:-1])
    return content.strip()


def _resolve_req(args, func_info: dict, api_key: str = "") -> str:
    """Return the requirement string from --req, --req-from-doc, or --infer-intent.

    Priority: --req wins over docstring, docstring wins over LLM inference.
    Raises SystemExit when none of the three sources is available.
    """
    req = getattr(args, "req", "") or ""
    req_from_doc = getattr(args, "req_from_doc", False)
    infer = getattr(args, "infer_intent", False)
    if req and req_from_doc:
        print("  Requirement source: --req (overrides docstring)")
        return req
    if req:
        return req
    if req_from_doc:
        try:
            source_text = open(args.file, encoding="utf-8", errors="replace").read()
        except OSError as e:
            raise SystemExit(f"--req-from-doc: cannot read {args.file}: {e}")
        doc = extract_docstring(source_text, args.func)
        if doc:
            print(f"  Requirement source: docstring")
            return doc
        if not infer:
            raise SystemExit(
                f"--req-from-doc: no docstring or leading comment found "
                f"in {args.file}::{args.func} and --req not given "
                f"(add --infer-intent to let the LLM read the body)"
            )
    if infer:
        print("  Requirement source: LLM intent inference (--infer-intent)")
        body = extract_function_body(args.file, args.func)
        return infer_intent(func_info, body, api_key)
    raise SystemExit("--req is required (or use --req-from-doc / --infer-intent)")


# ---------------------------------------------------------------------------
# E4: Interactive spec refinement loop
# ---------------------------------------------------------------------------


def _write_spec(design: dict, out_path: str) -> None:
    """Write *design* as JSON to *out_path*, printing a confirmation line."""
    with open(out_path, "w", encoding="utf-8") as fh:
        json.dump(design, fh, indent=2)
    print(f"\nSpec written to {out_path}")


def cmd_refine_loop(args, api_key: str) -> None:
    """E4: multi-round interactive (or batch) spec refinement."""
    # a. Extract signature; seed accumulated requirement from --req.
    print(f"Auto-detecting language for {args.file}...")
    func_info = extract_any(args.file, args.func)
    print(f"  Language: {func_info.get('_lang', '?')}")
    print(f"  Signature: {func_info['source']}")
    accumulated_req: str = args.req

    # Locate verifier exe (release preferred).
    verify_exe = _verify_exe()
    has_verifier = verify_exe.exists()
    effective_z3 = os.environ.get("UTP_Z3", "z3")

    # b. Batch mode: split constraints on '|'.
    batch_constraints: list = []
    is_batch = args.batch is not None
    if is_batch:
        batch_constraints = [c.strip() for c in args.batch.split("|") if c.strip()]
    batch_idx = 0

    last_design: dict = {}
    max_rounds = 10
    round_num = 0
    while round_num < max_rounds:
        round_num += 1
        print(f"\n--- Round {round_num} ---")
        print(f"Requirement: {accumulated_req}")

        # Synthesise; on LLM/network error, retry the same round (item d).
        try:
            if has_verifier:
                design = synthesize_spec_verified(
                    func_info, accumulated_req, api_key, z3_path=effective_z3
                )
            else:
                design = normalise_design(
                    synthesize_spec(func_info, accumulated_req, api_key)
                )
        except KeyboardInterrupt:
            raise
        except BaseException as exc:
            print(f"[synthesis error] {exc}")
            round_num -= 1   # retry same round
            continue

        last_design = design

        # Run utp-verify check and print report lines.
        if has_verifier:
            with tempfile.NamedTemporaryFile(
                suffix=".json", delete=False, mode="w", encoding="utf-8"
            ) as tf:
                json.dump(design, tf)
                tmp_path = tf.name
            try:
                env = os.environ.copy()
                env["UTP_Z3"] = effective_z3
                result = subprocess.run(
                    [str(verify_exe), "check", "--spec", tmp_path, "--no-cache"],
                    capture_output=True, encoding="utf-8", errors="replace",
                    env=env, timeout=60,
                )
                for line in (result.stdout + result.stderr).rstrip().splitlines():
                    print(line)
            finally:
                try:
                    os.unlink(tmp_path)
                except OSError:
                    pass
        else:
            print("  (utp-verify not found; spec synthesised without Z3 check)")
        # Decide next step: batch vs interactive.
        if is_batch:
            if batch_idx < len(batch_constraints):
                extra = batch_constraints[batch_idx]
                batch_idx += 1
                print(f"[batch] Adding constraint: {extra}")
                accumulated_req += f"; {extra}"
            else:
                # All batch constraints consumed; final synthesis done.
                _write_spec(design, args.out)
                return
        else:
            try:
                inp = input(
                    "\nAdd a constraint (Enter to accept, q to quit): "
                ).strip()
            except EOFError:
                inp = ""
            if inp == "":
                _write_spec(design, args.out)
                return
            if inp.lower() == "q":
                _write_spec(last_design or design, args.out)
                return
            accumulated_req += f"; {inp}"

    # c. Cap of 10 rounds.
    print(f"\n[refine-loop] Maximum of {max_rounds} rounds reached.")
    if last_design:
        _write_spec(last_design, args.out)


# ---------------------------------------------------------------------------
# R1: Counterexample-driven code repair loop
# ---------------------------------------------------------------------------

def repair_code(func_info: dict, orig_source: str, ce_text: str, api_key: str) -> str:
    """Call the LLM to repair a function that failed verification.

    Returns the repaired function source (complete def block).
    Raises RuntimeError on network/HTTP failure.
    In UTP_FAKE_LLM=1 mode returns the original function unchanged.
    """
    if os.environ.get("UTP_FAKE_LLM") == "1":
        return func_info["source"]

    import requests
    prompt = (
        f"The following function failed formal verification.\n\n"
        f"Original function:\n```\n{func_info['source']}\n```\n\n"
        f"Verifier counterexample (variable assignments and failing obligation):\n"
        f"```\n{ce_text.strip()}\n```\n\n"
        f"Requirement: {func_info.get('_req', '')}\n\n"
        "Return ONLY the corrected complete function (the full `def ...` block). "
        "No explanation, no markdown fences, no extra text."
    )
    try:
        resp = requests.post(
            API_BASE,
            headers={"Content-Type": "application/json",
                     "Authorization": f"Bearer {api_key}"},
            json={
                "model": API_MODEL,
                "messages": [
                    {"role": "system",
                     "content": "You are a formal-methods assistant that repairs code "
                                "to satisfy UTP Design specifications. Return only the "
                                "fixed function, no explanation."},
                    {"role": "user", "content": prompt},
                ],
            },
            timeout=API_TIMEOUT,
        )
        resp.raise_for_status()
        body = resp.json()
    except Exception as e:
        raise RuntimeError(str(e)) from e

    content = (body.get("choices") or [{}])[0].get("message", {}).get("content", "").strip()
    # Strip markdown fences if LLM added them despite instructions
    if content.startswith("```"):
        lines = content.split("\n")
        content = "\n".join(lines[1:])
    if content.endswith("```"):
        content = "\n".join(content.split("\n")[:-1])
    return content.strip()


def _replace_function_in_source(source: str, func_name: str, new_func: str) -> str:
    """Replace the named function in *source* with *new_func*.

    Strategy: match from `def func_name(` to the next top-level `def ` /
    `class ` or end-of-file, preserving everything outside the matched block.
    """
    import re
    # Match the function definition and its body (indent-aware top-level boundary)
    pattern = re.compile(
        r'(^def ' + re.escape(func_name) + r'\s*\(.*?)(?=^(?:def |class |\Z))',
        re.MULTILINE | re.DOTALL,
    )
    new_func_block = new_func.rstrip() + "\n\n"
    replaced, count = pattern.subn(new_func_block, source, count=1)
    if count == 0:
        # Fallback: append at end (function not found by pattern)
        replaced = source.rstrip() + "\n\n" + new_func_block
    return replaced


def cmd_repair(args, api_key: str) -> None:
    """R1: counterexample-driven code repair loop."""
    verify_exe = _verify_exe()
    has_verifier = verify_exe.exists()
    effective_z3 = os.environ.get("UTP_Z3", "z3")
    out_path = args.out or args.file

    print(f"[repair] file={args.file}  func={args.func}")
    print(f"[repair] requirement: {args.req}")

    # Read original source
    try:
        source = open(args.file, encoding="utf-8", errors="replace").read()
    except OSError as e:
        raise SystemExit(f"[repair] cannot read {args.file}: {e}")

    for round_num in range(1, args.max_rounds + 1):
        print(f"\n--- Repair round {round_num}/{args.max_rounds} ---")

        # Extract current function signature from (possibly updated) source
        try:
            func_info = extract_any(out_path, args.func)
        except Exception as e:
            print(f"[repair] extract failed: {e}")
            break
        func_info["_req"] = args.req

        # Synthesise spec
        try:
            if has_verifier:
                spec = synthesize_spec_verified(func_info, args.req, api_key,
                                                z3_path=effective_z3)
            else:
                spec = normalise_design(synthesize_spec(func_info, args.req, api_key))
        except Exception as e:
            print(f"[repair] spec synthesis failed: {e}")
            break

        if not has_verifier:
            print("[repair] utp-verify not found; writing spec only.")
            break

        # Run utp-verify check
        with tempfile.NamedTemporaryFile(suffix=".json", delete=False,
                                         mode="w", encoding="utf-8") as tf:
            json.dump(spec, tf)
            tmp_spec = tf.name

        try:
            env = os.environ.copy()
            env["UTP_Z3"] = effective_z3
            result = subprocess.run(
                [str(verify_exe), "check", "--spec", tmp_spec,
                 "--output", "json", "--no-cache"],
                capture_output=True, encoding="utf-8", errors="replace",
                env=env, timeout=60,
            )
        finally:
            try:
                os.unlink(tmp_spec)
            except OSError:
                pass

        if result.returncode == 0:
            if round_num == 1:
                print(f"✓ verified, no repair needed")
            else:
                print(f"✓ repaired in {round_num - 1} round(s)")
            return

        # Extract counterexample details
        ce_text = (result.stdout + result.stderr).strip()
        try:
            check_result = json.loads(result.stdout.strip())
            ce_text = "\n".join(check_result.get("details", [ce_text]))
        except (json.JSONDecodeError, ValueError):
            pass

        print(f"  Verification failed. Counterexample:\n{ce_text[:400]}")

        if round_num == args.max_rounds:
            break

        # Call LLM for repair
        print("  Calling LLM to repair code...")
        try:
            new_func = repair_code(func_info, source, ce_text, api_key)
        except RuntimeError as e:
            print(f"[repair] LLM error: {e}")
            break

        # Replace function in source and write
        source = _replace_function_in_source(source, args.func, new_func)
        try:
            with open(out_path, "w", encoding="utf-8") as fh:
                fh.write(source)
            print(f"  Repaired code written to {out_path}")
        except OSError as e:
            print(f"[repair] cannot write {out_path}: {e}")
            break

    print(f"✗ could not repair after {args.max_rounds} round(s)")


def cmd_auto_verify(args, api_key: str) -> None:
    """Auto-verify: spec from docstring/req + impl from code body → refine check."""
    verify_exe = _verify_exe()
    has_verifier = verify_exe.exists()
    effective_z3 = os.environ.get("UTP_Z3", "z3")

    print(f"[auto-verify] {args.file}::{args.func}")

    # Step 1: extract signature
    print("Step 1/3  Extracting signature...")
    func_info = extract_any(args.file, args.func)
    print(f"    Language : {func_info.get('_lang', '?')}")
    print(f"    Signature: {func_info['source']}")

    # Step 2: synthesise spec from docstring / --req / --infer-intent
    req = _resolve_req(args, func_info, api_key)
    print(f"Step 2/3  Synthesising SPEC (req: {req[:60]}{'...' if len(req)>60 else ''})...")
    spec = synthesize_spec_verified(func_info, req, api_key, z3_path=effective_z3)
    spec_ok  = spec.get("_verified", False)
    comp_ok  = spec.get("_complete", False)
    print(f"    check   : {'\u2713' if spec_ok else '\u2717'}")
    print(f"    complete: {'\u2713' if comp_ok else '\u26a0 warnings'}")
    if not spec_ok:
        print("\u2717 Could not synthesise a Z3-consistent spec. Stopping.")
        sys.exit(1)

    spec_path = getattr(args, "spec_out", None) or (
        args.file.rsplit(".", 1)[0] + f"_{args.func}_spec.json"
    )
    with open(spec_path, "w", encoding="utf-8") as fh:
        json.dump(spec, fh, indent=2)
    print(f"    written \u2192 {spec_path}")

    # Step 3: extract body + synthesise impl Design
    print("Step 3/3  Synthesising IMPL Design from code body...")
    try:
        body = extract_function_body(args.file, args.func)
        func_info_body = dict(func_info)
        func_info_body["body"] = body
    except Exception as e:
        print(f"    \u26a0 body extraction failed ({e}); using signature only.")
        func_info_body = func_info

    impl = synthesize_impl(func_info_body, api_key, z3_path=effective_z3)
    impl_ok = impl.get("_verified", False)
    print(f"    impl check: {'\u2713' if impl_ok else '\u26a0 Z3 inconsistent'}")
    impl_path = getattr(args, "impl_out", None) or (
        args.file.rsplit(".", 1)[0] + f"_{args.func}_impl.json"
    )
    with open(impl_path, "w", encoding="utf-8") as fh:
        json.dump(impl, fh, indent=2)
    print(f"    written \u2192 {impl_path}")

    if not has_verifier:
        print("\n\u26a0 utp-verify not found \u2014 skipping refinement check.")
        print(f"  Run manually: utp-verify refine --spec {spec_path} --imp {impl_path}")
        return

    env = os.environ.copy()
    env["UTP_Z3"] = effective_z3
    print(f"\nRefine: {spec_path} \u2291 {impl_path}")
    result = subprocess.run(
        [str(verify_exe), "refine",
         "--spec", spec_path, "--imp", impl_path,
         "--output", "text", "--no-cache"],
        env=env,
    )
    if result.returncode == 0:
        print("\n\u2713 VERIFIED: implementation refines the spec.")
    else:
        print("\n\u2717 REFUTATION: implementation does NOT refine the spec.")
        sys.exit(1)


def main():
    parser = argparse.ArgumentParser(description="Synthesise UTP specs (Design or StateMachine) via LLM")
    sub = parser.add_subparsers(dest="mode", required=True)

    p_av = sub.add_parser("auto-verify",
                          help="End-to-end: spec from docstring/req + impl from body → refine")
    p_av.add_argument("--file",     required=True, help="Source file (any supported language)")
    p_av.add_argument("--func",     required=True, help="Function name")
    p_av.add_argument("--req",      default="",    help="Natural-language requirement")
    p_av.add_argument("--req-from-doc", action="store_true",
                      help="Use docstring/leading comment as requirement (--req overrides)")
    p_av.add_argument("--infer-intent", action="store_true", dest="infer_intent",
                      help="Infer the requirement by letting the LLM read the function body")
    p_av.add_argument("--spec-out", default=None,  dest="spec_out",
                      help="Output path for synthesised spec JSON")
    p_av.add_argument("--impl-out", default=None,  dest="impl_out",
                      help="Output path for synthesised impl JSON")

    p_any = sub.add_parser("auto", help="Auto-detect language and synthesise spec")
    p_any.add_argument("--file", required=True, help="Source file (any supported language)")
    p_any.add_argument("--func", required=True, help="Function/module name")
    p_any.add_argument("--req",  default="", help="Natural-language requirement (or use --req-from-doc)")
    p_any.add_argument("--req-from-doc", action="store_true",
                       help="Use docstring/leading comment as requirement (--req overrides)")
    p_any.add_argument("--infer-intent", action="store_true", dest="infer_intent",
                       help="Infer the requirement by letting the LLM read the function body")
    p_any.add_argument("--out",  default="spec.json", help="Output JSON file")

    p_fn = sub.add_parser("function", help="Synthesise a function Design spec")
    p_fn.add_argument("--file", required=True, help="Python source file")
    p_fn.add_argument("--func", required=True, help="Function name")
    p_fn.add_argument("--req",  required=True, help="Natural-language requirement")
    p_fn.add_argument("--out",  default="spec.json", help="Output JSON file")

    p_sm = sub.add_parser("machine", help="Synthesise a StateMachine spec")
    p_sm.add_argument("--desc", required=True, help="Natural-language system description")
    p_sm.add_argument("--out",  default="machine_spec.json", help="Output JSON file")

    p_vl = sub.add_parser("verilog", help="Synthesise StateMachine from Verilog/VHDL module")
    p_vl.add_argument("--file",   required=True, help="Verilog (.v/.sv) or VHDL (.vhd/.vhdl) file")
    p_vl.add_argument("--module", required=True, help="Module/entity name")
    p_vl.add_argument("--desc",   required=True, help="Natural-language behavioural description")
    p_vl.add_argument("--out",    default="hw_spec.json", help="Output JSON file")

    p_cc = sub.add_parser("concurrent", help="Synthesise a ConcurrentSystem spec from description")
    p_cc.add_argument("--desc", required=True, help="Natural-language concurrent system description")
    p_cc.add_argument("--out",  default="concurrent_spec.json", help="Output JSON file")

    p_ts = sub.add_parser("typescript", help="Synthesise a function Design spec from TypeScript")
    p_ts.add_argument("--file", required=True, help="TypeScript source file")
    p_ts.add_argument("--func", required=True, help="Function name")
    p_ts.add_argument("--req",  required=True, help="Natural-language requirement")
    p_ts.add_argument("--out",  default="spec.json", help="Output JSON file")

    p_sol = sub.add_parser("solidity", help="Synthesise a Design spec from a Solidity function")
    p_sol.add_argument("--file", required=True, help="Solidity source file (.sol)")
    p_sol.add_argument("--func", required=True, help="Function name")
    p_sol.add_argument("--req",  required=True, help="Natural-language requirement")
    p_sol.add_argument("--out",  default="spec.json", help="Output JSON file")

    p_ft = sub.add_parser("from-tests", help="Infer a Design spec consistent with given test cases")
    p_ft.add_argument("--tests", required=True, help="JSON file: list of {inputs, outputs} cases")
    p_ft.add_argument("--func",  required=True, help="Function name")
    p_ft.add_argument("--out",   default="spec.json", help="Output JSON file")

    p_vt = sub.add_parser("voted", help="Multi-model voting spec synthesis (UTP_MODELS env var)")
    p_vt.add_argument("--file", required=True, help="Source file (any supported language)")
    p_vt.add_argument("--func", required=True, help="Function name")
    p_vt.add_argument("--req",  default="", help="Natural-language requirement (or use --req-from-doc)")
    p_vt.add_argument("--req-from-doc", action="store_true",
                       help="Use docstring/leading comment as requirement (--req overrides)")
    p_vt.add_argument("--infer-intent", action="store_true", dest="infer_intent",
                      help="Infer the requirement by letting the LLM read the function body")
    p_vt.add_argument("--out",  default="spec.json", help="Output JSON file")

    p_rl = sub.add_parser("refine-loop", help="Interactive multi-round spec refinement (E4)")
    p_rl.add_argument("--file",  required=True, help="Source file (any supported language)")
    p_rl.add_argument("--func",  required=True, help="Function name")
    p_rl.add_argument("--req",   required=True, help="Base natural-language requirement")
    p_rl.add_argument("--out",   default="spec.json", help="Output JSON file")
    p_rl.add_argument("--batch", default=None,
                      help="Pipe-separated extra constraints for batch mode (e.g. 'c1|c2')")

    p_ex = sub.add_parser("explain", help="LLM plain-language explanation of a counterexample (E1)")
    p_ex.add_argument("--spec-name", default="<spec>", help="Name of the failing spec")
    p_ex.add_argument("--details", default="-",
                      help="File containing failure details, or '-' for stdin")

    p_rp = sub.add_parser("repair", help="Counterexample-driven code repair loop (R1)")
    p_rp.add_argument("--file",       required=True, help="Source file containing the function")
    p_rp.add_argument("--func",       required=True, help="Function name to repair")
    p_rp.add_argument("--req",        required=True, help="Natural-language requirement")
    p_rp.add_argument("--out",        default=None,  help="Output file (default: overwrite --file)")
    p_rp.add_argument("--max-rounds", type=int, default=3, dest="max_rounds",
                      help="Maximum repair iterations (default: 3)")
    p_rp.add_argument("--lang",       default=None,  help="Language override (optional)")

    p_inf = sub.add_parser("infer",
                           help="Infer intent from function body via LLM, then synthesise spec")
    p_inf.add_argument("--file",  required=True, help="Source file (any supported language)")
    p_inf.add_argument("--func",  required=True, help="Function name")
    p_inf.add_argument("--out",   default="spec.json", help="Output spec JSON file")

    p_tr = sub.add_parser("translate",
                          help="Deterministic Python body → UTP impl Design JSON (no LLM)")
    p_tr.add_argument("--file",      required=True, help="Python source file")
    p_tr.add_argument("--func",      required=True, help="Function name")
    p_tr.add_argument("--out",       default="impl.json", help="Output impl JSON file")
    p_tr.add_argument("--spec-file", default=None, dest="spec_file",
                      help="Optional spec JSON to align return variable names")

    args = parser.parse_args()

    # translate is deterministic and must run without an LLM key.
    # Fake-LLM mode (UTP_FAKE_LLM=1) never contacts the relay — every
    # synthesise/infer entry point returns a canned spec before any network
    # use — so it must also run without a key. CI runs the soundness suite in
    # this mode with no key file or env var present; requiring one here made
    # run.py abort (exit 1) instead of reporting UNSUPPORTED / SPEC CONSISTENT.
    api_key = "" if (args.mode == "translate"
                     or os.environ.get("UTP_FAKE_LLM") == "1") else load_api_key()

    if args.mode == "auto":
        print(f"Auto-detecting language for {args.file}...")
        func_info = extract_any(args.file, args.func)
        print(f"  Language: {func_info.get('_lang', '?')}")
        print(f"  Signature: {func_info['source']}")

        req = _resolve_req(args, func_info, api_key)
        print("Calling LLM to synthesise spec...")
        design = synthesize_spec(func_info, req, api_key)
        design = normalise_design(design)

        out_path = args.out
        with open(out_path, "w", encoding="utf-8") as f:
            json.dump(design, f, indent=2)
        print(f"Spec written to {out_path}")

    elif args.mode == "function":
        source = open(args.file, encoding="utf-8").read()
        print(f"Extracting '{args.func}' from {args.file}...")
        func_info = extract_function(source, args.func)

        print("Calling LLM to synthesise spec...")
        design = synthesize_spec(func_info, args.req, api_key)
        design = normalise_design(design)

        out_path = args.out
        with open(out_path, "w", encoding="utf-8") as f:
            json.dump(design, f, indent=2)
        print(f"Spec written to {out_path}")

    elif args.mode == "voted":
        print(f"Auto-detecting language for {args.file}...")
        func_info = extract_any(args.file, args.func)
        print(f"  Language: {func_info.get('_lang', '?')}")
        print(f"  Signature: {func_info['source']}")

        req = _resolve_req(args, func_info, api_key)
        env_models = os.environ.get("UTP_MODELS", "")
        models = [m.strip() for m in env_models.split(",") if m.strip()] or [API_MODEL]
        print(f"Voting across models: {', '.join(models)}")
        design = synthesize_spec_voted(func_info, req, api_key, models=models)
        vote = design.get("_vote", {})
        print(f"  Votes for chosen spec: {vote.get('votes')}/{vote.get('total_candidates')}"
              f" (distinct specs: {vote.get('distinct_specs')})")
        print(f"  Z3-verified: {design.get('_verified')}")
        for err in vote.get("errors", []):
            print(f"  model error: {err}")

        out_path = args.out
        with open(out_path, "w", encoding="utf-8") as f:
            json.dump(design, f, indent=2)
        print(f"Spec written to {out_path}")

    elif args.mode == "typescript":
        source = open(args.file, encoding="utf-8").read()
        print(f"Extracting '{args.func}' from {args.file} (TypeScript)...")
        func_info = extract_function_ts(source, args.func)
        print(f"  Signature: {func_info['source']}")

        print("Calling LLM to synthesise spec...")
        design = synthesize_spec(func_info, args.req, api_key)
        design = normalise_design(design)

        out_path = args.out
        with open(out_path, "w", encoding="utf-8") as f:
            json.dump(design, f, indent=2)
        print(f"Spec written to {out_path}")

    elif args.mode == "solidity":
        source = open(args.file, encoding="utf-8").read()
        print(f"Extracting '{args.func}' from {args.file} (Solidity)...")
        func_info = extract_function_sol(source, args.func)
        print(f"  Signature: {func_info['source']}")
        if func_info.get("_security_notes"):
            print("  Security notes:")
            for note in func_info["_security_notes"]:
                print(f"    - {note}")

        print("Calling LLM to synthesise spec...")
        design = synthesize_spec(func_info, args.req, api_key)
        design = normalise_design(design)

        out_path = args.out
        with open(out_path, "w", encoding="utf-8") as f:
            json.dump(design, f, indent=2)
        print(f"Spec written to {out_path}")

    elif args.mode == "verilog":
        import pathlib
        ext = pathlib.Path(args.file).suffix.lower()
        source = open(args.file, encoding="utf-8", errors="replace").read()
        print(f"Extracting module '{args.module}' from {args.file} ({ext})...")
        if ext in (".vhd", ".vhdl"):
            info = extract_module_vhdl(source, args.module)
        else:
            info = extract_module_verilog(source, args.module)
        in_names  = [p["name"] for p in info["params"]]
        out_names = info["return_annotation"].split(", ") if info["return_annotation"] else []
        interface_desc = (f"Module {args.module}: inputs={in_names}, outputs={out_names}")
        print(f"  Interface: {interface_desc}")

        print("Calling LLM to synthesise hardware state machine...")
        sm = synthesize_hw_machine(interface_desc, args.desc, api_key)
        sm = normalise_machine(sm)

        out_path = args.out
        with open(out_path, "w", encoding="utf-8") as f:
            json.dump(sm, f, indent=2)
        print(f"Hardware machine spec written to {out_path}")

    elif args.mode == "concurrent":
        print("Calling LLM to synthesise concurrent system...")
        cs = synthesize_concurrent(args.desc, api_key)
        cs = normalise_concurrent(cs)

        out_path = args.out
        with open(out_path, "w", encoding="utf-8") as f:
            json.dump(cs, f, indent=2)
        print(f"Concurrent system spec written to {out_path}")

    elif args.mode == "from-tests":
        cases = json.loads(open(args.tests, encoding="utf-8-sig").read())
        print(f"Loaded {len(cases)} test case(s) for '{args.func}'...")
        print("Calling LLM to infer spec from tests...")
        design = synthesize_from_tests(args.func, cases, api_key)
        design = normalise_design(design)

        out_path = args.out
        with open(out_path, "w", encoding="utf-8") as f:
            json.dump(design, f, indent=2)
        print(f"Spec written to {out_path}")

    elif args.mode == "refine-loop":
        cmd_refine_loop(args, api_key)

    elif args.mode == "auto-verify":
        cmd_auto_verify(args, api_key)

    elif args.mode == "repair":
        cmd_repair(args, api_key)

    elif args.mode == "explain":
        if args.details == "-":
            details_text = sys.stdin.read()
        else:
            details_text = open(args.details, encoding="utf-8", errors="replace").read()
        try:
            text = explain_counterexample(args.spec_name, details_text, api_key)
            print(text)
        except Exception as e:
            print(f"explanation unavailable: {e}", file=sys.stderr)
            sys.exit(1)

    elif args.mode == "infer":
        # Infer intent from function body, then synthesise spec
        print(f"Inferring intent for {args.file}::{args.func}...")
        func_info = extract_any(args.file, args.func)
        print(f"  Language : {func_info.get('_lang', '?')}")
        print(f"  Signature: {func_info['source']}")
        body = extract_function_body(args.file, args.func)
        req = infer_intent(func_info, body, api_key)
        print(f"  Inferred : {req}")
        print("Calling LLM to synthesise spec from inferred intent...")
        spec = synthesize_spec_verified(func_info, req, api_key,
                                        z3_path=os.environ.get("UTP_Z3", "z3"))
        spec["_inferred_intent"] = req
        with open(args.out, "w", encoding="utf-8") as fh:
            json.dump(spec, fh, indent=2)
        print(f"Spec written to {args.out}")

    elif args.mode == "translate":
        # Deterministic source body → UTP Design JSON (no LLM)
        # Dispatches by file extension: .py → py_translate, .ts/.js → ts_translate
        import sys as _sys
        _sys.path.insert(0, str(Path(__file__).parent / "tools"))
        file_ext = Path(args.file).suffix.lower()
        spec = json.load(open(args.spec_file)) if args.spec_file else None
        try:
            if file_ext in (".ts", ".js"):
                from ts_translate import translate_ts_function as _translate, \
                    strip_meta, TranslationError
                impl = _translate(args.file, args.func, spec)
            else:
                from py_translate import translate_python_function as _translate, \
                    strip_meta, TranslationError
                impl = _translate(args.file, args.func, spec)
            out_dict = strip_meta(impl)
            with open(args.out, "w", encoding="utf-8") as fh:
                json.dump(out_dict, fh, indent=2)
            post = out_dict.get("post", {})
            n_clauses = len(post.get("And", [])) if isinstance(post, dict) and "And" in post else 1
            print(f"Translated {args.func} -> {args.out}  ({n_clauses} post clause(s))")
        except TranslationError as e:
            print(f"TranslationError: {e}", file=sys.stderr)
            sys.exit(1)

    else:  # machine
        print("Calling LLM to synthesise state machine...")
        sm = synthesize_machine(args.desc, api_key)
        sm = normalise_machine(sm)

        out_path = args.out
        with open(out_path, "w", encoding="utf-8") as f:
            json.dump(sm, f, indent=2)
        print(f"Machine spec written to {out_path}")


if __name__ == "__main__":
    main()
