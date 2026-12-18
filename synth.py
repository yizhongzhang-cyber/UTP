"""
utp-synth: Python helper that extracts function signatures and
calls the Claude API to synthesize a UTP Design spec.

Usage:
    python synth.py --file mymodule.py --func transfer --req "moves amount from from_acc to to_acc, neither balance goes negative"

Output: a Design JSON that utp-verify can consume via `utp-verify check --spec out.json`
"""
import ast
import json
import re
import sys
import os
import argparse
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


# Relay endpoint and model: override with env vars if they change.
API_BASE = os.environ.get(
    "UTP_API_BASE", "https://apix.nz/v1/chat/completions"
)
API_MODEL = os.environ.get("UTP_MODEL", "claude-opus-5-5")

SYSTEM_PROMPT = """You are a formal methods expert specialising in UTP (Unifying Theories of Programming).
Given a function signature and a natural-language requirement, you produce a UTP Design as JSON.

The Design JSON schema:
{
  "name": "<function name>",
  "params": [{"name": "<var>", "ty": <Ty>}],
  "returns": [{"name": "<var>", "ty": <Ty>}],
  "pre": <Pred>,
  "post": <Pred>,
  "invariants": [<Pred>, ...]
}

Ty values: "Int" | "Bool" | "Str" | {"List": <Ty>} | {"Option": <Ty>}
- List parameters/returns use {"List": "Int"} for int lists, {"List": "Str"} for string lists.
- IMPORTANT: return variable NAMES must mirror the semantic outcome, not local
  variable names of any particular implementation (the spec is implementation-
  independent). E.g. for a transfer, returns may be named exactly like the
  params they update.

Pred schema (recursive):
  "True" | "False"
  {"Cmp": {"lhs": <Expr>, "op": "Eq"|"Ne"|"Lt"|"Le"|"Gt"|"Ge", "rhs": <Expr>}}
  {"And": [<Pred>, ...]}
  {"Or":  [<Pred>, ...]}
  {"Not": <Pred>}
  {"Implies": [<Pred>, <Pred>]}
  {"StrContains": {"haystack": <Expr>, "needle": <Expr>}}
  {"StrPrefix": {"prefix": <Expr>, "s": <Expr>}}
  {"StrSuffix": {"suffix": <Expr>, "s": <Expr>}}
  {"SeqContains": {"seq": <Expr>, "elem": <Expr>}}

Expr schema:
  {"Var": "<name>"}          -- pre-state variable
  {"PrimedVar": "<name>"}    -- post-state variable (value after the call)
  {"IntLit": <integer>}
  {"BoolLit": true|false}
  {"StrLit": "<string>"}
  {"Add": [<Expr>, <Expr>]}, {"Sub": [...]}, {"Mul": [...]}, {"Div": [...]}, {"Mod": [...]}
  {"Neg": <Expr>}
  {"StrLen": <Expr>}         -- length of a Str value
  {"SeqLen": <Expr>}         -- length of a List value
  {"SeqNth": [<Expr>, <Expr>]}      -- list element at index
  {"SeqConcat": [<Expr>, <Expr>]}   -- list concatenation
  {"StrConcat": [<Expr>, <Expr>]}   -- string concatenation

Rules:
- Use only Int arithmetic for numeric values (the SMT backend is integer arithmetic).
- Post-state values use PrimedVar; pre-state values use Var.
- Keep the spec minimal: capture the essential correctness properties, not implementation details.
- Invariants are properties that must hold after every call for every input the implementation accepts.
  Always include the safety invariants implied by the requirement (e.g. non-negativity bounds);
  they are the obligations used to catch missing guards in implementations.
- For string requirements, use Str predicates; for list requirements, use Seq predicates.
- Output ONLY valid JSON, no markdown fences, no explanation.
"""

def synthesize_spec(func_info: dict, requirement: str, api_key: str) -> dict:
    import requests

    user_msg = f"""Python function:
```python
{func_info['source']}
```

Parameters: {json.dumps(func_info['params'])}
Return annotation: {func_info['return_annotation']}

Requirement: {requirement}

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
            timeout=120,
        )
        resp.raise_for_status()
        body = resp.json()
    except requests.HTTPError as e:
        raise SystemExit(f"Relay returned HTTP {e.response.status_code}: {e.response.text[:500]}")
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
    import tempfile

    here = Path(__file__).resolve().parent
    verify_exe = here / "utp-verify" / "target" / "debug" / "utp-verify.exe"
    if not verify_exe.exists():
        verify_exe = here / "utp-verify" / "target" / "release" / "utp-verify.exe"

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
                timeout=120,
            )
            resp.raise_for_status()
            body = resp.json()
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
            design["_verified"] = True
            return design

        # Extract details for feedback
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
            timeout=120,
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
    here = Path(__file__).resolve().parent
    verify_exe = here / "utp-verify" / "target" / "release" / "utp-verify.exe"
    if not verify_exe.exists():
        verify_exe = here / "utp-verify" / "target" / "debug" / "utp-verify.exe"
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
            timeout=120,
        )
        resp.raise_for_status()
        body = resp.json()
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
            timeout=120,
        )
        resp.raise_for_status()
        body = resp.json()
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
            timeout=120,
        )
        resp.raise_for_status()
        body = resp.json()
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
            timeout=120,
        )
        resp.raise_for_status()
        body = resp.json()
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
    """Read the API key from a local file, never from argv or hardcode.

    Search order: UTP_KEY_FILE env var, then ./.anthropic-key next to this
    script, then ~/.anthropic-key. Falls back to ANTHROPIC_API_KEY only if
    no key file exists.
    """
    candidates = []
    env_file = os.environ.get("UTP_KEY_FILE")
    if env_file:
        candidates.append(env_file)
    here = os.path.dirname(os.path.abspath(__file__))
    candidates.append(os.path.join(here, ".anthropic-key"))
    home = os.path.expanduser("~")
    candidates.append(os.path.join(home, ".anthropic-key"))
    for path in candidates:
        if os.path.isfile(path):
            key = open(path, encoding="utf-8").read().strip()
            # Ignore the placeholder content and comment lines
            lines = [l.strip() for l in key.splitlines()
                     if l.strip() and not l.strip().startswith("#")]
            if lines and lines[0] != "sk-ant-PASTE-YOUR-KEY-HERE":
                return lines[0]
    env_key = os.environ.get("ANTHROPIC_API_KEY", "")
    if env_key:
        return env_key
    raise SystemExit(
        "No API key found. Create .anthropic-key next to synth.py "
        "(one line with your key), or set UTP_KEY_FILE to its path."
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
            timeout=120,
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


def _resolve_req(args, func_info: dict) -> str:
    """Return the requirement string from --req or --req-from-doc.

    Priority: --req wins over docstring. Raises SystemExit when neither
    source is available.
    """
    req = getattr(args, "req", "") or ""
    req_from_doc = getattr(args, "req_from_doc", False)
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
        raise SystemExit(
            f"--req-from-doc: no docstring or leading comment found "
            f"in {args.file}::{args.func} and --req not given"
        )
    raise SystemExit("--req is required (or use --req-from-doc to extract from source comments)")


def main():
    parser = argparse.ArgumentParser(description="Synthesise UTP specs (Design or StateMachine) via LLM")
    sub = parser.add_subparsers(dest="mode", required=True)

    p_any = sub.add_parser("auto", help="Auto-detect language and synthesise spec")
    p_any.add_argument("--file", required=True, help="Source file (any supported language)")
    p_any.add_argument("--func", required=True, help="Function/module name")
    p_any.add_argument("--req",  default="", help="Natural-language requirement (or use --req-from-doc)")
    p_any.add_argument("--req-from-doc", action="store_true",
                       help="Use docstring/leading comment as requirement (--req overrides)")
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
    p_vt.add_argument("--out",  default="spec.json", help="Output JSON file")

    p_ex = sub.add_parser("explain", help="LLM plain-language explanation of a counterexample (E1)")
    p_ex.add_argument("--spec-name", default="<spec>", help="Name of the failing spec")
    p_ex.add_argument("--details", default="-",
                      help="File containing failure details, or '-' for stdin")

    args = parser.parse_args()

    api_key = load_api_key()

    if args.mode == "auto":
        print(f"Auto-detecting language for {args.file}...")
        func_info = extract_any(args.file, args.func)
        print(f"  Language: {func_info.get('_lang', '?')}")
        print(f"  Signature: {func_info['source']}")

        req = _resolve_req(args, func_info)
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

        req = _resolve_req(args, func_info)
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

    else:  # machine
        print("Calling LLM to synthesise state machine...")
        sm = synthesize_machine(args.desc, api_key)
        sm = normalise_machine(sm)

        out_path = args.out
        with open(out_path, "w", encoding="utf-8") as f:
            json.dump(sm, f, indent=2)
        print(f"Machine spec written to {out_path}")

    if args.mode == "explain":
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


if __name__ == "__main__":
    main()
