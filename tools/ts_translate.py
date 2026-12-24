"""
ts_translate.py — Deterministic TypeScript function body → UTP Design JSON (no LLM).

Supported subset
----------------
- Params : number, boolean, string (unannotated → Int)
- Return types : number, boolean, string, tuple [T, T, ...]
- Statements : const/let/var declaration with initializer, compound assignment
  (+=, -=, *=), simple assignment, if/else, return,
  bounded C-style for-loops and nested bounded for-loops
  ('/=' and '%=' are UNSUPPORTED — D10/B3)
- For-loop heads : for (let i = start; i < end; i++)
                   for (let i = start; i <= end; i++)
                   for (let i = start; i < end; i += 1)
- Loop bodies : simple/const assignment, '+=' accumulation,
                nested bounded for-range loops
- Loop closed forms (m = count, a = start, v = loop variable):
    acc += c    → acc + m*c
    acc += v    → acc + (m*a + m*(m-1)//2)
    acc += k*v  → acc + k*(m*a + m*(m-1)//2)   (k free of v)
    var = expr  → expr   (var must be NEW: not defined before the loop — B1)
- Expressions : +, -, *, unary -, comparisons
  (===, !==, ==, !=, <, <=, >, >=), logical ops (&&, ||, !),
  integer/boolean literals, variable names,
  Math.floor(a / b) — only with a POSITIVE integer-literal divisor b (B3);
  bare '/' and '%' are UNSUPPORTED (D10/B3),
  Math.abs(x), Math.min(a,b), Math.max(a,b)
- Ternary expr ? a : b only in direct return position

Unsupported (raises TranslationError):
- while, do, switch/case, class, interface, import, new, this
- async/await, generators, arrow functions, template literals
- try/catch/throw, typeof, instanceof, void
- Attribute access other than Math.xxx()
- Function calls other than Math.xxx()
- Ternary in non-return position
- '%' and '%=' (sign-of-dividend semantics differ from Z3 euclidean mod — B3)
- Math.floor(a / b) with non-positive-literal or variable divisor (B3)

Usage
-----
    from ts_translate import translate_ts_function, strip_meta, TranslationError
    impl = translate_ts_function("banking.ts", "transfer", spec=None)
    clean = strip_meta(impl)
"""

import re, copy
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


# Module-level sets refreshed per translation call.
_STR_VARS: set = set()
_BOOL_PARAM_VARS: set = set()
_LOOP_CTX = {"stack": [], "closed": set()}

# ---------------------------------------------------------------------------
# Lexer
# ---------------------------------------------------------------------------

_KEYWORDS = {
    "function", "export", "const", "let", "var", "return",
    "if", "else", "true", "false", "for", "while", "do",
    "class", "interface", "type", "import", "new", "this",
    "typeof", "instanceof", "void", "switch", "case", "break",
    "continue", "default", "try", "catch", "finally", "throw",
    "async", "await", "yield", "namespace", "declare", "abstract",
    "implements", "extends", "super", "enum", "in", "of",
    "readonly", "public", "private", "protected", "static",
}

_UNSUPPORTED_KW = {
    "while", "do", "class", "interface", "import", "new",
    "this", "typeof", "instanceof", "void", "switch",
    "try", "catch", "finally", "throw", "async", "await",
    "yield", "namespace", "declare", "abstract",
    "implements", "extends", "super", "enum", "in",
}

_TOKEN_RE = re.compile(
    r"""
    (?P<WS>    [ \t\r\n]+)
    |(?P<LINE> //[^\n]*)
    |(?P<BLCK> /\*.*?\*/)
    |(?P<NUM>  \d+(?:\.\d+)?)
    |(?P<STR>  "(?:[^"\\]|\\.)*"|'(?:[^'\\]|\\.)*')
    |(?P<IDENT>[a-zA-Z_$][a-zA-Z0-9_$]*)
    |(?P<OP>   ===|!==|&&|\|\||=>|<=|>=|\+\+|--|[+\-*%]=|/=|!=|==|[+\-*/%<>!])
    |(?P<PUNC> [(){}\[\],.;:?=])
    """,
    re.VERBOSE | re.DOTALL,
)

_TK_NUM = "NUM"; _TK_STR = "STR"; _TK_IDENT = "IDENT"
_TK_KW  = "KW";  _TK_OP  = "OP";  _TK_PUNCT = "PUNC"
_TK_EOF = "EOF"


def tokenize(source: str) -> list:
    """Return list of (type, value, line) triples, with a trailing EOF."""
    tokens = []
    line = 1
    for m in _TOKEN_RE.finditer(source):
        kind = m.lastgroup
        val  = m.group()
        cur_line = line
        line += val.count("\n")
        if kind in ("WS", "LINE", "BLCK"):
            continue
        if kind == "NUM":
            raw = val
            # D9: float literals (2.5, 1e3, etc.) are not sound as integers.
            if '.' in raw or 'e' in raw.lower():
                # Emit a sentinel keyword that _parse_primary will reject with a
                # clear TranslationError about float literals.
                tokens.append((_TK_KW, "__float_literal__", cur_line))
            else:
                n = int(raw)
                # B-bigint: integer literals whose absolute value exceeds
                # Number.MAX_SAFE_INTEGER (2^53) are not represented exactly
                # by the TS 'number' type (9007199254740993 === 9007199254740992).
                if abs(n) > 9007199254740992:
                    tokens.append((_TK_KW, "__big_literal__", cur_line))
                else:
                    tokens.append((_TK_NUM, n, cur_line))
        elif kind == "STR":
            tokens.append((_TK_STR, val[1:-1], cur_line))
        elif kind == "IDENT":
            tk = _TK_KW if val in _KEYWORDS else _TK_IDENT
            tokens.append((tk, val, cur_line))
        elif kind == "OP":
            tokens.append((_TK_OP, val, cur_line))
        elif kind == "PUNC":
            tokens.append((_TK_PUNCT, val, cur_line))
    tokens.append((_TK_EOF, "", line))
    return tokens


# ---------------------------------------------------------------------------
# Parser
# ---------------------------------------------------------------------------

class _Parser:
    def __init__(self, tokens: list, src_name: str):
        self.tokens = tokens
        self.pos = 0
        self.src = src_name

    # ── token accessors ──────────────────────────────────────────────────────

    def _ty(self):   return self.tokens[self.pos][0]
    def _val(self):  return self.tokens[self.pos][1]
    def _line(self): return self.tokens[self.pos][2]

    def _advance(self):
        t = self.tokens[self.pos]
        if t[0] != _TK_EOF:
            self.pos += 1
        return t

    def _peek(self, offset: int = 1):
        p = self.pos + offset
        return self.tokens[p] if p < len(self.tokens) else self.tokens[-1]

    def _at(self, ty, val=None):
        if self._ty() != ty:
            return False
        return val is None or self._val() == val

    def _skip_if(self, ty, val=None):
        if self._at(ty, val):
            self._advance(); return True
        return False

    def _expect_punct(self, ch: str):
        if self._at(_TK_PUNCT, ch):
            return self._advance()
        raise TranslationError(
            f"Line {self._line()}: expected '{ch}', got {self._val()!r}")

    def _expect_ident(self):
        if self._ty() == _TK_IDENT:
            return self._advance()
        raise TranslationError(
            f"Line {self._line()}: expected identifier, got {self._val()!r}")

    def _expect_op(self, op: str):
        if self._at(_TK_OP, op) or self._at(_TK_PUNCT, op):
            return self._advance()
        raise TranslationError(
            f"Line {self._line()}: expected '{op}', got {self._val()!r}")

    # ── block skippers ───────────────────────────────────────────────────────

    def _skip_braced_block(self):
        assert self._at(_TK_PUNCT, "{")
        depth = 1; self._advance()
        while depth > 0 and self._ty() != _TK_EOF:
            if self._at(_TK_PUNCT, "{"): depth += 1
            elif self._at(_TK_PUNCT, "}"): depth -= 1
            self._advance()

    def _skip_paren_block(self):
        assert self._at(_TK_PUNCT, "(")
        depth = 1; self._advance()
        while depth > 0 and self._ty() != _TK_EOF:
            if self._at(_TK_PUNCT, "("): depth += 1
            elif self._at(_TK_PUNCT, ")"): depth -= 1
            self._advance()

    # ── type annotation parsing ──────────────────────────────────────────────

    def _parse_ts_type(self):
        """Return type string, or list of type strings for tuple types."""
        if self._at(_TK_PUNCT, "["):
            self._advance()
            types = []
            while not self._at(_TK_PUNCT, "]"):
                types.append(self._parse_simple_type())
                if not self._skip_if(_TK_PUNCT, ","):
                    break
            self._expect_punct("]")
            return types
        return self._parse_simple_type()

    def _parse_simple_type(self):
        if self._at(_TK_IDENT):
            name = self._val(); self._advance()
            # consume generic args like Array<number>
            if self._at(_TK_OP, "<"):
                depth = 1; self._advance()
                while depth > 0 and self._ty() != _TK_EOF:
                    if self._at(_TK_OP, "<"): depth += 1
                    elif self._at(_TK_OP, ">"): depth -= 1
                    self._advance()
            return name
        if self._at(_TK_KW, "void"):
            self._advance(); return "void"
        self._advance()
        return "unknown"

    # ── function discovery ──────────────────────────────────────────────────

    def find_function(self, func_name: str) -> dict:
        while self._ty() != _TK_EOF:
            if self._at(_TK_KW, "export"):
                self._advance()
                if self._at(_TK_KW, "async"):
                    self._advance()
                if not self._at(_TK_KW, "function"):
                    continue
            if self._at(_TK_KW, "function"):
                self._advance()
                if self._at(_TK_IDENT, func_name):
                    self._advance()
                    return self._parse_function_rest()
                # not our function — skip its params and body entirely
                while not (self._at(_TK_PUNCT, "(") or self._ty() == _TK_EOF):
                    self._advance()
                if self._at(_TK_PUNCT, "("):
                    self._skip_paren_block()
                while not (self._at(_TK_PUNCT, "{") or self._ty() == _TK_EOF):
                    self._advance()
                if self._at(_TK_PUNCT, "{"):
                    self._skip_braced_block()
                continue
            self._advance()
        raise TranslationError(f"Function '{func_name}' not found in {self.src}")

    def _parse_function_rest(self) -> dict:
        params = self.parse_params()
        ret_type = None
        if self._at(_TK_PUNCT, ":"):
            self._advance()
            ret_type = self._parse_ts_type()
        body = self.parse_block()
        return {"params": params, "ret_type": ret_type, "body": body}

    # ── params ───────────────────────────────────────────────────────────────

    def parse_params(self) -> list:
        self._expect_punct("(")
        params = []
        while not self._at(_TK_PUNCT, ")"):
            while self._at(_TK_KW) and self._val() in (
                    "readonly", "public", "private", "protected", "static"):
                self._advance()
            if self._ty() not in (_TK_IDENT, _TK_KW):
                raise TranslationError(
                    f"Line {self._line()}: expected parameter name")
            name = self._val(); self._advance()
            self._skip_if(_TK_PUNCT, "?")
            ty_str = "number"
            if self._at(_TK_PUNCT, ":"):
                self._advance()
                ty_str = self._parse_simple_type()
            if self._at(_TK_OP, "="):
                self._advance()
                self.parse_expr()  # consume default, discard
            params.append({"name": name, "_ty_str": ty_str})
            if not self._skip_if(_TK_PUNCT, ","):
                break
        self._expect_punct(")")
        return params

    # ── block + statements ───────────────────────────────────────────────────

    def parse_block(self) -> list:
        self._expect_punct("{")
        stmts = []
        while not self._at(_TK_PUNCT, "}"):
            if self._ty() == _TK_EOF:
                raise TranslationError("Unexpected EOF inside block")
            s = self.parse_stmt()
            if s is not None:
                stmts.append(s)
        self._expect_punct("}")
        return stmts

    def parse_stmt(self):
        if self._at(_TK_PUNCT, ";"):
            self._advance(); return None
        if self._at(_TK_KW) and self._val() in ("const", "let", "var"):
            return self._parse_var_decl()
        if self._at(_TK_KW, "return"):
            return self._parse_return()
        if self._at(_TK_KW, "if"):
            return self._parse_if()
        if self._at(_TK_KW, "for"):
            return self._parse_for()
        if self._at(_TK_KW):
            kw = self._val()
            if kw in _UNSUPPORTED_KW:
                raise TranslationError(
                    f"Line {self._line()}: unsupported construct '{kw}' — cannot translate")
        if self._at(_TK_IDENT):
            name = self._val()
            nxt = self._peek()
            # assignment: name OP_ASSIGN expr ;
            if nxt[0] == _TK_OP and nxt[1] in ("+=", "-=", "*=", "/=", "%="):
                self._advance(); op = self._val(); self._advance()
                val = self.parse_expr(); self._skip_if(_TK_PUNCT, ";")
                return {"kind": "Assign", "name": name, "op": op, "value": val}
            if nxt[0] == _TK_PUNCT and nxt[1] == "=":
                self._advance(); self._advance()
                val = self.parse_expr(); self._skip_if(_TK_PUNCT, ";")
                return {"kind": "Assign", "name": name, "op": "=", "value": val}
            if nxt[0] == _TK_OP and nxt[1] in ("++", "--"):
                self._advance(); inc = self._val(); self._advance()
                self._skip_if(_TK_PUNCT, ";")
                return {"kind": "Assign", "name": name,
                        "op": "+=" if inc == "++" else "-=",
                        "value": {"kind": "Num", "value": 1}}
        raise TranslationError(
            f"Line {self._line()}: unexpected statement token {self._val()!r}")

    def _parse_var_decl(self):
        self._advance()  # skip const/let/var
        name = self._expect_ident()[1]
        if self._at(_TK_PUNCT, ":"):
            self._advance(); self._parse_ts_type()
        self._expect_op("=")
        value = self.parse_expr(); self._skip_if(_TK_PUNCT, ";")
        return {"kind": "VarDecl", "name": name, "value": value}

    def _parse_return(self):
        self._advance()  # skip 'return'
        if self._at(_TK_PUNCT, ";") or self._at(_TK_PUNCT, "}"):
            self._skip_if(_TK_PUNCT, ";")
            return {"kind": "Return", "value": None}
        value = self.parse_expr(); self._skip_if(_TK_PUNCT, ";")
        return {"kind": "Return", "value": value}

    def _parse_if(self):
        self._advance()  # skip 'if'
        self._expect_punct("("); test = self.parse_expr(); self._expect_punct(")")
        cons = self.parse_block() if self._at(_TK_PUNCT, "{") else [self.parse_stmt()]
        alt = []
        if self._at(_TK_KW, "else"):
            self._advance()
            if self._at(_TK_KW, "if"):
                alt = [self._parse_if()]
            else:
                alt = self.parse_block() if self._at(_TK_PUNCT, "{") else [self.parse_stmt()]
        return {"kind": "If", "test": test, "consequent": cons, "alternate": alt}

    def _parse_for(self):
        self._advance()  # skip 'for'
        self._expect_punct("(")
        # init: let/var/const i = start
        if not (self._at(_TK_KW) and self._val() in ("let", "var", "const")):
            raise TranslationError(
                f"Line {self._line()}: for-loop init must be let/var/const decl")
        self._advance()
        loop_var = self._expect_ident()[1]
        if self._at(_TK_PUNCT, ":"):
            self._advance(); self._parse_ts_type()
        self._expect_op("=")
        start_expr = self.parse_expr()
        self._expect_punct(";")
        # test: i < end or i <= end
        test_expr = self.parse_expr()
        self._expect_punct(";")
        # update: i++, ++i, i += 1
        update_kind = self._parse_for_update(loop_var)
        self._expect_punct(")")
        body = self.parse_block() if self._at(_TK_PUNCT, "{") else [self.parse_stmt()]
        return {"kind": "For", "loop_var": loop_var,
                "start": start_expr, "test": test_expr, "body": body}

    def _parse_for_update(self, loop_var: str) -> str:
        # ++i
        if self._at(_TK_OP, "++"):
            self._advance()
            if self._at(_TK_IDENT, loop_var):
                self._advance()
            return "++"
        if self._at(_TK_IDENT, loop_var):
            self._advance()
            if self._at(_TK_OP, "++"):
                self._advance(); return "++"
            if self._at(_TK_OP, "--"):
                self._advance(); return "--"
            if self._at(_TK_OP, "+="):
                self._advance()
                if not self._at(_TK_NUM, 1):
                    raise TranslationError(
                        f"Line {self._line()}: only 'i += 1' is supported as for update")
                self._advance(); return "++"
        raise TranslationError(
            f"Line {self._line()}: unsupported for-loop update (expected i++ or i+=1)")

    # ── expression parsing (recursive descent, lowest→highest precedence) ────

    def parse_expr(self):
        return self._parse_ternary()

    def _parse_ternary(self):
        e = self._parse_or()
        if self._at(_TK_PUNCT, "?"):
            self._advance()
            cons = self._parse_ternary()
            self._expect_punct(":")
            alt  = self._parse_ternary()
            return {"kind": "Ternary", "test": e, "consequent": cons, "alternate": alt}
        return e

    def _parse_or(self):
        l = self._parse_and()
        while self._at(_TK_OP, "||"):
            self._advance()
            r = self._parse_and()
            l = {"kind": "BinOp", "op": "||", "left": l, "right": r}
        return l

    def _parse_and(self):
        l = self._parse_equality()
        while self._at(_TK_OP, "&&"):
            self._advance()
            r = self._parse_equality()
            l = {"kind": "BinOp", "op": "&&", "left": l, "right": r}
        return l

    def _parse_equality(self):
        l = self._parse_relational()
        while self._at(_TK_OP) and self._val() in ("===", "!==", "==", "!="):
            op = self._val(); self._advance()
            r  = self._parse_relational()
            l  = {"kind": "BinOp", "op": op, "left": l, "right": r}
        return l

    def _parse_relational(self):
        l = self._parse_additive()
        while self._at(_TK_OP) and self._val() in ("<", "<=", ">", ">="):
            op = self._val(); self._advance()
            r  = self._parse_additive()
            l  = {"kind": "BinOp", "op": op, "left": l, "right": r}
        return l

    def _parse_additive(self):
        l = self._parse_multiplicative()
        while self._at(_TK_OP) and self._val() in ("+", "-"):
            op = self._val(); self._advance()
            r  = self._parse_multiplicative()
            l  = {"kind": "BinOp", "op": op, "left": l, "right": r}
        return l

    def _parse_multiplicative(self):
        l = self._parse_unary()
        while self._at(_TK_OP) and self._val() in ("*", "/", "%"):
            op = self._val(); self._advance()
            r  = self._parse_unary()
            l  = {"kind": "BinOp", "op": op, "left": l, "right": r}
        return l

    def _parse_unary(self):
        if self._at(_TK_OP, "-"):
            self._advance()
            return {"kind": "UnaryOp", "op": "-", "operand": self._parse_unary()}
        if self._at(_TK_OP, "!"):
            self._advance()
            return {"kind": "UnaryOp", "op": "!", "operand": self._parse_unary()}
        if self._at(_TK_OP, "+"):
            self._advance(); return self._parse_unary()
        return self._parse_primary()

    def _parse_primary(self):
        if self._at(_TK_NUM):
            v = self._val(); self._advance()
            return {"kind": "Num", "value": v}
        # D9: float literal sentinel emitted by tokenize()
        if self._at(_TK_KW, "__float_literal__"):
            raise TranslationError(
                f"Line {self._line()}: float literal encountered — TS non-integer "
                "semantics are not supported (D9)")
        # B-bigint: literal exceeding Number.MAX_SAFE_INTEGER
        if self._at(_TK_KW, "__big_literal__"):
            raise TranslationError(
                f"Line {self._line()}: integer literal exceeds "
                "Number.MAX_SAFE_INTEGER (2^53) — TS 'number' cannot represent "
                "this value exactly. UNSUPPORTED (B-bigint).")
        if self._at(_TK_KW, "true"):
            self._advance(); return {"kind": "Bool", "value": True}
        if self._at(_TK_KW, "false"):
            self._advance(); return {"kind": "Bool", "value": False}
        if self._at(_TK_PUNCT, "("):
            self._advance(); e = self.parse_expr()
            self._expect_punct(")"); return e
        if self._at(_TK_PUNCT, "["):
            self._advance(); elts = []
            while not self._at(_TK_PUNCT, "]"):
                elts.append(self.parse_expr())
                if not self._skip_if(_TK_PUNCT, ","): break
            self._expect_punct("]")
            return {"kind": "Array", "elements": elts}
        if self._at(_TK_IDENT):
            name = self._val(); self._advance()
            if self._at(_TK_PUNCT, "."):
                self._advance()
                member = self._expect_ident()[1]
                if not self._at(_TK_PUNCT, "("):
                    raise TranslationError(
                        f"Line {self._line()}: attribute access '{name}.{member}' — "
                        "only Math.floor/abs/min/max are supported")
                if name != "Math":
                    raise TranslationError(
                        f"Line {self._line()}: method call '{name}.{member}()' — "
                        "only Math.xxx() calls are supported")
                allowed = ("floor", "abs", "min", "max", "ceil", "round")
                if member not in allowed:
                    raise TranslationError(
                        f"Line {self._line()}: Math.{member}() is not supported — "
                        f"allowed: {allowed}")
                self._expect_punct("("); args = []
                while not self._at(_TK_PUNCT, ")"):
                    args.append(self.parse_expr())
                    if not self._skip_if(_TK_PUNCT, ","): break
                self._expect_punct(")")
                return {"kind": "MathCall", "func": member, "args": args}
            if self._at(_TK_PUNCT, "("):
                raise TranslationError(
                    f"Line {self._line()}: function call '{name}(...)' — "
                    "only Math.xxx() calls are supported")
            return {"kind": "Name", "id": name}
        if self._at(_TK_STR):
            v = self._val(); self._advance()
            return {"kind": "Str", "value": v}
        raise TranslationError(
            f"Line {self._line()}: unexpected token {self._val()!r} in expression")


# ---------------------------------------------------------------------------
# Type helpers
# ---------------------------------------------------------------------------

def _ty_from_ts_type(ts_ty: str) -> str:
    return {"number": "Int", "boolean": "Bool", "string": "Str",
            "bigint": "Int", "float": "Float",
            "int": "Int", "bool": "Bool"}.get(ts_ty, "Int")


def _extract_params(func_data: dict) -> list:
    return [{"name": p["name"], "ty": _ty_from_ts_type(p.get("_ty_str", "number"))}
            for p in func_data["params"]]


def _determine_return_names(func_data: dict, spec: Optional[dict]) -> list:
    if spec and spec.get("returns"):
        return [r["name"] for r in spec["returns"]]
    ret_type = func_data.get("ret_type")
    if ret_type is None:
        return ["result"]
    if isinstance(ret_type, list):
        return [f"result_{i}" for i in range(len(ret_type))]
    return ["result"]


def _return_annotation_tys(func_data: dict, arity: int) -> list:
    ret_type = func_data.get("ret_type")
    if ret_type is None:
        return ["Int"] * arity
    if isinstance(ret_type, list):
        return [_ty_from_ts_type(t) for t in ret_type]
    return [_ty_from_ts_type(ret_type)] * arity


# ---------------------------------------------------------------------------
# Expression → UTP Expr IR
# ---------------------------------------------------------------------------

def _expr_to_ir(node: dict, symtab: dict):
    kind = node["kind"]

    if kind == "Num":
        v = node["value"]
        # B4: TS integer literals > Number.MAX_SAFE_INTEGER (2^53-1) have
        # been silently rounded in the JS source, so their int value in Python
        # differs from what Node executed. UNSUPPORTED.
        _MAX_SAFE_INT = 9007199254740991
        if isinstance(v, int) and abs(v) > _MAX_SAFE_INT:
            raise TranslationError(
                f"Integer literal {v} exceeds Number.MAX_SAFE_INTEGER — "
                "precision cannot be guaranteed in JavaScript. UNSUPPORTED."
            )
        return {"IntLit": v}
    if kind == "Bool":
        return {"BoolLit": node["value"]}
    if kind == "Str":
        return {"StrLit": node["value"]}

    if kind == "Name":
        name = node["id"]
        if name == "true":  return {"BoolLit": True}
        if name == "false": return {"BoolLit": False}
        if name in _LOOP_CTX["closed"]:
            raise TranslationError(
                f"Loop variable '{name}' referenced after its loop — "
                "post-loop value is not tracked")
        if name in symtab:
            val = symtab[name]
            if isinstance(val, _CondExpr):
                raise TranslationError(
                    f"Variable '{name}' received a conditional assignment inside a "
                    f"for-loop ('var = expr' where the loop may execute 0 times) — "
                    f"cannot be used inside a larger expression. "
                    f"Return '{name}' directly, or restructure to use '+=' accumulation."
                )
            return copy.deepcopy(val)
        return {"Var": name}

    if kind == "BinOp":
        op = node["op"]
        # D10: bare division '/' is IEEE 754 in TypeScript — not sound as IntDiv.
        # Only Math.floor(a / b) is permitted (handled by MathCall below).
        if op == "/":
            raise TranslationError(
                "Operator '/' in expression context is not supported — "
                "TS '/' is IEEE 754 float division, not integer division. "
                "Use Math.floor(a / b) for integer division (D10)")
        # B3: TS '%' has truncated (sign-of-dividend) semantics. Z3 'mod' is
        # euclidean (always non-negative remainder). They agree only when the
        # dividend is non-negative — not statically guaranteeable. UNSUPPORTED.
        if op == "%":
            raise TranslationError(
                "TS '%' operator — truncated (sign-of-dividend) semantics differ "
                "from Z3 euclidean mod. Use Math.floor(a / b) for integer division "
                "and restructure to avoid modulo. UNSUPPORTED (B3).")
        lhs = _expr_to_ir(node["left"],  symtab)
        rhs = _expr_to_ir(node["right"], symtab)
        mapping = {"+": "Add", "-": "Sub", "*": "Mul"}
        if op not in mapping:
            raise TranslationError(
                f"Operator '{op}' cannot appear in arithmetic expression context")
        return {mapping[op]: [lhs, rhs]}

    if kind == "UnaryOp":
        if node["op"] == "-":
            return {"Neg": _expr_to_ir(node["operand"], symtab)}
        raise TranslationError(
            f"Unary '{node['op']}' cannot appear in arithmetic expression context")

    if kind == "MathCall":
        func = node["func"]; args = node["args"]
        if func == "floor":
            if len(args) != 1:
                raise TranslationError("Math.floor() requires one argument")
            # D10: Math.floor(a / b) is the ONLY sound integer division —
            # rewrite the division node directly into IntDiv.
            # B3: divisor must be a positive integer literal — Z3 euclidean div
            # may differ from Math.floor(a/b) when b < 0 or b is not a literal.
            arg = args[0]
            if (isinstance(arg, dict) and arg.get("kind") == "BinOp"
                    and arg.get("op") == "/"):
                b_node = arg["right"]
                b_is_pos_lit = (b_node.get("kind") == "Num"
                                and isinstance(b_node.get("value"), int)
                                and b_node["value"] > 0)
                if not b_is_pos_lit:
                    raise TranslationError(
                        "Math.floor(a / b): divisor must be a positive integer literal. "
                        "Z3 euclidean div may differ from Math.floor(a/b) when b < 0 "
                        "or b is not a literal. UNSUPPORTED (B3).")
                a_ir = _expr_to_ir(arg["left"],  symtab)
                b_ir = _expr_to_ir(b_node, symtab)
                return {"IntDiv": [a_ir, b_ir]}
            return _expr_to_ir(arg, symtab)
        if func == "abs":
            if len(args) != 1:
                raise TranslationError("Math.abs() requires one argument")
            return {"Abs": _expr_to_ir(args[0], symtab)}
        if func in ("min", "max"):
            if len(args) != 2:
                raise TranslationError(f"Math.{func}() requires two arguments")
            a = _expr_to_ir(args[0], symtab); b = _expr_to_ir(args[1], symtab)
            diff   = {"Sub":  [copy.deepcopy(a), copy.deepcopy(b)]}
            sumab  = {"Add":  [copy.deepcopy(a), copy.deepcopy(b)]}
            absdiff = {"Abs": diff}
            if func == "min":
                return {"IntDiv": [{"Sub": [sumab, absdiff]}, {"IntLit": 2}]}
            else:
                return {"IntDiv": [{"Add": [sumab, absdiff]}, {"IntLit": 2}]}
        raise TranslationError(f"Math.{func}() is not supported")

    if kind == "Array":
        raise TranslationError(
            "Array literal in expression context — only valid in return statement")
    if kind == "Ternary":
        raise TranslationError(
            "Ternary operator in expression context — "
            "only direct 'return cond ? a : b' is supported")

    raise TranslationError(f"Unsupported expression kind '{kind}'")


# ---------------------------------------------------------------------------
# Expression → UTP Pred IR
# ---------------------------------------------------------------------------

_CMP_OPS = {"===", "!==", "==", "!=", "<", "<=", ">", ">="}


def _ts_type_of(node: dict, symtab: dict):
    """Static operand type of a TS expression node: 'Int' | 'Bool' | 'Str' | None.

    None means the type cannot be determined — comparisons over such operands
    must be rejected (audit: mixed-type / unknown-type comparisons)."""
    kind = node.get("kind")
    if kind == "Bool":
        return "Bool"
    if kind == "Num":
        return "Int"
    if kind == "Str":
        return "Str"
    if kind == "Name":
        nid = node.get("id")
        if nid in ("true", "false"):
            return "Bool"
        if nid in _BOOL_PARAM_VARS:
            return "Bool"
        if nid in _STR_VARS:
            return "Str"
        val = symtab.get(nid)
        if isinstance(val, dict):
            if "BoolLit" in val: return "Bool"
            if "IntLit"  in val: return "Int"
            if "StrLit"  in val: return "Str"
            for k in ("Add", "Sub", "Mul", "IntDiv", "Neg", "Abs"):
                if k in val: return "Int"
            if "Cmp" in val: return "Bool"
            if "Var" in val:
                # Unsubstituted Var: if it names a known bool/str param, type
                # is already returned above; a plain Var for a number param → Int.
                return "Int"
        return None
    if kind == "BinOp":
        op = node.get("op")
        if op in _CMP_OPS or op in ("&&", "||"):
            return "Bool"
        if op in ("+", "-", "*", "/"):
            return "Int"
        return None
    if kind == "UnaryOp":
        if node.get("op") == "!":
            return "Bool"
        if node.get("op") == "-":
            return "Int"
        return None
    if kind == "MathCall":
        return "Int"
    return None


def _pred_to_ir(node: dict, symtab: dict):
    kind = node["kind"]

    if kind == "Bool":
        return "True" if node["value"] else "False"
    if kind == "Name":
        if node["id"] == "true":  return "True"
        if node["id"] == "false": return "False"
        val = symtab.get(node["id"])
        if node["id"] in _BOOL_PARAM_VARS or (isinstance(val, dict) and "BoolLit" in val):
            return {"Cmp": {"lhs": _expr_to_ir(node, symtab), "op": "Eq",
                            "rhs": {"BoolLit": True}}}
        raise TranslationError(
            f"Variable '{node['id']}' has type 'number' — using a number as a boolean "
            "condition is not supported (implicit truthiness). "
            "Use an explicit comparison (e.g. 'a !== 0'). UNSUPPORTED.")

    if kind == "BinOp":
        op = node["op"]
        cmp_map = {"===": "Eq", "!==": "Ne", "==": "Eq", "!=": "Ne",
                   "<": "Lt", "<=": "Le", ">": "Gt", ">=": "Ge"}
        if op in cmp_map:
            left, right = node["left"], node["right"]
            lt = _ts_type_of(left,  symtab)
            rt = _ts_type_of(right, symtab)
            # Both sides must resolve to the same type.
            # Ordering operators (<, <=, >, >=) only make sense for Int operands.
            if lt is None or rt is None:
                raise TranslationError(
                    f"Comparison '{op}': operand type could not be determined — "
                    "only comparisons between clearly Int or clearly Bool values "
                    "are supported. UNSUPPORTED.")
            if lt != rt:
                raise TranslationError(
                    f"Comparison '{op}' mixes operand types ({lt} vs {rt}) — "
                    "boolean/integer type mismatch is not supported. "
                    "Use an explicit comparison with matching types. UNSUPPORTED.")
            if op in ("<", "<=", ">", ">=") and lt != "Int":
                raise TranslationError(
                    f"Ordering operator '{op}' requires Int operands, got {lt}. "
                    "UNSUPPORTED.")
            return {"Cmp": {"lhs": _expr_to_ir(node["left"], symtab),
                            "op":  cmp_map[op],
                            "rhs": _expr_to_ir(node["right"], symtab)}}
        if op == "&&":
            return {"And": [_pred_to_ir(node["left"], symtab),
                            _pred_to_ir(node["right"], symtab)]}
        if op == "||":
            return {"Or": [_pred_to_ir(node["left"], symtab),
                           _pred_to_ir(node["right"], symtab)]}
        raise TranslationError(f"Operator '{op}' cannot appear in predicate context")

    if kind == "UnaryOp" and node["op"] == "!":
        return {"Not": _pred_to_ir(node["operand"], symtab)}

    raise TranslationError(f"Cannot convert expression kind '{kind}' to a predicate")


# ---------------------------------------------------------------------------
# Statement → paths
# ---------------------------------------------------------------------------

def _augmented_to_binop(op: str) -> str:
    # D10: '/=' is IEEE 754 float division — not supported.
    if op == "/=":
        raise TranslationError(
            "Operator '/=' is not supported — TS '/=' is float division (D10)")
    # B3: '%=' has truncated (sign-of-dividend) semantics — Z3 mod is euclidean.
    if op == "%=":
        raise TranslationError(
            "Operator '%=' is not supported — TS '%' has sign-of-dividend semantics "
            "that differ from Z3 euclidean mod. UNSUPPORTED (B3).")
    mapping = {"+=": "Add", "-=": "Sub", "*=": "Mul"}
    if op not in mapping:
        raise TranslationError(f"Unsupported assignment operator '{op}'")
    return mapping[op]


def _apply_assign(stmt: dict, symtab: dict) -> None:
    kind = stmt["kind"]; name = stmt["name"]
    if kind == "VarDecl":
        # B3: reject redeclaration of an outer-scope variable (shadowing).
        if name in symtab:
            raise TranslationError(
                f"Variable '{name}' is already declared in an outer scope — "
                "inner redeclaration (let/const shadowing) is not supported. UNSUPPORTED."
            )
        symtab[name] = _expr_to_ir(stmt["value"], symtab); return
    op = stmt["op"]
    rhs = _expr_to_ir(stmt["value"], symtab)
    if op == "=":
        symtab[name] = rhs
    else:
        cur = copy.deepcopy(symtab.get(name, {"Var": name}))
        # B1: _CondExpr cannot feed an augmented assignment.
        if isinstance(cur, _CondExpr):
            raise TranslationError(
                f"Variable '{name}' received a conditional assignment inside a "
                f"for-loop and cannot be used with '{op}' afterwards. UNSUPPORTED."
            )
        symtab[name] = {_augmented_to_binop(op): [cur, rhs]}


def _eval_return_expr(expr: dict, symtab: dict):
    if expr["kind"] == "Array":
        return [_expr_to_ir(e, symtab) for e in expr["elements"]]
    # B1: a bare `return name` whose variable holds a _CondExpr (conditional
    # assignment inside a for-loop) must bypass _expr_to_ir, which rejects
    # _CondExpr inside larger expressions. _ret_equations emits the guarded
    # equalities that preserve zero-iteration semantics.
    if expr["kind"] == "Name":
        val = symtab.get(expr["id"])
        if isinstance(val, _CondExpr):
            return val
    return _expr_to_ir(expr, symtab)


def _stmts_to_paths(stmts: list, symtab: dict, path_cond: list) -> list:
    paths = []
    local_sym = copy.deepcopy(symtab)

    for i, stmt in enumerate(stmts):
        if stmt is None:
            continue
        kind = stmt["kind"]

        if kind == "Return":
            if stmt["value"] is None:
                raise TranslationError("'return' without a value is not supported")
            ret_val = stmt["value"]
            # Ternary in direct return: expand to two branches
            if ret_val["kind"] == "Ternary":
                cond = _pred_to_ir(ret_val["test"], local_sym)
                neg  = {"Not": copy.deepcopy(cond)}
                r_then = _eval_return_expr(ret_val["consequent"], local_sym)
                r_else = _eval_return_expr(ret_val["alternate"],  local_sym)
                paths.append({"cond": list(path_cond) + [cond],
                               "symtab": copy.deepcopy(local_sym), "ret": r_then})
                paths.append({"cond": list(path_cond) + [neg],
                               "symtab": copy.deepcopy(local_sym), "ret": r_else})
                return paths
            ret = _eval_return_expr(ret_val, local_sym)
            paths.append({"cond": list(path_cond),
                          "symtab": copy.deepcopy(local_sym), "ret": ret})
            return paths

        elif kind in ("VarDecl", "Assign"):
            _apply_assign(stmt, local_sym)

        elif kind == "If":
            cond = _pred_to_ir(stmt["test"], local_sym)
            neg  = {"Not": copy.deepcopy(cond)}
            rest = stmts[i + 1:]
            then_p = _stmts_to_paths(
                stmt["consequent"] + rest, copy.deepcopy(local_sym), path_cond + [cond])
            else_p = _stmts_to_paths(
                (stmt["alternate"] or []) + rest, copy.deepcopy(local_sym), path_cond + [neg])
            paths.extend(then_p); paths.extend(else_p)
            return paths

        elif kind == "For":
            _apply_for_range(stmt, local_sym)

        else:
            raise TranslationError(f"Unsupported statement kind '{kind}'")

    # Any path that reaches this point falls off the end of the function body
    # without a return statement (D8).  Raise so the unsound case is rejected
    # instead of silently producing an empty path list.
    raise TranslationError(
        "Function may fall through without returning a value on every path — "
        "missing return or missing else branch (D8)"
    )


# ---------------------------------------------------------------------------
# Bounded for-loop: closed-form translation
# ---------------------------------------------------------------------------

def _expr_mentions_var(ir, var_name: str) -> bool:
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


def _apply_for_range(stmt: dict, symtab: dict) -> None:
    loop_var   = stmt["loop_var"]
    start_node = stmt["start"]
    test_node  = stmt["test"]
    body_stmts = [s for s in stmt["body"] if s is not None]

    for s in body_stmts:
        # B-nested: nested for-loops are UNSUPPORTED.
        if s["kind"] == "For":
            raise TranslationError(
                "Nested for-loop — UNSUPPORTED (B-nested).")
        if s["kind"] not in ("VarDecl", "Assign"):
            raise TranslationError(
                f"Unsupported '{s['kind']}' inside for-loop body — "
                "only assignments are allowed")

    _LOOP_CTX["stack"].append(loop_var)
    try:
        start_ir = _expr_to_ir(start_node, symtab)
        # validate test: loop_var < end  or  loop_var <= end
        if (test_node["kind"] != "BinOp"
                or test_node["op"] not in ("<", "<=")
                or test_node["left"]["kind"] != "Name"
                or test_node["left"]["id"] != loop_var):
            raise TranslationError(
                f"For-loop test must be '{loop_var} < end' or '{loop_var} <= end'")
        end_ir    = _expr_to_ir(test_node["right"], symtab)
        inclusive = (test_node["op"] == "<=")

        # D7: iteration count must clamp to max(0, c) for negative bounds.
        # max(0, raw) = (raw + |raw|) // 2 — sound for any integer raw.
        def clamp_nonneg(raw_ir):
            return {"IntDiv": [
                {"Add": [copy.deepcopy(raw_ir), {"Abs": copy.deepcopy(raw_ir)}]},
                {"IntLit": 2}
            ]}
        raw_count = ({"Add": [{"Sub": [copy.deepcopy(end_ir),
                                       copy.deepcopy(start_ir)]},
                             {"IntLit": 1}]}
                     if inclusive else
                     {"Sub": [copy.deepcopy(end_ir), copy.deepcopy(start_ir)]})
        count_ir = clamp_nonneg(raw_count)

        loop_modified: set = set()
        for s in body_stmts:
            if s["kind"] in ("VarDecl", "Assign"):
                loop_modified.add(s["name"])

        # B-loopvar: reject if the loop body modifies the loop variable.
        if loop_var in loop_modified:
            raise TranslationError(
                f"Loop body modifies the loop variable '{loop_var}' — "
                "closed-form translation requires the loop variable to be "
                "read-only. UNSUPPORTED."
            )
        # B-bound: reject if the loop body modifies a variable used in the
        # bound — TS evaluates 'i < end' every iteration, so a body-modified
        # bound makes the fixed-count closed form WRONG.
        def _ir_vars(ir):
            if isinstance(ir, dict):
                if "Var" in ir: return {ir["Var"]}
                s = set()
                for v in ir.values(): s |= _ir_vars(v)
                return s
            if isinstance(ir, list):
                return set().union(*(_ir_vars(x) for x in ir))
            return set()
        bound_vars = _ir_vars(start_ir) | _ir_vars(end_ir)
        modified_bounds = bound_vars & loop_modified
        if modified_bounds:
            raise TranslationError(
                f"Loop body modifies {sorted(modified_bounds)!r} which appear in the "
                "loop bound — closed-form translation assumes bounds are fixed. UNSUPPORTED."
            )

        def sum_of_loop_var(m_ir, a_ir):
            tri = {"IntDiv": [
                {"Mul": [copy.deepcopy(m_ir),
                         {"Sub": [copy.deepcopy(m_ir), {"IntLit": 1}]}]},
                {"IntLit": 2}]}
            if a_ir == {"IntLit": 0}:
                return tri
            return {"Add": [{"Mul": [copy.deepcopy(m_ir), copy.deepcopy(a_ir)]}, tri]}

        # Triangular sums for D6 (see py_translate.py):
        #   tri_minus(m) = m*(m-1)//2   tri_plus(m) = m*(m+1)//2
        def tri_minus(m_ir):
            return {"IntDiv": [
                {"Mul": [copy.deepcopy(m_ir),
                         {"Sub": [copy.deepcopy(m_ir), {"IntLit": 1}]}]},
                {"IntLit": 2}]}
        def tri_plus(m_ir):
            return {"IntDiv": [
                {"Mul": [copy.deepcopy(m_ir),
                         {"Add": [copy.deepcopy(m_ir), {"IntLit": 1}]}]},
                {"IntLit": 2}]}

        pre_symtab = copy.deepcopy(symtab)
        # per_iter[v] = constant per-iteration increment of v (None = unknown)
        per_iter = {}
        # updated_in_body: vars updated earlier in this iteration (tri choice)
        updated_in_body = set()
        # eval_sym: pre-loop values with loop-modified vars left symbolic (D6)
        eval_sym = {k: v for k, v in pre_symtab.items()
                    if k not in loop_modified}

        for s in body_stmts:
            # B-nested: dead branch — already rejected in pre-check above.
            if s["kind"] == "For":
                raise TranslationError("Nested for-loop — UNSUPPORTED (B-nested).")
            name = s["name"]
            if s["kind"] == "VarDecl":
                # B3: reject shadowing of an outer-scope variable.
                if name in pre_symtab:
                    raise TranslationError(
                        f"Variable '{name}' is already declared in an outer scope — "
                        "inner const/let redeclaration is not supported. UNSUPPORTED."
                    )
                rhs_ir = _expr_to_ir(s["value"], eval_sym)
                if _expr_mentions_var(rhs_ir, loop_var):
                    raise TranslationError(
                        f"'const {name} = ...' in for-loop references loop var '{loop_var}'")
                if _expr_mentions_var(rhs_ir, name):
                    raise TranslationError(
                        f"'const {name} = {name} ...' in for-loop is "
                        f"self-referential — use '{name} += ...' instead (DX)")
                if any(_expr_mentions_var(rhs_ir, mv)
                       for mv in loop_modified if mv != name):
                    raise TranslationError(
                        f"'const {name} = ...' in for-loop depends on another "
                        f"loop-modified variable")
                # B1: 'const name = expr' inside a loop — when the loop is skipped
                # (count <= 0) the variable retains its pre-loop value.
                pre_val = copy.deepcopy(pre_symtab.get(name, {"Var": name}))
                # B1: chaining a second conditional assignment on top of an
                # earlier _CondExpr would nest non-serialisable objects.
                if isinstance(pre_val, _CondExpr):
                    raise TranslationError(
                        f"Variable '{name}' already holds a conditional assignment "
                        "from a previous loop and cannot be re-assigned. UNSUPPORTED."
                    )
                symtab[name] = _CondExpr(copy.deepcopy(count_ir), rhs_ir, pre_val)
                per_iter[name] = None
                continue
            # Assign
            op = s["op"]
            rhs_ir = _expr_to_ir(s["value"], eval_sym)
            # DX2: s += s (self-referential accumulation)
            if op == "+=" and _expr_mentions_var(rhs_ir, name):
                raise TranslationError(
                    f"'{name} += {name}' in for-loop is self-referential "
                    f"accumulation — cannot produce a sound closed form. UNSUPPORTED.")
            # D5: chain onto the running iteration-local accumulator.
            cur = copy.deepcopy(symtab.get(name, pre_symtab.get(name, {"Var": name})))
            # B1: a _CondExpr cannot be accumulated — it would leak into
            # the IR dict as a non-JSON-serialisable Python object.
            if isinstance(cur, _CondExpr):
                raise TranslationError(
                    f"Variable '{name}' holds a conditional assignment from a "
                    "previous loop ('var = expr') and cannot be accumulated with "
                    "'+=' inside or after another loop. UNSUPPORTED."
                )
            if op == "=":
                if _expr_mentions_var(rhs_ir, loop_var):
                    raise TranslationError(
                        f"'{name} = ...' in for-loop references loop var '{loop_var}'")
                if _expr_mentions_var(rhs_ir, name):
                    raise TranslationError(
                        f"'{name} = {name} ...' in for-loop is "
                        f"self-referential — use '{name} += ...' instead (DX)")
                if any(_expr_mentions_var(rhs_ir, mv)
                       for mv in loop_modified if mv != name):
                    raise TranslationError(
                        f"'{name} = ...' in for-loop depends on another "
                        f"loop-modified variable")
                # B1: 'name = expr' inside a loop — when the loop is skipped
                # (count <= 0) the variable retains its pre-loop value.
                pre_val = copy.deepcopy(pre_symtab.get(name, {"Var": name}))
                if isinstance(pre_val, _CondExpr):
                    raise TranslationError(
                        f"Variable '{name}' already holds a conditional assignment "
                        "from a previous loop and cannot be re-assigned. UNSUPPORTED."
                    )
                symtab[name] = _CondExpr(copy.deepcopy(count_ir), rhs_ir, pre_val)
                per_iter[name] = None
            elif op == "+=":
                if not _expr_mentions_var(rhs_ir, loop_var):
                    rhs_ref_modified = [mv for mv in loop_modified
                                        if mv != name
                                        and _expr_mentions_var(rhs_ir, mv)]
                    if not rhs_ref_modified:
                        # Pattern 1: acc += c
                        symtab[name] = {"Add": [cur, {"Mul": [copy.deepcopy(count_ir),
                                                           copy.deepcopy(rhs_ir)]}]}
                        prev = per_iter.get(name)
                        per_iter[name] = (copy.deepcopy(rhs_ir) if prev is None
                                          else {"Add": [copy.deepcopy(prev),
                                                        copy.deepcopy(rhs_ir)]})
                    elif (len(rhs_ref_modified) == 1
                          and rhs_ir == {"Var": rhs_ref_modified[0]}):
                        # D6: acc += v with known constant per-iter delta δv
                        ref_var = rhs_ref_modified[0]
                        delta_v = per_iter.get(ref_var)
                        if delta_v is None:
                            raise TranslationError(
                                f"'{name} += {ref_var}' in for-loop: "
                                f"per-iteration growth of '{ref_var}' is unknown — "
                                "cannot produce a closed form")
                        v0_ir = copy.deepcopy(pre_symtab.get(ref_var, {"Var": ref_var}))
                        tri = (tri_plus(count_ir) if ref_var in updated_in_body
                               else tri_minus(count_ir))
                        sigma = {"Add": [
                            {"Mul": [copy.deepcopy(count_ir), copy.deepcopy(v0_ir)]},
                            {"Mul": [copy.deepcopy(delta_v),  copy.deepcopy(tri)]},
                        ]}
                        symtab[name] = {"Add": [cur, sigma]}
                        per_iter[name] = None
                    else:
                        raise TranslationError(
                            f"'{name} += ...' in for-loop references "
                            f"loop-modified variable(s) {rhs_ref_modified} in an "
                            f"unsupported way — cannot produce a closed form")
                elif rhs_ir == {"Var": loop_var}:
                    # Pattern 2: acc += i
                    symtab[name] = {"Add": [cur, sum_of_loop_var(count_ir, start_ir)]}
                    per_iter[name] = None
                elif (isinstance(rhs_ir, dict) and "Mul" in rhs_ir
                      and isinstance(rhs_ir["Mul"], list) and len(rhs_ir["Mul"]) == 2):
                    a_ir_m, b_ir_m = rhs_ir["Mul"]
                    if a_ir_m == {"Var": loop_var} and not _expr_mentions_var(b_ir_m, loop_var):
                        k_ir = b_ir_m
                    elif b_ir_m == {"Var": loop_var} and not _expr_mentions_var(a_ir_m, loop_var):
                        k_ir = a_ir_m
                    else:
                        raise TranslationError(
                            f"acc += k*i: both sides reference loop var '{loop_var}'")
                    # Pattern 3: acc += k*i
                    symtab[name] = {"Add": [cur, {"Mul": [copy.deepcopy(k_ir),
                                                           sum_of_loop_var(count_ir, start_ir)]}]}
                    per_iter[name] = None
                else:
                    raise TranslationError(
                        f"'{name} += ...' in for-loop references '{loop_var}' in unsupported way")
            else:
                raise TranslationError(
                    f"Only '+=' and '=' are supported inside for-loop body (got '{op}')")
            updated_in_body.add(name)
    finally:
        _LOOP_CTX["stack"].pop()
        _LOOP_CTX["closed"].add(loop_var)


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
    return [{"Cmp": {"lhs": {"PrimedVar": return_names[0]},
                     "op": "Eq", "rhs": ret}}]


def _paths_to_post(paths: list, return_names: list):
    if len(paths) == 1:
        p = paths[0]
        eqs = _ret_equations(p["ret"], return_names)
        return eqs[0] if len(eqs) == 1 else {"And": eqs}
    branches = []
    for p in paths:
        eqs         = _ret_equations(p["ret"], return_names)
        guard_preds = p["cond"]
        if guard_preds:
            guard = guard_preds[0] if len(guard_preds) == 1 else {"And": guard_preds}
            rhs   = eqs[0]         if len(eqs) == 1          else {"And": eqs}
            branches.append({"Implies": [guard, rhs]})
        else:
            branches.append(eqs[0] if len(eqs) == 1 else {"And": eqs})
    return branches[0] if len(branches) == 1 else {"And": branches}


# ---------------------------------------------------------------------------
# Public API
# ---------------------------------------------------------------------------

def translate_ts_function(file_path: str, func_name: str,
                           spec: Optional[dict] = None) -> dict:
    """Translate a TypeScript function body to a UTP Design JSON dict.

    Parameters
    ----------
    file_path : str
        Path to the TypeScript source file.
    func_name : str
        Name of the function to translate.
    spec : dict or None
        Optional spec Design JSON.  Its ``returns`` list (when present)
        is used to name result variables so they align with the spec.

    Returns
    -------
    dict
        UTP Design JSON with extra ``_translator`` and ``_source`` keys.
        Call :func:`strip_meta` before passing to ``utp-verify``.

    Raises
    ------
    TranslationError
        When the function uses language features outside the supported subset.
    """
    source  = Path(file_path).read_text(encoding="utf-8", errors="replace")
    tokens  = tokenize(source)
    parser  = _Parser(tokens, str(file_path))
    func_data = parser.find_function(func_name)

    global _STR_VARS
    _STR_VARS = {p["name"] for p in func_data["params"]
                 if _ty_from_ts_type(p.get("_ty_str", "number")) == "Str"}
    global _BOOL_PARAM_VARS
    _BOOL_PARAM_VARS = {p["name"] for p in func_data["params"]
                        if _ty_from_ts_type(p.get("_ty_str", "number")) == "Bool"}
    _LOOP_CTX["stack"] = []
    _LOOP_CTX["closed"] = set()

    params       = _extract_params(func_data)
    return_names = _determine_return_names(func_data, spec)
    symtab       = {p["name"]: {"Var": p["name"]} for p in params}

    paths = _stmts_to_paths(func_data["body"], symtab, [])
    if not paths:
        raise TranslationError(
            f"No return statement found in '{func_name}' — cannot translate")

    arities = {_ret_arity(p["ret"]) for p in paths}
    if len(arities) > 1:
        raise TranslationError(
            f"'{func_name}' returns different tuple arities across branches: {arities}")
    arity = next(iter(arities))
    if len(return_names) != arity:
        return_names = [f"result_{i}" for i in range(arity)] if arity > 1 else ["result"]

    post    = _paths_to_post(paths, return_names)
    ret_ann = _return_annotation_tys(func_data, arity)
    returns = [{"name": n, "ty": ret_ann[i] if i < len(ret_ann) else "Int"}
               for i, n in enumerate(return_names)]

    return {
        "name":       func_name,
        "params":     params,
        "returns":    returns,
        "pre":        "True",
        "post":       post,
        "invariants": [],
        "_translator": "typescript-ast-v1",
        "_source":     f"{file_path}:{func_name}",
    }


def strip_meta(d: dict) -> dict:
    """Return a shallow copy of *d* with all keys starting with '_' removed."""
    return {k: v for k, v in d.items() if not k.startswith("_")}
