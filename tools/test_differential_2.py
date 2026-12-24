import json, os, subprocess, sys, pathlib, re
import tempfile, shutil
# usage: python test_differential.py <repo root>   (needs node >= 22.18, UTP_Z3 set, release build)
ROOT = pathlib.Path(sys.argv[1]).resolve()
sys.path.insert(0, str(ROOT / "tools"))
import py_translate as PT, ts_translate as TT
EXE = str(ROOT / "utp-verify/target/release" / ("utp-verify.exe" if os.name == "nt" else "utp-verify"))
W = pathlib.Path(tempfile.mkdtemp())
BASE = {k: v for k, v in os.environ.items() if k not in ("UTP_LENIENT_VARS", "UTP_NO_CACHE")}
def run(args, **e):
    p = subprocess.run([EXE, *map(str, args)], capture_output=True, text=True, encoding="utf-8", errors="replace", env=dict(BASE, **e), cwd=W)
    return p.returncode, " / ".join(l.strip() for l in (p.stdout + p.stderr).splitlines() if l.strip())[:200]
def wr(n, o): (W / n).write_text(json.dumps(o) if not isinstance(o, str) else o, encoding="utf-8"); return W / n
def cmp(l, op, r): return {"Cmp": {"lhs": l, "op": op, "rhs": r}}
R = {"PrimedVar": "r"}; I = lambda n: {"IntLit": n}; V = lambda n: {"Var": n}
AB = [{"name": "a", "ty": "Int"}, {"name": "b", "ty": "Int"}]
def des(name, post, **k): return dict(dict(name=name, params=AB, returns=[{"name": "r", "ty": "Int"}], pre="True", post=post, invariants=[]), **k)
G = [(a, b) for a in range(-3, 4) for b in range(-3, 4)]

PY = {
"not_int": "if not a:\n    return 1\nreturn 0",
"and_int": "if a and b > 0:\n    return 1\nreturn 0",
"eq_true": "if a == True:\n    return 1\nreturn 0",
"bool_local": "x = a > 0\nif x:\n    return 1\nreturn 0",
"loop_neg_step_sum": "s = 0\nfor i in range(a, b, 1):\n    s += 2\nreturn s",
"acc_minus": "s = 0\nfor i in range(a):\n    s -= 1\nreturn s",
"loop_order": "s = 0\nt = 0\nfor i in range(a):\n    s += t\n    t += 1\nreturn s",
"loop_self_assign": "s = 1\nfor i in range(a):\n    s = s + b\nreturn s",
"loop_double": "s = 1\nfor i in range(a):\n    s += s\nreturn s",
"loop_assign_i": "s = 5\nfor i in range(a):\n    s = i\nreturn s",
"loop_assign_from_param_changed": "s = 5\nfor i in range(a):\n    s = b\n    b = 1\nreturn s",
"loop_in_else": "s = 1\nif a > 0:\n    s = 2\nelse:\n    for i in range(b):\n        s += 3\nreturn s",
"loop_then_if": "s = 0\nfor i in range(a):\n    s += 1\nif s > b:\n    return s\nreturn b",
"cond_then_if": "s = 5\nfor i in range(a):\n    s = b\nif s > 0:\n    return 1\nreturn 0",
"dead_code": "return a\nreturn b",
"mod_neg_dividend": "return (a - 5) % 4 + (b - 5) // 3",
"neg_pow_prec": "return -a * b - -b",
"min_nested": "return min(max(a, b), max(1, a))",
"pass_branch": "if a > 0:\n    pass\nelse:\n    a = 0\nreturn a",
}
TS = {
"if_int": "if (a) { return 1; } return 0;",
"not_int": "if (!a) { return 1; } return 0;",
"and_int": "if (a && b > 0) { return 1; } return 0;",
"tern_int": "return a ? 1 : 0;",
"siblings_let": "let r = 0; if (a > 0) { let x = 1; r = x; } else { let x = 2; r = x; } return r;",
"shadow_else": "let x = 1; if (a > 0) { x = 3; } else { let x = 2; } return x;",
"shadow_param": "if (a > 0) { let b = 9; } return b;",
"shadow_param_loop": "for (let i = 0; i < a; i++) { const b = 9; } return b;",
"inner_then_outer": "if (a > 0) { let x = 5; } let x = 1; return x;",
"bound_le_grows": "let s = 0; for (let i = 0; i <= a; i++) { a -= 1; s += 1; } return s;",
"bound_expr": "let s = 0; for (let i = 0; i < a + b; i++) { b -= 1; s += 1; } return s;",
"bound_alias": "let n = a; let s = 0; for (let i = 0; i < n; i++) { n -= 1; s += 1; } return s;",
"start_changed": "let k = a; let s = 0; for (let i = k; i < b; i++) { k += 1; s += 1; } return s;",
"step_plus_one": "let s = 0; for (let i = 0; i < a; i += 1) { s += i; } return s;",
"acc_minus": "let s = 0; for (let i = 0; i < a; i++) { s -= 1; } return s;",
"loop_order": "let s = 0; let t = 0; for (let i = 0; i < a; i++) { s += t; t += 1; } return s;",
"self_assign": "let s = 1; for (let i = 0; i < a; i++) { s = s + b; } return s;",
"cond_then_if": "let s = 5; for (let i = 0; i < a; i++) { s = b; } if (s > 0) { return 1; } return 0;",
"no_brace_if": "if (a > 0) return 1; else return b;",
"floor_plain": "return Math.floor(a) + Math.floor(-b / 2);",
"neg_zero_cmp": "if (-a === 0) { return 1; } return 0;",
"mul_mixed": "return -a * b - -b;",
"num_eq_true": "if (b === true) { return 1; } return 0;",
"true_eq_num": "if (true === b) { return 1; } return 0;",
"num_ne_false": "if (b !== false) { return 1; } return 0;",
"num_eq_num": "if (b === 2) { return 1; } return 0;",
"expr_eq_true": "if (b + 0 === true) { return 1; } return 0;",
"cmp_eq_true": "if ((b > 0) === true) { return 1; } return 0;",
"cmp_eq_cmp": "if ((a > 0) === (b > 0)) { return 1; } return 0;",
"cmp_lt_num": "if ((a > 0) < b) { return 1; } return 0;",
}
wr("t.py", "\n".join(f"def {n}(a: int, b: int) -> int:\n" + "\n".join("    " + l for l in s.split("\n")) for n, s in PY.items()))
wr("t.ts", "\n".join(f"function {n}(a: number, b: number): number {{ {s} }}" for n, s in TS.items()))
ns = {}; exec((W / "t.py").read_text(), ns)
wr("run.ts", (W / "t.ts").read_text() + "\nconst G=" + json.dumps(G) + ";const o:any={};for(const f of [" + ",".join(TS) + "]) o[f.name]=G.map(([a,b])=>f(a,b));console.log(JSON.stringify(o));")
nr = subprocess.run(["node", "--no-warnings", str(W / "run.ts")], capture_output=True, text=True, timeout=30)
if nr.returncode: print("NODE ERR", nr.stderr[:600])
truth = {"py": {n: [ns[n](a, b) for a, b in G] for n in PY}, "ts": json.loads(nr.stdout)}
def at(a, b): return {"And": [cmp(V("a"), "Eq", I(a)), cmp(V("b"), "Eq", I(b))]}
rng = {"And": [cmp(V("a"), "Ge", I(-3)), cmp(V("a"), "Le", I(3)), cmp(V("b"), "Ge", I(-3)), cmp(V("b"), "Le", I(3))]}
tally = {}
for lang, cases, mod, fn, f in (("py", PY, PT, "translate_python_function", "t.py"), ("ts", TS, TT, "translate_ts_function", "t.ts")):
    for n in cases:
        try: imp = mod.strip_meta(getattr(mod, fn)(str(W / f), n, None)); wr("i.json", imp)
        except mod.TranslationError as ex: res, info = "rejected(ok)", str(ex)[:90]
        except Exception as ex: res, info = "CRASH", f"{type(ex).__name__}: {ex}"[:120]
        else:
            def ask(d): return run(["refine", "--no-cache", "--spec", wr("s.json", des("spec", {"And": [{"Implies": [at(a, b), cmp(R, "Eq", I(t + d))]} for (a, b), t in zip(G, truth[lang][n])]}, pre=rng)), "--imp", W / "i.json"])
            c0, o0 = ask(0); c1, o1 = ask(1)
            res = "match" if c0 == 0 and c1 == 1 and "Error" not in o1 else "WRONG" if c0 == 1 and "refines" in o0 else "VACUOUS" if c0 == 0 and c1 == 0 else "OTHER"
            info = "" if res == "match" else f"{c0} {o0[:110]} || {c1} {o1[:60]}"
        tally[(lang, res)] = tally.get((lang, res), 0) + 1
        print(f"{lang} {n:27} {res:13} {info}")
print(tally)

shutil.rmtree(W, ignore_errors=True)
sys.exit(1 if any(r not in ('match', 'rejected(ok)') for _, r in tally) else 0)
