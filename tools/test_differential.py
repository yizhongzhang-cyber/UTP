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
"assign_loop": "s = 5\nfor i in range(a):\n    s = b\nreturn s",
"assign_then_add": "s = 5\nfor i in range(a):\n    s = b\n    s += 1\nreturn s",
"add_then_assign": "s = 5\nfor i in range(a):\n    s += 1\n    s = b\nreturn s",
"assign_twice": "s = 5\nfor i in range(a):\n    s = b\n    s = 7\nreturn s",
"two_loops_assign": "s = 5\nfor i in range(a):\n    s = b\nfor i in range(b):\n    s = a\nreturn s",
"assign_loop_then_add_loop": "s = 5\nfor i in range(a):\n    s = b\nfor i in range(b):\n    s += 1\nreturn s",
"assign_loop_then_plus": "s = 5\nfor i in range(a):\n    s = b\ns += 1\nreturn s",
"nested_assign": "s = 5\nfor i in range(a):\n    for j in range(b):\n        s = 9\nreturn s",
"nested_add": "s = 0\nfor i in range(a):\n    for j in range(b):\n        s += 1\nreturn s",
"assign_in_if_then_loop": "s = 5\nif b > 0:\n    for i in range(a):\n        s = b\nreturn s",
"tuple_free_two": "s = 5\nt = 1\nfor i in range(a):\n    s = b\n    t += 2\nreturn t",
"twice": "s = 0\nfor i in range(a):\n    s += 1\nfor i in range(a):\n    s += 1\nreturn s",
"tri": "s = 0\nfor i in range(a):\n    s += i\nreturn s",
"rng_ab": "s = 0\nfor i in range(a, b):\n    s += i\nreturn s",
"loop_mutates_bound": "s = 0\nfor i in range(a):\n    a += 1\n    s += 1\nreturn s",
"loop_adds_param_changed": "s = 0\nfor i in range(a):\n    b += 1\n    s += b\nreturn s",
"loopvar_scaled": "s = 1\nfor i in range(b):\n    s += 3 * i\nreturn s",
"mod_pos": "return a % 3", "div_pos": "return a // 2", "div_neg": "return a // -2", "mod_var": "return a % b if b else 0",
"minmax": "return max(a, b) - min(a, 1)", "absd": "return abs(a - b)",
"elif_chain": "if a > 0:\n    return 1\nelif a == 0:\n    return b\nelse:\n    return -1",
"fallthrough": "x = 0\nif a > 0:\n    x = 1\nif b > 0:\n    x += 10\nreturn x",
"early_ret": "if a > b:\n    return a\nb = b * 2\nreturn b",
"param_reassign": "a = a + b\nb = a - b\na = a - b\nreturn a * 10 + b",
"andor": "if a > 0 and (b > 0 or not a > 2):\n    return 1\nreturn 0",
"sub_assoc": "return a - b - 1 - a * -b",
"truthy_int": "if a:\n    return 1\nreturn 0",
}
TS = {
"assign_loop": "let s = 5; for (let i = 0; i < a; i++) { s = b; } return s;",
"assign_then_add": "let s = 5; for (let i = 0; i < a; i++) { s = b; s += 1; } return s;",
"assign_twice": "let s = 5; for (let i = 0; i < a; i++) { s = b; s = 7; } return s;",
"two_loops_assign": "let s = 5; for (let i = 0; i < a; i++) { s = b; } for (let i = 0; i < b; i++) { s = a; } return s;",
"assign_loop_then_add_loop": "let s = 5; for (let i = 0; i < a; i++) { s = b; } for (let i = 0; i < b; i++) { s += 1; } return s;",
"assign_loop_then_plus": "let s = 5; for (let i = 0; i < a; i++) { s = b; } s += 1; return s;",
"nested_assign": "let s = 5; for (let i = 0; i < a; i++) { for (let j = 0; j < b; j++) { s = 9; } } return s;",
"twice": "let s = 0; for (let i = 0; i < a; i++) { s += 1; } for (let i = 0; i < a; i++) { s += 1; } return s;",
"tri_le": "let s = 0; for (let i = 1; i <= a; i++) { s += i; } return s;",
"rng_ab": "let s = 0; for (let i = a; i < b; i++) { s += i; } return s;",
"bound_shrinks": "let s = 0; for (let i = 0; i < a; i++) { a += -1; s += 1; } return s;",
"body_changes_i": "let s = 0; for (let i = 0; i < a; i++) { i += 1; s += 1; } return s;",
"shadow_if": "let x = 1; if (a > 0) { let x = 2; } return x;",
"shadow_if_const": "const x = b; if (a > 0) { const x = 7; } return x;",
"shadow_loop_const": "let x = 1; for (let i = 0; i < a; i++) { const x = b; } return x;",
"shadow_loop_var": "let i = 5; for (let i = 0; i < a; i++) { } return i;",
"mod3": "return a % 3;", "floor_pos": "return Math.floor(a / 2);", "floor_neg": "return Math.floor(a / -2);",
"floor_sum": "return Math.floor((a + b) / 2);", "floor_chain": "return Math.floor(a / 2 / 2);",
"minmax": "return Math.max(a, b) - Math.min(a, 1);", "absd": "return Math.abs(a - b);",
"tern": "return a > b ? a : b;", "tern_nested": "return a > 0 ? (b > 0 ? 1 : 2) : 3;",
"elseif": "if (a > 0) { return 1; } else if (a === 0) { return b; } else { return -1; }",
"fallthrough": "let x = 0; if (a > 0) { x = 1; } if (b > 0) { x += 10; } return x;",
"param_reassign": "a = a + b; b = a - b; a = a - b; return a * 10 + b;",
"andor": "if (a > 0 && (b > 0 || !(a > 2))) { return 1; } return 0;",
"or_and_prec": "if (a > 0 || b > 0 && a < -1) { return 1; } return 0;",
"sub_assoc": "return a - b - 1 - a * -b;",
"big_literal": "return 9007199254740993 - 9007199254740992 + a;",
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
