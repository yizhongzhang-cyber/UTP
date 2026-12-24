"""
tools/test_soundness.py — Stage-0 false-pass regression suite (P0-2).

Drives the REAL pipeline end-to-end:
  - the built utp-verify binary (release, else debug) for D1/D11 binary repros
  - python run.py with UTP_FAKE_LLM=1 for the D2/D3 pipeline repros

Every case corresponds to a defect in docs/roadmap-1.0-supplement.md §2.1.
Exit non-zero if any D1/D2/D3 regression fails. The D11 case is recorded as
"expected_fail_until_p06" (TODO(P0-6)): today's binary still exits 0 on the
unconstrained 99% threshold spec; P0-6 flips this to UNSUPPORTED exit 3 and
this suite's expectation with it.

Run:  python tools/test_soundness.py
"""

import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

HERE     = Path(__file__).resolve().parent
ROOT     = HERE.parent
RUN_PY   = ROOT / "run.py"


def _default_z3() -> Path:
    env = os.environ.get("UTP_Z3")
    if env:
        return Path(env)
    if sys.platform == "win32":
        return ROOT / "tools" / "z3-5.5.0-x64-win" / "bin" / "z3.exe"
    return ROOT / "tools" / "z3-5.5.0-x64-glibc-2.43" / "bin" / "z3"


def _utp_binary() -> Path:
    suffix = ".exe" if sys.platform == "win32" else ""
    rel = ROOT / "utp-verify" / "target" / "release" / f"utp-verify{suffix}"
    dbg = ROOT / "utp-verify" / "target" / "debug"   / f"utp-verify{suffix}"
    return rel if rel.exists() else dbg


Z3_PATH = _default_z3()
VERIFY  = _utp_binary()

PASS = "PASS"
FAIL = "FAIL"
_results = []


def check(name, cond, msg=""):
    tag = PASS if cond else FAIL
    print(f"  {tag}  {name}" + (f" — {msg}" if msg else ""))
    _results.append(cond)


def run_cmd(argv, env_extra=None):
    env = os.environ.copy()
    if "UTP_Z3" not in env:
        env["UTP_Z3"] = str(Z3_PATH)
    env["PYTHONIOENCODING"] = "utf-8"
    env["PYTHONUTF8"] = "1"
    if env_extra:
        env.update(env_extra)
    r = subprocess.run(
        argv, capture_output=True, text=True,
        encoding="utf-8", errors="replace", env=env, cwd=str(ROOT),
    )
    return r.returncode, (r.stdout or "") + (r.stderr or "")


def tmp_json(obj):
    f = tempfile.NamedTemporaryFile("w", suffix=".json", delete=False,
                                     encoding="utf-8")
    json.dump(obj, f)
    f.close()
    return f.name


def tmp_file(content, suffix):
    f = tempfile.NamedTemporaryFile("w", suffix=suffix, delete=False,
                                    encoding="utf-8")
    f.write(content)
    f.close()
    return f.name


def ok_design(name, int_lit):
    """Appendix-A D1 fixture: ok_observable design with post r' = int_lit."""
    return {
        "name": name,
        "params": [{"name": "x", "ty": "Int"}],
        "returns": [{"name": "r", "ty": "Int"}],
        "pre": "True",
        "post": {"Cmp": {"lhs": {"PrimedVar": "r"}, "op": "Eq",
                         "rhs": {"IntLit": int_lit}}},
        "invariants": [],
        "ok_observable": True,
    }


def run_all():
    print("soundness: stage-0 false-pass regressions (D1 D2 D3 D11 + dispatch)")

    # ── D1: r'=2 must NOT refine r'=1 when both declare ok_observable ─────
    print("D1: ok-observable pair, spec r'=1 vs impl r'=2 → refine must FAIL")
    s = tmp_json(ok_design("s", 1))
    i = tmp_json(ok_design("i", 2))
    code, out = run_cmd([str(VERIFY), "refine", "--spec", s, "--imp", i,
                         "--no-cache"])
    check("D1 refine exits 1", code == 1, f"exit={code}")
    os.unlink(s); os.unlink(i)

    # ── Positive control: correct impl JSON refines its spec ───────────────
    print("CTRL: transfer correct impl refines requirement spec (exit 0)")
    spec_p = ROOT / "examples" / "transfer_req_spec.json"
    imp_ok = ROOT / "examples" / "transfer_impl_correct.json"
    if spec_p.exists() and imp_ok.exists():
        code, _ = run_cmd([str(VERIFY), "refine", "--spec", str(spec_p),
                           "--imp", str(imp_ok), "--no-cache"])
        check("CTRL correct impl exits 0", code == 0, f"exit={code}")

    # ── D2: translation failure must exit 3 and never print VERIFIED ────────
    print("D2: --from-source on a while-loop body → UNSUPPORTED exit 3")
    pyf = tmp_file(
        "def transfer(from_balance: int, to_balance: int, amount: int):\n"
        "    while amount < 0:\n"
        "        amount += 1\n"
        "    return from_balance - amount - 999, to_balance\n",
        ".py")
    code, out = run_cmd(
        [sys.executable, str(RUN_PY), "--file", pyf, "--func", "transfer",
         "--req", "transfer moves amount", "--from-source",
         "--no-lean", "--no-explain"],
        env_extra={"UTP_FAKE_LLM": "1"})
    check("D2 exits 3", code == 3, f"exit={code}")
    check("D2 never VERIFIED", "VERIFIED" not in out)
    check("D2 says UNSUPPORTED", "UNSUPPORTED" in out)
    if code != 3:
        print("---- D2 pipeline output begin ----")
        print(out)
        print("---- D2 pipeline output end ------")
    os.unlink(pyf)

    # ── D3: spec-only run must not claim VERIFIED over code ─────────────────
    print("D3: no impl provided → SPEC CONSISTENT wording, exit 0")
    pyf = tmp_file("def add(a: int, b: int) -> int:\n    return a + b\n",
                   ".py")
    code, out = run_cmd(
        [sys.executable, str(RUN_PY), "--file", pyf, "--func", "add",
         "--req", "returns the sum", "--no-lean", "--no-explain"],
        env_extra={"UTP_FAKE_LLM": "1"})
    check("D3 exits 0", code == 0, f"exit={code}")
    check("D3 never VERIFIED", "VERIFIED" not in out)
    check("D3 says SPEC CONSISTENT", "SPEC CONSISTENT" in out)
    if code != 0:
        print("---- D3 pipeline output begin ----")
        print(out)
        print("---- D3 pipeline output end ------")
    os.unlink(pyf)

    # ── D11: threshold in (0,1) must be UNSUPPORTED (P0-6 landed) ───────────
    print("D11: unconstrained probabilistic spec, threshold 0.99 → UNSUPPORTED exit 3")
    prob = tmp_json({
        "type": "probabilistic", "name": "p",
        "params": [{"name": "x", "ty": "Int"}],
        "returns": [{"name": "r", "ty": "Int"}],
        "pre": "True", "post_certain": "True",
        "post_probable": {"Cmp": {"lhs": {"PrimedVar": "r"}, "op": "Eq",
                                  "rhs": {"IntLit": 42}}},
        "threshold": 0.99, "outcomes": 10,
    })
    code, out = run_cmd([str(VERIFY), "probabilistic", "--spec", prob,
                         "--no-cache"])
    check("D11 exits 3", code == 3, f"exit={code}")
    check("D11 says UNSUPPORTED", "UNSUPPORTED" in out)
    check("D11 never claims pass", "✓ post_probable attainable" not in out)
    os.unlink(prob)

    # Control: threshold = 1.0 keeps the sound validity path. An unforced
    # post_probable (r == 42 with pre True) must FAIL, not pass.
    print("D11c: threshold 1.0 unforced post_probable → exit 1 (REFUTED)")
    prob1 = tmp_json({
        "type": "probabilistic", "name": "p1",
        "params": [{"name": "x", "ty": "Int"}],
        "returns": [{"name": "r", "ty": "Int"}],
        "pre": "True", "post_certain": "True",
        "post_probable": {"Cmp": {"lhs": {"PrimedVar": "r"}, "op": "Eq",
                                  "rhs": {"IntLit": 42}}},
        "threshold": 1.0, "outcomes": 10,
    })
    code, out = run_cmd([str(VERIFY), "probabilistic", "--spec", prob1,
                         "--no-cache"])
    check("D11c threshold 1 unforced exits 1", code == 1, f"exit={code}")
    os.unlink(prob1)

    # ── P0-5: --from-source dispatch for .ts (gate opened) ─────────────────
    # E1a: .ts dispatch is now live (P0-5 fixed D5-D10 in ts_translate.py).
    # Expect exit 0 (PROVED) or 1 (REFUTED) — never 3 (UNSUPPORTED).
    # The pipeline must say "Translating .ts" and must never say "VERIFIED"
    # (the old pre-P0-2 vocabulary) or "UNSUPPORTED".
    print("E1a: .ts from-source → translation runs (P0-5 gate opened)")
    tsf = tmp_file(
        "export function transfer(from_balance: number, to_balance: number,"
        " amount: number): [number, number] {\n"
        "  const new_from = from_balance - amount;\n"
        "  const new_to = to_balance + amount;\n"
        "  return [new_from, new_to];\n"
        "}\n", ".ts")
    code, out = run_cmd(
        [sys.executable, str(RUN_PY), "--file", tsf, "--func", "transfer",
         "--req", "transfer moves amount", "--from-source",
         "--no-lean", "--no-explain"],
        env_extra={"UTP_FAKE_LLM": "1"})
    check("E1a ts exit 0 or 1", code in (0, 1), f"exit={code}")
    check("E1a ts says Translating .ts", "Translating .ts" in out, out[:120])
    check("E1a ts never UNSUPPORTED", "UNSUPPORTED" not in out)
    check("E1a ts never VERIFIED", "VERIFIED" not in out)
    os.unlink(tsf)

    print("E1b: .go from-source → UNSUPPORTED exit 3")
    gof = tmp_file("package main\nfunc Transfer() {}\n", ".go")
    code, out = run_cmd(
        [sys.executable, str(RUN_PY), "--file", gof, "--func", "Transfer",
         "--req", "transfer moves amount", "--from-source",
         "--no-lean", "--no-explain"],
        env_extra={"UTP_FAKE_LLM": "1"})
    check("E1b go exits 3", code == 3, f"exit={code}")
    check("E1b go says UNSUPPORTED", "UNSUPPORTED" in out)
    os.unlink(gof)

    # ── Summary ─────────────────────────────────────────────────────────────
    total = len(_results)
    passed = sum(_results)
    print("=" * 50)
    print(f"Results: {passed}/{total} passed")
    if passed < total:
        sys.exit(1)


if __name__ == "__main__":
    run_all()
