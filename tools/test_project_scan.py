"""
tools/test_project_scan.py — P0-4 regression tests for D4 and E2.

D4: project_scan must attempt code verification (--from-source) for
    supported languages (.py/.ts/.js), and record the result as
    "code_verified" in the ledger.  A scan that only checks spec
    consistency must NOT show status "code_verified".

E2: The spec written by run.py --keep-spec must land at the path
    project_scan expects, so the ledger captures the spec file and
    intent.  Same-named functions in different files must not collide.

Run:  python tools/test_project_scan.py
"""

import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE  = Path(__file__).resolve().parent
ROOT  = HERE.parent
RUN_PY = ROOT / "run.py"
SCAN_PY = HERE / "project_scan.py"


def _default_z3() -> Path:
    env = os.environ.get("UTP_Z3")
    if env:
        return Path(env)
    if sys.platform == "win32":
        return ROOT / "tools" / "z3-5.5.0-x64-win" / "bin" / "z3.exe"
    return ROOT / "tools" / "z3-5.5.0-x64-glibc-2.43" / "bin" / "z3"


Z3_PATH = _default_z3()

PASS = "PASS"
FAIL = "FAIL"
_results = []


def check(name: str, cond: bool, msg: str = ""):
    tag = PASS if cond else FAIL
    print(f"  {tag}  {name}" + (f" — {msg}" if msg else ""))
    _results.append(cond)


def run_cmd(argv, env_extra=None, cwd=None):
    env = os.environ.copy()
    if "UTP_Z3" not in env:
        env["UTP_Z3"] = str(Z3_PATH)
    env["UTP_FAKE_LLM"] = "1"
    env["PYTHONIOENCODING"] = "utf-8"
    env["PYTHONUTF8"] = "1"
    if env_extra:
        env.update(env_extra)
    r = subprocess.run(
        argv, capture_output=True, text=True,
        encoding="utf-8", errors="replace",
        env=env, cwd=str(cwd or ROOT),
    )
    return r.returncode, (r.stdout or "") + (r.stderr or "")


def _make_project(tmp_dir: Path):
    """Create a minimal two-file test project."""
    shop = tmp_dir / "shop"
    shop.mkdir()
    pay = tmp_dir / "pay"
    pay.mkdir()

    # shop/utils.py — Python function (supported)
    (shop / "utils.py").write_text(
        "def add(a: int, b: int) -> int:\n    return a + b\n",
        encoding="utf-8",
    )
    # pay/utils.py — same function name in a different file (E2 collision test)
    (pay / "utils.py").write_text(
        "def add(x: int, y: int) -> int:\n    return x + y\n",
        encoding="utf-8",
    )
    # shop/items.ts — TypeScript (supported)
    (shop / "items.ts").write_text(
        "export function count(n: number): number { return n + 1; }\n",
        encoding="utf-8",
    )


def run_all():
    print("project_scan: D4 / E2 regression suite")

    with tempfile.TemporaryDirectory() as _td:
        proj = Path(_td) / "proj"
        proj.mkdir()
        _make_project(proj)
        out_dir = proj / ".utp"

        # ── Run the full scan pipeline (--no-llm to avoid LLM calls) ──────
        print("Running project_scan on test project (--no-llm) ...")
        code, out = run_cmd(
            [sys.executable, str(SCAN_PY),
             "--project", str(proj),
             "--out",     str(out_dir),
             "--no-llm", "--no-lean",
             "--langs", ".py,.ts"],
        )
        print(f"  scan exit={code}")
        if code not in (0, 1):
            print(f"  scan stderr/stdout excerpt: {out[:300]}")

        ledger_path = out_dir / "ledger.json"
        check("D4/E2 scan produces ledger", ledger_path.exists())

        if not ledger_path.exists():
            print("  No ledger — cannot continue checks")
            return

        ledger = json.loads(ledger_path.read_text(encoding="utf-8"))
        funcs = {e["id"]: e for e in ledger.get("functions", [])}

        # ── D4 checks ──────────────────────────────────────────────────────
        print("\nD4: code_verified must be set for supported languages")

        py_entries = [e for e in ledger["functions"]
                      if e["lang"] == "python"]
        ts_entries = [e for e in ledger["functions"]
                      if e["lang"] == "typescript"]

        # Every Python/TS entry must carry a "code_verified" key
        check("D4 Python entries have code_verified key",
              all("code_verified" in e for e in py_entries),
              f"py entries: {[e['id'] for e in py_entries]}")
        check("D4 TS entries have code_verified key",
              all("code_verified" in e for e in ts_entries),
              f"ts entries: {[e['id'] for e in ts_entries]}")

        # A "passed" scan entry without code verification is D4.
        # After fix: status "passed" only if code_verified=True; otherwise
        # "spec_only" (consistent spec, code not checked) or "unsupported".
        for e in py_entries + ts_entries:
            if e.get("status") == "passed":
                check(f"D4 {e['func']} passed → code_verified True",
                      e.get("code_verified") is True,
                      f"status={e.get('status')} code_verified={e.get('code_verified')}")

        # ── E2 checks ──────────────────────────────────────────────────────
        print("\nE2: spec files land in ledger; same-named funcs don't collide")

        add_entries = [e for e in ledger["functions"] if e["func"] == "add"]
        check("E2 two add() entries (one per file)",
              len(add_entries) == 2,
              f"found {len(add_entries)}")

        # Both entries should have distinct spec_path values (no collision)
        if len(add_entries) == 2:
            paths = [e.get("spec_path") for e in add_entries]
            check("E2 add() spec_paths are distinct",
                  paths[0] != paths[1] and None not in paths,
                  f"paths={paths}")

        # Spec files referenced in ledger must actually exist on disk
        for e in ledger["functions"]:
            if e.get("spec_path"):
                sp = out_dir.parent / e["spec_path"]
                check(f"E2 spec file exists for {e['func']} in {e['file_rel']}",
                      sp.exists(), str(sp))

        # ── Summary ────────────────────────────────────────────────────────
        total = len(_results)
        passed = sum(_results)
        print("=" * 50)
        print(f"Results: {passed}/{total} passed")
        if passed < total:
            sys.exit(1)


if __name__ == "__main__":
    run_all()
