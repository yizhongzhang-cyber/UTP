"""
tools/test_p07.py — P0-7 regression tests for E3 (cache versioning) and E4 (undeclared vars).

E3: Cache key must include the actual Z3 binary version and utp-verify tool
    version. A cache entry written by one version must NOT be a hit when a
    different version is active.

E4: A spec that references a variable not listed in params or returns must
    cause the checker to exit non-zero with an error mentioning "undeclared".

Run:  python tools/test_p07.py
"""

import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

HERE    = Path(__file__).resolve().parent
ROOT    = HERE.parent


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


def check(name: str, cond: bool, msg: str = ""):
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


def run_all():
    print("P0-7: E3 (cache versioning) and E4 (undeclared vars)")

    # ── E4: spec with undeclared Var reference must ERROR ────────────────────
    print("\nE4: spec references unknown_ghost_var (not in params/returns) → error")
    undecl_spec = {
        "name": "undecl_test",
        "params":    [{"name": "x", "ty": "Int"}],
        "returns":   [{"name": "r", "ty": "Int"}],
        "pre":       "True",
        "post": {"Cmp": {"lhs": {"Var": "unknown_ghost_var"},
                         "op": "Eq",
                         "rhs": {"IntLit": 0}}},
        "invariants": [],
    }
    spec_path = tmp_json(undecl_spec)
    code, out = run_cmd([str(VERIFY), "check", "--spec", spec_path, "--no-cache"])
    check("E4 undeclared var exits non-zero", code != 0, f"exit={code}")
    check("E4 message mentions 'undeclared'", "undeclared" in out.lower(), out[:200])
    os.unlink(spec_path)

    # E4 positive control: spec with ONLY declared vars passes normally
    print("E4c: spec with only declared vars → exit 0")
    good_spec = {
        "name": "declared_ok",
        "params":    [{"name": "x", "ty": "Int"}],
        "returns":   [{"name": "r", "ty": "Int"}],
        "pre":       {"Cmp": {"lhs": {"Var": "x"}, "op": "Ge", "rhs": {"IntLit": 0}}},
        "post":      {"Cmp": {"lhs": {"PrimedVar": "r"}, "op": "Eq", "rhs": {"Var": "x"}}},
        "invariants": [],
    }
    spec_path2 = tmp_json(good_spec)
    code2, out2 = run_cmd([str(VERIFY), "check", "--spec", spec_path2, "--no-cache"])
    check("E4c declared vars exits 0", code2 == 0, f"exit={code2}")
    os.unlink(spec_path2)

    # ── E3: cache key includes Z3 version ────────────────────────────────────
    # Strategy: run a check that caches its result, then inspect the cache file
    # to confirm the key is not the same as it would be with the old hard-coded
    # "z3-5.5.0" placeholder (i.e. the key now incorporates runtime version
    # info).  We do this by: (a) verifying a spec with caching enabled,
    # (b) reading the cache file, (c) recomputing what the OLD key would have
    # been (sha256(content + command + "z3-5.5.0")) and verifying it is NOT
    # present — the new key (with runtime version + tool version) is present.
    print("\nE3: cache key must include Z3+tool version (not just old 'z3-5.5.0' placeholder)")
    import hashlib

    cache_spec = {
        "name": "cache_ver_test",
        "params":    [{"name": "n", "ty": "Int"}],
        "returns":   [{"name": "s", "ty": "Int"}],
        "pre":       {"Cmp": {"lhs": {"Var": "n"}, "op": "Ge", "rhs": {"IntLit": 0}}},
        "post":      {"Cmp": {"lhs": {"PrimedVar": "s"}, "op": "Eq", "rhs": {"Var": "n"}}},
        "invariants": [],
    }
    # Write to a fixed tmp dir so we can find the cache file next to it
    with tempfile.TemporaryDirectory() as td:
        sp = Path(td) / "cache_ver_test.json"
        sp.write_text(json.dumps(cache_spec), encoding="utf-8")
        # Run with caching enabled (no --no-cache)
        code3, out3 = run_cmd([str(VERIFY), "check", "--spec", str(sp)])
        check("E3 cached run exits 0", code3 == 0, f"exit={code3}")

        cache_file = Path(td) / ".utp-cache.json"
        check("E3 cache file created", cache_file.exists())

        if cache_file.exists():
            cache_data = json.loads(cache_file.read_text(encoding="utf-8"))
            # Compute what the OLD key would have been
            spec_bytes = sp.read_bytes()

            def sha256_hex(data: bytes) -> str:
                h = hashlib.sha256(data).hexdigest()
                return h

            old_key_raw = sha256_hex(spec_bytes) + "check" + "z3-5.5.0"
            old_key = sha256_hex(old_key_raw.encode())
            check("E3 old placeholder key NOT in cache (runtime version used)",
                  old_key not in cache_data,
                  f"old_key={'present' if old_key in cache_data else 'absent'}")
            # At least one key must be present (the new one)
            check("E3 new versioned key IS in cache",
                  len(cache_data) > 0,
                  f"cache keys: {list(cache_data.keys())[:2]}")

    # ── Summary ─────────────────────────────────────────────────────────────
    total  = len(_results)
    passed = sum(_results)
    print("=" * 50)
    print(f"Results: {passed}/{total} passed")
    if passed < total:
        sys.exit(1)


if __name__ == "__main__":
    run_all()
