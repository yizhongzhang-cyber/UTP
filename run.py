"""
utp-run: end-to-end pipeline
  1. Extract function signature from source (language auto-detected)
  2. Synthesise UTP spec via LLM
  3. Verify spec consistency (check)
  4. If an impl JSON is provided, run refinement check
  5. Print a structured report (+ LLM fix suggestion on failure)

Usage examples:
  python run.py --file examples/banking.py --func transfer \
      --req "moves amount between accounts, neither balance goes negative"

  python run.py --file examples/banking.ts --func transfer --lang ts \
      --req "moves amount between accounts, neither balance goes negative"

  python run.py --file examples/banking.go --func Transfer --lang auto \
      --req "..." --impl examples/transfer_impl_buggy.json
"""

import argparse
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
import synth  # reuse key loading + relay config

# ---------------------------------------------------------------------------
# Config
# ---------------------------------------------------------------------------

HERE = Path(__file__).parent
SYNTH    = HERE / "synth.py"
VERIFY   = HERE / "utp-verify" / "target" / "debug" / "utp-verify.exe"
Z3_PATH  = HERE / "tools" / "z3-5.5.0-x64-win" / "bin" / "z3.exe"

PASS = "\033[32m✓\033[0m"
FAIL = "\033[31m✗\033[0m"
INFO = "\033[34m•\033[0m"

def step(label: str):
    print(f"\n{INFO} {label}", flush=True)

def ok(msg: str):
    print(f"  {PASS} {msg}", flush=True)

def fail(msg: str):
    print(f"  {FAIL} {msg}", flush=True)

def abort(msg: str):
    print(f"\n{FAIL} ABORTED: {msg}", flush=True)
    sys.exit(1)

# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------

def _synth_subcommand(file_path: str, lang: str) -> str:
    """Return the synth.py subcommand to use for this file/language combo."""
    ext = Path(file_path).suffix.lower()
    if lang == "py" or (lang == "auto" and ext == ".py"):
        return "function"
    if lang in ("ts", "js") or (lang == "auto" and ext in (".ts", ".tsx", ".js")):
        return "typescript"
    # go, java, cs, c, cpp, verilog, vhdl, or auto with any other extension
    return "auto"


def run_synth(src_file: str, func: str, req: str, out: Path, lang: str = "auto",
              prev_failure: str = None) -> dict:
    mode = _synth_subcommand(src_file, lang)
    lang_label = lang if lang != "auto" else Path(src_file).suffix.lstrip(".") or "auto"
    step(f"Synthesising UTP spec for `{func}` [{lang_label}] via LLM")
    extra_args = []
    if prev_failure:
        # Feed the Z3 failure report back to the LLM so the retry repairs it
        extra_args = ["--repair-hint", prev_failure[:2000]]
    result = subprocess.run(
        [sys.executable, str(SYNTH), mode,
         "--file", src_file,
         "--func", func,
         "--req",  req,
         "--out",  str(out)] + extra_args,
        capture_output=True, encoding="utf-8", errors="replace"
    )
    if result.returncode != 0:
        abort(result.stderr.strip() or result.stdout.strip())
    ok("Spec synthesised → " + str(out))
    return json.loads(out.read_text(encoding="utf-8"))


def run_check(spec_path: Path) -> tuple:
    """Returns (passed: bool, output: str)."""
    step("Checking spec consistency (Z3)")
    env = os.environ.copy()
    env["UTP_Z3"] = str(Z3_PATH)
    result = subprocess.run(
        [str(VERIFY), "check", "--spec", str(spec_path)],
        capture_output=True, encoding="utf-8", errors="replace", env=env
    )
    output = (result.stdout + result.stderr).strip()
    for line in output.splitlines():
        if line.strip():
            print("  " + line)
    if result.returncode == 0:
        ok("Spec is consistent")
        return True, output
    else:
        fail("Spec consistency check failed")
        return False, output


def run_refine(spec_path: Path, impl_path: str) -> tuple:
    step(f"Refinement check: `{Path(impl_path).name}` refines spec")
    env = os.environ.copy()
    env["UTP_Z3"] = str(Z3_PATH)
    result = subprocess.run(
        [str(VERIFY), "refine", "--spec", str(spec_path), "--imp", impl_path],
        capture_output=True, encoding="utf-8", errors="replace", env=env
    )
    details = (result.stdout + result.stderr).strip()
    for line in details.splitlines():
        if line.strip():
            print("  " + line)
    if result.returncode == 0:
        ok("Implementation satisfies spec")
        return True, details
    else:
        fail("Refinement check FAILED — implementation does not satisfy spec")
        return False, details


def format_counterexample(failure_details: str) -> str:
    """Reformat Z3 counterexample variables into a human-readable explanation.

    Splits raw 'varname = value' lines into inputs (pre-state) and outputs
    (post-state, identified by trailing ' or _post suffix), then formats them
    as: 'Inputs: x=1, y=2; Outputs: result'=-1 (violated postcondition)'.
    Returns the original text if no variable assignments are found.
    """
    import re
    assignments = re.findall(r"(\S+)\s*=\s*(-?\d+)", failure_details)
    if not assignments:
        return failure_details

    inputs, outputs = [], []
    for name, val in assignments:
        if name.endswith("'") or name.endswith("_post"):
            display = name if name.endswith("'") else name[:-5] + "'"
            outputs.append(f"{display}={val}")
        else:
            inputs.append(f"{name}={val}")

    parts = []
    if inputs:
        parts.append("Inputs: " + ", ".join(inputs))
    if outputs:
        parts.append("Outputs: " + ", ".join(outputs) + " (violated postcondition)")

    if not parts:
        return failure_details

    summary = "; ".join(parts)
    return failure_details + f"\n\nCounterexample summary: {summary}"


def print_spec_summary(spec: dict):
    name = spec.get("name", "?")
    pre  = spec.get("pre", {})
    post = spec.get("post", {})
    invs = spec.get("invariants", [])
    print(f"\n  Spec summary for `{name}`:")
    print(f"    Preconditions:  {_count(pre)} condition(s)")
    print(f"    Postconditions: {_count(post)} condition(s)")
    print(f"    Invariants:     {len(invs)}")


def _count(pred) -> int:
    if isinstance(pred, dict) and "And" in pred:
        return len(pred["And"])
    if isinstance(pred, str) and pred in ("True", "False"):
        return 0
    return 1


# ---------------------------------------------------------------------------
# LLM-assisted fix suggestions
# ---------------------------------------------------------------------------

def suggest_fix(py_file: str, func: str, req: str, failure_details: str):
    """Ask the LLM to turn a Z3 counterexample into a concrete fix."""
    step("Generating fix suggestion (LLM)")
    try:
        api_key = synth.load_api_key()
    except SystemExit as e:
        print(f"  (skipped: {e})")
        return

    source = Path(py_file).read_text(encoding="utf-8", errors="replace")

    try:
        import requests
        resp = requests.post(
            synth.API_BASE,
            headers={
                "Content-Type": "application/json",
                "Authorization": f"Bearer {api_key}",
            },
            json={
                "model": synth.API_MODEL,
                "messages": [
                    {"role": "system", "content": (
                        "You are a formal-methods code reviewer. A UTP-based "
                        "verifier has proven that a Python function fails its "
                        "requirement spec. Given the source code, the original "
                        "requirement, and the verifier's failure report, produce:\n"
                        "1. a one-sentence root cause;\n"
                        "2. the concrete fix as a Python code block (only the "
                        "changed function, complete and runnable);\n"
                        "3. which spec obligation the fix addresses. Be terse."
                    )},
                    {"role": "user", "content": (
                        f"Requirement:\n{req}\n\n"
                        f"Function `{func}` source:\n```python\n{source}\n```\n\n"
                        f"Verifier failure report:\n```\n{failure_details}\n```"
                    )},
                ],
            },
            timeout=120,
        )
        resp.raise_for_status()
        body = resp.json()
    except Exception as e:
        print(f"  (LLM suggestion unavailable: {e})")
        return

    content = (body.get("choices") or [{}])[0].get("message", {}).get("content", "")
    if content.strip():
        print(content.strip())
    else:
        print("  (empty response from LLM)")


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def main():
    parser = argparse.ArgumentParser(
        description="UTP end-to-end: synthesise spec, verify, check refinement"
    )
    parser.add_argument("--file", required=True, help="Source file (any supported language)")
    parser.add_argument("--lang", default="auto",
                        choices=["auto", "py", "ts", "go", "java", "cs", "c", "cpp", "verilog", "vhdl"],
                        help="Source language (default: auto-detect from extension)")
    parser.add_argument("--func", required=True, help="Function name")
    parser.add_argument("--req",  required=True, help="Natural-language requirement")
    parser.add_argument("--impl", default="",    help="Optional: implementation Design JSON to refine-check")
    parser.add_argument("--keep-spec", action="store_true",
                        help="Save synthesised spec to <func>_spec.json")
    args = parser.parse_args()

    print(f"\n{'='*55}")
    print(f"  UTP Verifier — {args.func}  ({Path(args.file).name})")
    print(f"{'='*55}")

    # Choose output path for spec
    if args.keep_spec:
        spec_path = HERE / f"{args.func}_spec.json"
    else:
        tmp = tempfile.NamedTemporaryFile(suffix=".json", delete=False)
        tmp.close()
        spec_path = Path(tmp.name)

    try:
        # 1. Synthesise with auto-retry loop (up to 3 attempts)
        MAX_SYNTH_RETRIES = 3
        spec = None
        spec_ok = False
        check_output = ""
        for attempt in range(1, MAX_SYNTH_RETRIES + 1):
            if attempt > 1:
                step(f"Re-synthesising spec (attempt {attempt}/{MAX_SYNTH_RETRIES})")
            spec = run_synth(args.file, args.func, args.req, spec_path, args.lang,
                             prev_failure=check_output if attempt > 1 else None)
            print_spec_summary(spec)
            spec_ok, check_output = run_check(spec_path)
            if spec_ok:
                break
            if attempt < MAX_SYNTH_RETRIES:
                fail(f"Spec failed Z3 check — retrying with failure feedback")

        # 3. Refinement (optional)
        refine_ok = True
        refine_details = ""
        if args.impl:
            refine_ok, refine_details = run_refine(spec_path, args.impl)

        # 4. Fix suggestion if anything failed
        if (not spec_ok or not refine_ok) and args.impl:
            failure_text = refine_details if not refine_ok else "Spec consistency check failed"
            failure_text = format_counterexample(failure_text)
            suggest_fix(args.file, args.func, args.req, failure_text)

        # 5. Final verdict
        print(f"\n{'='*55}")
        all_ok = spec_ok and refine_ok
        if all_ok:
            print(f"  {PASS}  VERIFIED — all obligations discharged")
        else:
            print(f"  {FAIL}  FAILED   — see details above")
        print(f"{'='*55}\n")
        sys.exit(0 if all_ok else 1)

    finally:
        if not args.keep_spec and spec_path.exists():
            spec_path.unlink()


if __name__ == "__main__":
    main()
