"""
utp-run: end-to-end pipeline
  1. Extract function signature from source (language auto-detected)
  2. Synthesise UTP spec via LLM
  3. Verify spec consistency (check)                          [Z3]
  4. Independently re-prove the same obligation               [Lean 4, --lean-out]
  5. If an impl JSON is provided, run refinement check        [Z3]
  6. Independently re-prove refinement obligations            [Lean 4, --lean-out]
  7. Print a structured report (+ LLM fix suggestion on failure)

Usage examples:
  python run.py --file examples/banking.py --func transfer \\
      --req "moves amount between accounts, neither balance goes negative"

  python run.py --file examples/banking.py --func transfer \\
      --req "..." --impl examples/transfer_impl_buggy.json

  # Skip Lean re-check (Z3 only, faster):
  python run.py --file examples/banking.go --func Transfer --lang auto \\
      --req "..." --no-lean
"""

import argparse
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
import synth  # reuse key loading + relay config

# Windows consoles often default to a legacy code page (e.g. GBK) that cannot
# encode ✓/✗/•. Force UTF-8 with replacement so the pipeline never crashes on
# a plain cmd window.
for _stream in (sys.stdout, sys.stderr):
    try:
        _stream.reconfigure(encoding="utf-8", errors="replace")
    except Exception:
        pass
if os.name == "nt":
    os.system("")  # enable VT escape sequences in classic cmd.exe

# ---------------------------------------------------------------------------
# Config
# ---------------------------------------------------------------------------

HERE = Path(__file__).parent
SYNTH    = HERE / "synth.py"
_EXE_SUFFIX = ".exe" if sys.platform == "win32" else ""
_RELEASE = HERE / "utp-verify" / "target" / "release" / f"utp-verify{_EXE_SUFFIX}"
_DEBUG   = HERE / "utp-verify" / "target" / "debug"   / f"utp-verify{_EXE_SUFFIX}"
VERIFY   = _RELEASE if _RELEASE.exists() else _DEBUG

def _default_z3() -> Path:
    env = os.environ.get("UTP_Z3")
    if env:
        return Path(env)
    if sys.platform == "win32":
        return HERE / "tools" / "z3-5.5.0-x64-win" / "bin" / "z3.exe"
    return HERE / "tools" / "z3-5.5.0-x64-glibc-2.43" / "bin" / "z3"

Z3_PATH  = _default_z3()

PASS = "\033[32m✓\033[0m"
FAIL = "\033[31m✗\033[0m"
INFO = "\033[34m•\033[0m"

def _find_lean():
    """Locate a Lean 4 executable: PATH first, then elan toolchain layouts."""
    candidates = []
    which = shutil.which("lean")
    if which:
        candidates.append(Path(which))
    home = Path.home()
    for tc in sorted((home / ".elan" / "toolchains").glob("leanprover--lean4--*"), reverse=True):
        exe = tc / "bin" / ("lean.exe" if os.name == "nt" else "lean")
        if exe.exists():
            candidates.append(exe)
    for c in candidates:
        if c.exists():
            return c
    return None

LEAN = _find_lean()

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


# ---------------------------------------------------------------------------
# Lean certificate emission + independent checking
# ---------------------------------------------------------------------------

def run_lean_check(spec_path: Path, cert_path: Path) -> tuple:
    """Emit a Lean 4 certificate for the check obligation and verify it.

    Returns (checked: bool or None, output: str). `None` means Lean is
    unavailable or the obligation was skipped as non-arithmetic — Z3's
    verdict stands alone in that case (recorded, not a failure)."""
    env = os.environ.copy()
    env["UTP_Z3"] = str(Z3_PATH)
    result = subprocess.run(
        [str(VERIFY), "check", "--spec", str(spec_path),
         "--lean-out", str(cert_path)],
        capture_output=True, encoding="utf-8", errors="replace", env=env
    )
    if result.returncode != 0:
        fail("Certificate emission failed — encoding suspect")
        return False, (result.stdout + result.stderr).strip()
    ok("Lean 4 certificate emitted → " + str(cert_path))
    return _lean_verify(cert_path)


def run_lean_refine(spec_path: Path, impl_path: str, cert_path: Path) -> tuple:
    env = os.environ.copy()
    env["UTP_Z3"] = str(Z3_PATH)
    result = subprocess.run(
        [str(VERIFY), "refine", "--spec", str(spec_path), "--imp", impl_path,
         "--lean-out", str(cert_path)],
        capture_output=True, encoding="utf-8", errors="replace", env=env
    )
    if result.returncode != 0:
        fail("Certificate emission failed — encoding suspect")
        return False, (result.stdout + result.stderr).strip()
    ok("Lean 4 certificate emitted → " + str(cert_path))
    return _lean_verify(cert_path)


def _lean_verify(cert_path: Path) -> tuple:
    """Run `lean <cert>`; exit 0 means the obligation is Lean-verified.

    A certificate whose only content is a skip notice cannot be checked and
    yields None (verdict left to Z3 alone)."""
    text = cert_path.read_text(encoding="utf-8", errors="replace")
    if "theorem" not in text:
        print("  (certificate contains no obligation — skipped as non-arithmetic)")
        return None, "no theorem in certificate"
    if LEAN is None:
        print("  (lean not found on PATH or ~/.elan — certificate not re-checked)")
        return None, "lean unavailable"
    step("Independent Lean 4 certificate check (omega)")
    result = subprocess.run(
        [str(LEAN), str(cert_path)],
        capture_output=True, encoding="utf-8", errors="replace"
    )
    out = (result.stdout + result.stderr).strip()
    if result.returncode == 0:
        ok("Lean re-proof passed — obligation independently verified")
        return True, out
    fail("Lean re-proof FAILED — dual-encoding mismatch, treat result as suspect")
    for line in out.splitlines()[:8]:
        if line.strip():
            print("  " + line)
    return False, out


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


def _maybe_explain(spec_name: str, details: str, args):
    """Print an LLM plain-language explanation of a counterexample.

    Guarded by --no-explain flag and UTP_NO_EXPLAIN=1 env var.
    Network or key errors are caught and printed without aborting the pipeline.
    """
    if getattr(args, "no_explain", False) or os.environ.get("UTP_NO_EXPLAIN", "") == "1":
        return
    try:
        api_key = synth.load_api_key()
    except SystemExit as e:
        print(f"  explanation unavailable: {e}")
        return
    try:
        text = synth.explain_counterexample(spec_name, details, api_key)
        print("--- LLM explanation ---")
        print(text)
    except Exception as e:
        print(f"explanation unavailable: {e}")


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
    except requests.HTTPError as e:
        sc = e.response.status_code
        hint = ""
        if sc == 401:
            hint = " — check your API key in .anthropic-key"
        elif sc == 429:
            hint = " — rate limited, try again shortly"
        print(f"  (LLM suggestion unavailable: HTTP {sc}{hint})")
        return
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

def run_batch_dir(spec_dir: str, output: str = "text", sarif_out: str = None,
                  no_cache: bool = True, filter_pat: str = None):
    """Batch-verify all JSON specs in `spec_dir` using utp-verify batch.
    Returns (pass_count, fail_count, skip_count).
    """
    step(f"Batch-verifying specs in {spec_dir}")
    env = os.environ.copy()
    env["UTP_Z3"] = str(Z3_PATH)
    cmd = [str(VERIFY), "batch", "--dir", spec_dir, "--output", output]
    if no_cache:
        cmd.append("--no-cache")
    if sarif_out:
        cmd += ["--sarif-out", sarif_out]
    if filter_pat:
        cmd += ["--filter", filter_pat]
    result = subprocess.run(cmd, capture_output=True, encoding="utf-8",
                            errors="replace", env=env)
    output_text = (result.stdout + result.stderr).strip()
    for line in output_text.splitlines():
        if line.strip():
            print("  " + line)
    # Parse summary line "Batch: N files  ✓ P  ✗ F  skip S"
    import re
    m = re.search(r"Batch:\s*(\d+)\s*files\s*✓\s*(\d+)\s*✗\s*(\d+)\s*skip\s*(\d+)",
                  output_text)
    if m:
        total, pcount, fcount, scount = int(m.group(1)), int(m.group(2)), int(m.group(3)), int(m.group(4))
        if fcount == 0:
            ok(f"All {pcount}/{total} specs passed ({scount} skipped)")
        else:
            fail(f"{fcount}/{total} specs FAILED ({pcount} passed, {scount} skipped)")
        return pcount, fcount, scount
    return 0, (1 if result.returncode != 0 else 0), 0


def main():
    parser = argparse.ArgumentParser(
        description="UTP end-to-end: synthesise spec, verify, check refinement"
    )
    # Mutually exclusive modes: single function or batch directory
    mode_group = parser.add_mutually_exclusive_group(required=True)
    mode_group.add_argument("--file", default=None,
                            help="Source file for single-function mode")
    mode_group.add_argument("--spec-dir", default=None,
                            help="Directory of pre-written JSON specs for batch mode")
    parser.add_argument("--lang", default="auto",
                        choices=["auto", "py", "ts", "go", "java", "cs", "c", "cpp", "verilog", "vhdl"],
                        help="Source language (default: auto-detect from extension)")
    parser.add_argument("--func", default=None,
                        help="Function name (required for --file mode)")
    parser.add_argument("--req",  default=None,
                        help="Natural-language requirement (required for --file mode)")
    parser.add_argument("--impl", default="",
                        help="Optional: implementation Design JSON to refine-check")
    parser.add_argument("--keep-spec", action="store_true",
                        help="Save synthesised spec to <func>_spec.json")
    parser.add_argument("--no-lean", action="store_true",
                        help="Skip Lean certificate emission and re-check")
    parser.add_argument("--no-explain", action="store_true",
                        help="Skip LLM counterexample explanation (also set UTP_NO_EXPLAIN=1)")
    parser.add_argument("--infer-intent", action="store_true", dest="infer_intent",
                        help="Infer requirement from function body via LLM (zero manual --req needed)")
    parser.add_argument("--module-ctx", default="", dest="module_ctx",
                        help="Optional project/module context sentence; primes --infer-intent with project-level understanding")
    parser.add_argument("--voted", action="store_true",
                        help="Use multi-model voting for spec synthesis (set UTP_MODELS=model1,model2,...)")
    parser.add_argument("--from-source", action="store_true", dest="from_source",
                        help="Translate Python function body to impl Design (no LLM); refine-checks against spec")
    parser.add_argument("--spec-out", default=None, dest="spec_out",
                        help="Write synthesised spec to this explicit path (overrides --keep-spec location)")
    # Batch-mode extras
    parser.add_argument("--output", default="text",
                        choices=["text", "json", "sarif"],
                        help="Output format for batch mode")
    parser.add_argument("--sarif-out", default=None,
                        help="Write aggregated SARIF to this file (batch mode)")
    parser.add_argument("--filter", default=None,
                        help="Glob filter for batch mode (e.g. 'solidity_*')")
    args = parser.parse_args()

    # ── Batch mode ───────────────────────────────────────────────────────────
    if args.spec_dir:
        print(f"\n{'='*55}")
        print(f"  UTP Batch Verifier — {args.spec_dir}")
        print(f"{'='*55}")
        pcount, fcount, _skip = run_batch_dir(
            args.spec_dir,
            output=args.output,
            sarif_out=args.sarif_out,
            no_cache=True,
            filter_pat=args.filter,
        )
        print(f"\n{'='*55}")
        if fcount == 0:
            print(f"  {PASS}  BATCH VERIFIED — {pcount} specs passed")
        else:
            print(f"  {FAIL}  BATCH FAILED   — {fcount} specs failed, {pcount} passed")
        print(f"{'='*55}\n")
        sys.exit(0 if fcount == 0 else 1)

    # ── Single-function mode ─────────────────────────────────────────────────
    if not args.func:
        parser.error("--func is required when using --file")
    if not args.req and not args.infer_intent:
        parser.error("--req is required (or use --infer-intent to auto-infer from function body)")

    # ── Resolve requirement: --req > --infer-intent (LLM reads the body) ──────
    if not args.req and args.infer_intent:
        if getattr(args, "voted", False):
            step("Multi-model voting synthesis (UTP_MODELS)")
        else:
            step("Inferring intent from function body (LLM)")
        try:
            api_key = synth.load_api_key()
        except SystemExit:
            api_key = ""
        try:
            func_info = synth.extract_any(args.file, args.func)
            body = synth.extract_function_body(args.file, args.func)
            if getattr(args, "voted", False) and os.environ.get("UTP_MODELS"):
                models = [m.strip() for m in os.environ["UTP_MODELS"].split(",") if m.strip()]
                voted_design = synth.synthesize_spec_voted(func_info, None, api_key, models=models)
                args.req = (voted_design.get("_inferred_intent")
                            or voted_design.get("_requirement")
                            or f"{args.func} produces the correct output for all valid inputs")
                vote_info = voted_design.get("_vote", {})
                ok(f"Voted requirement ({vote_info.get('votes',1)} votes): {args.req[:80]}")
            else:
                args.req = synth.infer_intent(func_info, body, api_key,
                                               module_ctx=args.module_ctx)
                ok(f"Inferred requirement: {args.req[:80]}")
        except Exception as e:
            abort(f"intent inference failed: {e}")

    # ── Deterministic source → impl Design (--from-source) ─────────────────
    # P0-5 dispatch: .py wired (py_translate) + .ts/.js wired (ts_translate,
    # soundness defects D5-D10 fixed by P0-5). Anything else unsupported.
    # Every unsupported path exits 3 (UNSUPPORTED), never a silent VERIFIED.
    impl_path = args.impl or ""
    impl_is_temp = False
    _translation_error: str = ""   # non-empty signals D2: failed translation
    if args.from_source:
        sys.path.insert(0, str(HERE / "tools"))
        _ext = Path(args.file).suffix.lower()
        if _ext == ".py":
            try:
                from py_translate import translate_python_function as _translate_fn, \
                    strip_meta, TranslationError
            except ImportError as e:
                print(f"\n{FAIL} UNSUPPORTED: py_translate unavailable: {e}", flush=True)
                sys.exit(3)
            step("Translating .py body → impl Design (deterministic, no LLM)")
        elif _ext in (".ts", ".js"):
            try:
                from ts_translate import translate_ts_function as _translate_fn, \
                    strip_meta, TranslationError
            except ImportError as e:
                print(f"\n{FAIL} UNSUPPORTED: ts_translate unavailable: {e}", flush=True)
                sys.exit(3)
            step(f"Translating {_ext} body → impl Design (deterministic, no LLM)")
        else:
            lang_name = _ext.lstrip(".") or "unknown"
            print(
                f"\n{FAIL} UNSUPPORTED: source translation is not supported for "
                f"{lang_name!r} files yet. Supported: .py .ts .js",
                flush=True,
            )
            sys.exit(3)

    print(f"\n{'='*55}")
    print(f"  UTP Verifier — {args.func}  ({Path(args.file).name})")
    print(f"{'='*55}")

    # Choose output path for spec
    if args.spec_out:
        spec_path = Path(args.spec_out)
        spec_path.parent.mkdir(parents=True, exist_ok=True)
    elif args.keep_spec:
        spec_path = HERE / f"{args.func}_spec.json"
    else:
        tmp = tempfile.NamedTemporaryFile(suffix=".json", delete=False)
        tmp.close()
        spec_path = Path(tmp.name)

    # Temp files for Lean certificates (cleaned up at end)
    lean_tmp_check  = Path(tempfile.mktemp(suffix="_check.lean"))
    lean_tmp_refine = Path(tempfile.mktemp(suffix="_refine.lean"))

    lean_cert_ok  = None   # True / False / None (skipped)
    lean_refine_ok = None

    try:
        # ── 1. Synthesise with auto-retry loop (up to 3 attempts) ──────────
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
                fail("Spec failed Z3 check — retrying with failure feedback")

        if not spec_ok:
            _maybe_explain(spec.get("name", spec_path.stem) if spec else "?",
                           check_output, args)

        # ── 1b. Persist provenance metadata into the spec JSON ────────────
        # The gate HTML report reads `_inferred_intent` / `_requirement` to
        # render its "AI 代码理解" section.  Synthesized specs must therefore
        # carry the natural-language intent alongside the formal predicates.
        try:
            if spec is not None:
                if args.infer_intent:
                    spec["_inferred_intent"] = args.req
                spec["_requirement"] = args.req
                spec_path.write_text(json.dumps(spec, indent=2), encoding="utf-8")
        except Exception as e:  # non-fatal: verification already decided
            fail(f"could not persist intent metadata: {e}")

        # ── 1c. Spec quality check → auto-escalate to --voted ──────────────
        if spec_ok and spec is not None:
            try:
                sys.path.insert(0, str(HERE / "tools"))
                from spec_quality import score_spec, LOW_QUALITY_THRESHOLD
                qr = score_spec(spec)
                spec["_quality_score"] = qr.overall
                if (qr.low_quality
                        and not getattr(args, "voted", False)
                        and os.environ.get("UTP_FAKE_LLM") != "1"):
                    step(
                        f"Spec quality low ({qr.overall:.0%}) — escalating to multi-model voting"
                    )
                    for n in qr.post_notes + qr.pre_notes:
                        print(f"    ⚠ {n}")
                    api_key = api_key if api_key else synth.load_api_key()
                    models_env = os.environ.get("UTP_MODELS", "")
                    if models_env:
                        models = [m.strip() for m in models_env.split(",") if m.strip()]
                        try:
                            func_info = synth.extract_any(args.file, args.func)
                            voted = synth.synthesize_spec_voted(
                                func_info, args.req, api_key, models=models
                            )
                            voted_clean = {k: v for k, v in voted.items()
                                          if not k.startswith("_")}
                            # Only swap if the voted spec is also Z3-valid
                            import tempfile as _tf
                            vtmp = Path(_tf.mktemp(suffix="_voted.json"))
                            vtmp.write_text(json.dumps(voted_clean), encoding="utf-8")
                            voted_ok, _ = run_check(vtmp)
                            vtmp.unlink(missing_ok=True)
                            if voted_ok:
                                spec = voted
                                spec_path.write_text(
                                    json.dumps(voted_clean, indent=2), encoding="utf-8"
                                )
                                ok("Voted spec accepted — replaced original")
                            else:
                                fail("Voted spec did not pass Z3 — keeping original")
                        except Exception as e:
                            fail(f"Voting escalation failed: {e} — keeping original")
                    else:
                        print(
                            f"    {INFO} Set UTP_MODELS=model1,model2 to enable automatic voting"
                        )
            except ImportError:
                pass  # spec_quality not installed — skip silently

        # ── 2. Lean certificate re-check (spec) ─────────────────────────────
        if spec_ok and not args.no_lean:
            lean_cert_ok, _ = run_lean_check(spec_path, lean_tmp_check)
            if lean_cert_ok is False:
                fail("Lean re-proof failed — Z3 verdict retained but flagged suspect")

        # ── 3. Refinement (optional) ────────────────────────────────────────
        refine_ok = True
        refine_details = ""
        # --from-source: translate body to impl, then refine-check (P0-2/P0-3)
        if args.from_source:
            _ext = Path(args.file).suffix.lower()
            step(f"Translating {_ext} body → impl Design (deterministic, no LLM)")
            try:
                spec_data = json.loads(spec_path.read_text(encoding="utf-8")) if spec else None
                impl_design = _translate_fn(args.file, args.func, spec_data)
                impl_clean  = strip_meta(impl_design)
                impl_tmp    = tempfile.NamedTemporaryFile(
                    suffix="_impl.json", delete=False, mode="w", encoding="utf-8"
                )
                json.dump(impl_clean, impl_tmp)
                impl_tmp.close()
                impl_path       = impl_tmp.name
                impl_is_temp    = True
                ok(f"Impl Design written → {impl_path}")
            except TranslationError as e:
                # D2 fix: translation failure must NOT lead to VERIFIED output.
                # Set _translation_error so the final verdict block knows.
                _translation_error = str(e)
                fail(f"Source translation failed: {e}")
                impl_path = ""
            except Exception as e:
                _translation_error = str(e)
                fail(f"Translation error: {e}")
                impl_path = ""

        effective_impl = impl_path or args.impl
        if effective_impl:
            refine_ok, refine_details = run_refine(spec_path, effective_impl)
            if not refine_ok:
                _maybe_explain(spec.get("name", spec_path.stem) if spec else "?",
                               refine_details, args)

        # ── 4. Lean certificate re-check (refinement) ───────────────────────
        if effective_impl and refine_ok and not args.no_lean:
            lean_refine_ok, _ = run_lean_refine(spec_path, effective_impl, lean_tmp_refine)
            if lean_refine_ok is False:
                fail("Lean re-proof failed — Z3 verdict retained but flagged suspect")

        # ── 5. Fix suggestion if anything failed ────────────────────────────
        if (not spec_ok or not refine_ok) and effective_impl:
            failure_text = refine_details if not refine_ok else "Spec consistency check failed"
            failure_text = format_counterexample(failure_text)
            suggest_fix(args.file, args.func, args.req, failure_text)

        # ── 6. Final verdict (P0-2 D2/D3 fix) ───────────────────────────────
        print(f"\n{'='*55}")
        lean_flag = (lean_cert_ok is False) or (lean_refine_ok is False)

        # D2: translation failed — UNSUPPORTED, never VERIFIED
        if _translation_error:
            print(f"  {FAIL}  UNSUPPORTED — source translation failed: {_translation_error}")
            print(f"{'='*55}\n")
            sys.exit(3)

        # D3: no impl was checked — spec-only, NOT code-verified
        if not effective_impl:
            if spec_ok:
                print(f"  {PASS}  SPEC CONSISTENT — spec obligations discharged; "
                      f"code NOT verified (no implementation provided)")
            else:
                print(f"  {FAIL}  SPEC INCONSISTENT — see details above")
            print(f"{'='*55}\n")
            sys.exit(0 if spec_ok else 1)

        # Normal path: impl was checked
        all_ok = spec_ok and refine_ok
        if all_ok and not lean_flag:
            tag = "(dual-encoded: Z3 + Lean)" if (lean_cert_ok or lean_refine_ok) else ""
            print(f"  {PASS}  PROVED — code satisfies spec  {tag}")
        elif all_ok and lean_flag:
            print(f"  {PASS}  PROVED by Z3 — Lean re-proof flagged mismatch (see above)")
        else:
            print(f"  {FAIL}  REFUTED — see details above")
        print(f"{'='*55}\n")
        sys.exit(0 if all_ok else 1)

    finally:
        if not args.keep_spec and not args.spec_out and spec_path.exists():
            spec_path.unlink()
        if impl_is_temp and impl_path and Path(impl_path).exists():
            try:
                Path(impl_path).unlink()
            except Exception:
                pass
        for p in (lean_tmp_check, lean_tmp_refine):
            try:
                p.unlink(missing_ok=True)
            except Exception:
                pass


if __name__ == "__main__":
    main()
