"""
Test suite for the two new capabilities:
  1. complete feedback in synthesize_spec_verified
  2. extract_function_body + synthesize_impl + auto-verify pipeline

Run with: python tools/test_auto_verify.py
Requires: utp-verify built (target/release or debug), UTP_Z3 set.
Uses UTP_FAKE_LLM=1 so no real API key is needed.
"""
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent  # project root
VERIFY_EXE = HERE / "utp-verify" / "target" / "release" / "utp-verify.exe"
if not VERIFY_EXE.exists():
    VERIFY_EXE = HERE / "utp-verify" / "target" / "debug" / "utp-verify.exe"

sys.path.insert(0, str(HERE))
import synth as S

PASS = "\u2713"
FAIL = "\u2717"
WARN = "\u26a0"


def run(label: str, fn):
    try:
        fn()
        print(f"{PASS}  {label}")
        return True
    except Exception as e:
        print(f"{FAIL}  {label}: {e}")
        return False


def test_extract_body_python():
    body = S.extract_function_body(str(HERE / "examples" / "auto_verify_demo.py"), "transfer")
    assert "new_from = from_balance - amount" in body, f"body: {body!r}"
    assert "new_to = to_balance + amount" in body


def test_extract_body_buggy():
    body = S.extract_function_body(str(HERE / "examples" / "auto_verify_demo.py"), "transfer_buggy")
    assert "new_to = to_balance - amount" in body


def test_synthesize_impl_fake():
    os.environ["UTP_FAKE_LLM"] = "1"
    try:
        func_info = S.extract_any(str(HERE / "examples" / "auto_verify_demo.py"), "transfer")
        func_info["body"] = S.extract_function_body(
            str(HERE / "examples" / "auto_verify_demo.py"), "transfer")
        impl = S.synthesize_impl(func_info, api_key="fake")
        assert impl.get("name") == "transfer_impl"
        assert "_verified" in impl
    finally:
        os.environ.pop("UTP_FAKE_LLM", None)


def test_synthesize_spec_verified_complete_flag():
    if not VERIFY_EXE.exists():
        print(f"  {WARN} utp-verify not found, skipping T4")
        return
    os.environ["UTP_FAKE_LLM"] = "1"
    try:
        func_info = S.extract_any(str(HERE / "examples" / "auto_verify_demo.py"), "transfer")
        spec = S.synthesize_spec_verified(func_info, "transfer spec", api_key="fake",
                                          z3_path=os.environ.get("UTP_Z3", "z3"))
        assert "_complete" in spec, f"_complete flag missing: {list(spec.keys())}"
        assert spec.get("_verified") is True
    finally:
        os.environ.pop("UTP_FAKE_LLM", None)


def test_auto_verify_cli_pass():
    if not VERIFY_EXE.exists():
        print(f"  {WARN} utp-verify not found, skipping T5")
        return
    env = os.environ.copy()
    env["UTP_FAKE_LLM"] = "1"
    env.setdefault("UTP_Z3", "z3")
    with tempfile.TemporaryDirectory() as td:
        spec_out = str(Path(td) / "spec.json")
        impl_out = str(Path(td) / "impl.json")
        result = subprocess.run(
            [sys.executable, str(HERE / "synth.py"), "auto-verify",
             "--file", str(HERE / "examples" / "auto_verify_demo.py"),
             "--func", "transfer",
             "--req-from-doc",
             "--spec-out", spec_out,
             "--impl-out", impl_out],
            capture_output=True, encoding="utf-8", env=env, cwd=str(HERE),
        )
    assert result.returncode == 0, \
        f"auto-verify failed:\nSTDOUT:\n{result.stdout}\nSTDERR:\n{result.stderr}"


def test_complete_check_on_weak_post():
    if not VERIFY_EXE.exists():
        print(f"  {WARN} utp-verify not found, skipping T6")
        return
    weak_spec = str(HERE / "examples" / "complete_weak_post.json")
    if not Path(weak_spec).exists():
        print(f"  {WARN} {weak_spec} not found, skipping T6")
        return
    env = os.environ.copy()
    env.setdefault("UTP_Z3", "z3")
    result = subprocess.run(
        [str(VERIFY_EXE), "complete", "--spec", weak_spec, "--output", "json", "--no-cache"],
        capture_output=True, encoding="utf-8", env=env,
    )
    assert result.returncode != 0, "complete should FAIL on weak_post spec"
    assert result.stdout.strip(), f"empty stdout; stderr: {result.stderr[:200]}"
    data = json.loads(result.stdout.strip())
    assert data.get("passed") is False


if __name__ == "__main__":
    tests = [
        ("T1 extract_function_body Python",           test_extract_body_python),
        ("T2 extract_function_body buggy variant",     test_extract_body_buggy),
        ("T3 synthesize_impl fake LLM",                test_synthesize_impl_fake),
        ("T4 synthesize_spec_verified _complete flag", test_synthesize_spec_verified_complete_flag),
        ("T5 auto-verify CLI end-to-end",              test_auto_verify_cli_pass),
        ("T6 complete check on weak_post spec",        test_complete_check_on_weak_post),
    ]
    passed = sum(run(label, fn) for label, fn in tests)
    total = len(tests)
    print(f"\n{passed}/{total} passed")
    sys.exit(0 if passed == total else 1)
