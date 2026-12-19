"""
Tests for E1 (explain_counterexample) and E3 (extract_docstring).
No network calls required: requests.post is monkeypatched where needed.
Run with: python test_e1_e3.py
"""
import ast
import os
import sys
import tempfile
import textwrap
import types
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import synth


# ---------------------------------------------------------------------------
# E3 tests: extract_docstring
# ---------------------------------------------------------------------------

class TestExtractDocstringPython(unittest.TestCase):
    def _write(self, src):
        f = tempfile.NamedTemporaryFile(suffix=".py", mode="w",
                                        encoding="utf-8", delete=False)
        f.write(textwrap.dedent(src))
        f.close()
        return f.name

    def test_simple_docstring(self):
        src = '''
def transfer(from_acc, to_acc, amount):
    """Moves amount from from_acc to to_acc; neither balance goes negative."""
    pass
'''
        path = self._write(src)
        try:
            source = open(path, encoding="utf-8").read()
            doc = synth.extract_docstring(source, "transfer", lang="python")
            self.assertIn("Moves amount", doc)
            self.assertIn("negative", doc)
        finally:
            os.unlink(path)

    def test_no_docstring(self):
        src = '''
def no_doc(x):
    return x + 1
'''
        source = textwrap.dedent(src)
        doc = synth.extract_docstring(source, "no_doc", lang="python")
        self.assertEqual(doc, "")

    def test_auto_detects_python(self):
        src = '''
def compute(a, b):
    """Computes a + b and returns the sum."""
    return a + b
'''
        source = textwrap.dedent(src)
        doc = synth.extract_docstring(source, "compute")  # lang="auto"
        self.assertIn("Computes", doc)

    def test_missing_function(self):
        src = "def foo(): pass\n"
        doc = synth.extract_docstring(src, "bar", lang="python")
        self.assertEqual(doc, "")


class TestExtractDocstringOther(unittest.TestCase):

    def test_typescript_line_comments(self):
        src = textwrap.dedent("""\
// Transfers amount between accounts.
// Neither balance may go negative.
function transfer(from: number, to: number, amount: number): void {
  // body
}
""")
        doc = synth.extract_docstring(src, "transfer", lang="ts")
        self.assertIn("Transfers amount", doc)
        self.assertIn("negative", doc)

    def test_typescript_block_comment(self):
        src = textwrap.dedent("""\
/**
 * Adds two integers and returns the sum.
 */
function add(a: number, b: number): number {
  return a + b;
}
""")
        doc = synth.extract_docstring(src, "add", lang="ts")
        self.assertIn("Adds two integers", doc)

    def test_rust_line_comments(self):
        src = textwrap.dedent("""\
/// Performs a checked add.
/// Returns None on overflow.
pub fn checked_add(a: i64, b: i64) -> Option<i64> {
    a.checked_add(b)
}
""")
        doc = synth.extract_docstring(src, "checked_add", lang="rust")
        self.assertIn("checked add", doc)

    def test_no_comment_other(self):
        src = textwrap.dedent("""\
function bare(x: number): number {
  return x;
}
""")
        doc = synth.extract_docstring(src, "bare", lang="ts")
        self.assertEqual(doc, "")

    def test_go_line_comments(self):
        src = textwrap.dedent("""\
// Transfer moves amount between accounts.
func Transfer(from int, to int, amount int) error {
    return nil
}
""")
        doc = synth.extract_docstring(src, "Transfer", lang="go")
        self.assertIn("Transfer moves", doc)


# ---------------------------------------------------------------------------
# E1 tests: explain_counterexample (no network)
# ---------------------------------------------------------------------------

class TestExplainCounterexample(unittest.TestCase):

    def _patch_requests(self, exc=None, response_text=None):
        """Return a fake requests module."""
        fake = types.SimpleNamespace()

        class FakeResp:
            def raise_for_status(self):
                if exc:
                    raise exc
            def json(self):
                return {"choices": [{"message": {"content": response_text or ""}}]}

        def post(*args, **kwargs):
            if exc:
                raise exc
            return FakeResp()

        fake.post = post
        return fake

    def test_network_error_raises_runtime_error(self):
        import importlib, unittest.mock as mock
        # Monkeypatch requests inside synth
        fake_exc = Exception("simulated network failure")
        fake_requests = self._patch_requests(exc=fake_exc)

        import importlib.util
        original = sys.modules.get("requests")
        sys.modules["requests"] = fake_requests
        try:
            with self.assertRaises(RuntimeError) as ctx:
                synth.explain_counterexample("test_spec", "x = 5, y' = -1", "dummy-key")
            self.assertIn("simulated network failure", str(ctx.exception))
        finally:
            if original is None:
                sys.modules.pop("requests", None)
            else:
                sys.modules["requests"] = original

    def test_successful_response(self):
        fake_requests = self._patch_requests(response_text="When x=5 and y=0, the postcondition y'>0 is violated.")
        original = sys.modules.get("requests")
        sys.modules["requests"] = fake_requests
        try:
            result = synth.explain_counterexample("my_spec", "x=5, y'=-1", "dummy-key")
            self.assertIn("x=5", result)
        finally:
            if original is None:
                sys.modules.pop("requests", None)
            else:
                sys.modules["requests"] = original

    def test_fence_stripping(self):
        fake_requests = self._patch_requests(response_text="```\nPlain explanation here.\n```")
        original = sys.modules.get("requests")
        sys.modules["requests"] = fake_requests
        try:
            result = synth.explain_counterexample("spec", "details", "key")
            self.assertNotIn("```", result)
            self.assertIn("Plain explanation", result)
        finally:
            if original is None:
                sys.modules.pop("requests", None)
            else:
                sys.modules["requests"] = original


# ---------------------------------------------------------------------------
# _maybe_explain pipeline guard test
# ---------------------------------------------------------------------------

class TestMaybeExplainGuard(unittest.TestCase):

    def test_no_explain_flag_suppresses_call(self):
        """When --no-explain is set, _maybe_explain must not call anything."""
        import run as run_mod
        called = []

        original = synth.explain_counterexample
        synth.explain_counterexample = lambda *a, **kw: called.append(True) or "text"
        try:
            args = types.SimpleNamespace(no_explain=True)
            run_mod._maybe_explain("spec", "details", args)
            self.assertEqual(called, [])
        finally:
            synth.explain_counterexample = original

    def test_env_var_suppresses_call(self):
        """UTP_NO_EXPLAIN=1 must suppress the call."""
        import run as run_mod
        called = []

        original = synth.explain_counterexample
        synth.explain_counterexample = lambda *a, **kw: called.append(True) or "text"
        old_env = os.environ.get("UTP_NO_EXPLAIN")
        os.environ["UTP_NO_EXPLAIN"] = "1"
        try:
            args = types.SimpleNamespace(no_explain=False)
            run_mod._maybe_explain("spec", "details", args)
            self.assertEqual(called, [])
        finally:
            synth.explain_counterexample = original
            if old_env is None:
                os.environ.pop("UTP_NO_EXPLAIN", None)
            else:
                os.environ["UTP_NO_EXPLAIN"] = old_env

    def test_network_error_prints_unavailable(self, capsys=None):
        """When explain_counterexample raises, _maybe_explain prints 'explanation unavailable'."""
        import run as run_mod
        import io
        from contextlib import redirect_stdout

        original = synth.explain_counterexample
        synth.explain_counterexample = lambda *a, **kw: (_ for _ in ()).throw(RuntimeError("net err"))

        # patch load_api_key to return something harmless
        orig_key = synth.load_api_key
        synth.load_api_key = lambda: "dummy"

        buf = io.StringIO()
        args = types.SimpleNamespace(no_explain=False)
        old_env = os.environ.pop("UTP_NO_EXPLAIN", None)
        try:
            with redirect_stdout(buf):
                run_mod._maybe_explain("spec", "details", args)
            output = buf.getvalue()
            self.assertIn("explanation unavailable", output)
        finally:
            synth.explain_counterexample = original
            synth.load_api_key = orig_key
            if old_env is not None:
                os.environ["UTP_NO_EXPLAIN"] = old_env


if __name__ == "__main__":
    unittest.main(verbosity=2)
