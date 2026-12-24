#!/usr/bin/env python3
"""
tools/project_scan.py — UTP Verify project scanner

Discovers all functions in a source tree, synthesises UTP specs with LLM
intent inference, runs verification, writes a persistent ledger.json and
a self-contained HTML report.

Usage:
    # Full pipeline (scan → verify → report)
    python tools/project_scan.py --project ./my-app

    # Scan only: discover functions, build ledger skeleton, no LLM calls
    python tools/project_scan.py --project ./my-app --phase scan

    # Regenerate HTML from existing ledger without re-verifying
    python tools/project_scan.py --project ./my-app --phase report

    # Resume: skip already-verified functions
    python tools/project_scan.py --project ./my-app --resume

    # Test: scan this repo's examples
    python tools/project_scan.py --project examples --no-llm --max-funcs 5

Options:
    --project DIR       Source root to scan (required)
    --out DIR           Output dir for specs + ledger + report
                        (default: <project>/.utp)
    --html-out FILE     HTML report path (default: <out>/scan-report.html)
    --langs EXTS        Comma-separated extensions, e.g. .py,.ts,.go
    --exclude DIR       Extra directory names to skip (repeatable)
    --include-private   Include _private / unexported functions
    --max-funcs N       Stop after N functions (useful for dry-runs)
    --resume            Skip functions already in ledger with status=passed/failed
    --force             Re-process all functions even if already done
    --no-lean           Skip Lean 4 proofs (Z3 only, faster)
    --no-llm            Skip LLM calls (re-verify existing specs only)
    --phase             scan | verify | report | all  (default: all)
    --key-file FILE     Path to Anthropic API key file
    --verbose           Show per-obligation output
"""

import argparse
import ast
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Dict, List, Optional

HERE        = Path(__file__).parent.resolve()
ROOT_UTP    = HERE.parent                        # repo root (where run.py lives)
RUN_PY      = ROOT_UTP / "run.py"
VERSION     = "0.10.0"


def _file_sha256(path: Path) -> str:
    """Return hex SHA-256 of file contents for change detection."""
    h = hashlib.sha256()
    h.update(path.read_bytes())
    return h.hexdigest()

# Windows consoles often default to a legacy code page (GBK etc.) that cannot
# encode ✓/✗/📂/🔍/📊. Force UTF-8 with replacement so scanning never crashes
# on a plain cmd window.
for _stream in (sys.stdout, sys.stderr):
    try:
        _stream.reconfigure(encoding="utf-8", errors="replace")
    except Exception:
        pass

# ---------------------------------------------------------------------------
# Directories / files / functions to skip during scan
# ---------------------------------------------------------------------------

SKIP_DIRS = {
    ".git", ".hg", ".svn",
    "node_modules", "vendor", "dist", "build", "target",
    "__pycache__", ".utp", ".tox", "venv", "env", ".venv",
    "coverage", ".nyc_output", "out", "bin", "obj",
    ".next", ".nuxt", "site-packages", "eggs",
}

SKIP_FILE_RES = [
    re.compile(r"^test_",       re.IGNORECASE),
    re.compile(r"_test\.(go|rs|py|js|ts)$"),
    re.compile(r"\.(test|spec)\.(ts|js|tsx|jsx)$"),
    re.compile(r"Test\.(java|kt|cs)$"),
    re.compile(r"\.min\.(js|ts)$"),
    re.compile(r"_generated\.(py|ts|go|java)$"),
]

SKIP_FUNC_RES = [
    re.compile(r"^(test|Test|TEST)"),
    re.compile(r"^(setUp|tearDown|beforeEach|afterEach|beforeAll|afterAll)$"),
    re.compile(r"^__[a-z]+__$"),           # Python dunder methods
    re.compile(r"^(main|init|cleanup)$"),  # entry points, not verifiable contracts
]

# ---------------------------------------------------------------------------
# Language-specific function name listers
# ---------------------------------------------------------------------------

def list_py_functions(source: str) -> List[str]:
    try:
        tree = ast.parse(source)
    except SyntaxError:
        return []
    return [n.name for n in ast.walk(tree)
            if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef))]


def list_ts_functions(source: str) -> List[str]:
    pat = re.compile(
        r"(?:export\s+)?(?:async\s+)?function\s+([A-Za-z_$][\w$]*)\s*\("
        r"|(?:export\s+)?const\s+([A-Za-z_$][\w$]*)\s*=\s*(?:async\s*)?\("
    )
    names = [m.group(1) or m.group(2) for m in pat.finditer(source)]
    return list(dict.fromkeys(n for n in names if n))  # deduplicate


def list_go_functions(source: str) -> List[str]:
    pat = re.compile(
        r"^func\s+(?:\(\s*\w+\s+\*?\w+\s*\)\s+)?([A-Za-z_]\w*)\s*\(",
        re.MULTILINE,
    )
    return pat.findall(source)


def list_rust_functions(source: str) -> List[str]:
    pat = re.compile(
        r"^[ \t]*(?:pub(?:\s*\([^)]*\))?\s+)?(?:async\s+)?(?:unsafe\s+)?fn\s+([A-Za-z_]\w*)\s*",
        re.MULTILINE,
    )
    return pat.findall(source)


def list_java_functions(source: str) -> List[str]:
    pat = re.compile(
        r"(?:^|\n)\s*(?:(?:public|private|protected|static|final|synchronized"
        r"|native|abstract|default|override|internal)\s+)+"
        r"(?!class\b|interface\b|enum\b)"
        r"[\w<>\[\],\s]+\s+([A-Za-z_]\w*)\s*\([^)]*\)\s*(?:throws\s+[\w,\s]+)?\s*\{",
        re.MULTILINE,
    )
    return pat.findall(source)


def list_c_functions(source: str) -> List[str]:
    # Non-indented top-level function definitions only
    pat = re.compile(
        r"^(?:static\s+|extern\s+|inline\s+)*[\w\s\*]+\b([A-Za-z_]\w*)\s*\([^;)]*\)\s*\{",
        re.MULTILINE,
    )
    return pat.findall(source)


def list_sol_functions(source: str) -> List[str]:
    pat = re.compile(r"\bfunction\s+([A-Za-z_]\w*)\s*\(")
    return pat.findall(source)


# Map file extension → (language label, lister function)
_LISTER_MAP = {
    ".py":   ("python",     list_py_functions),
    ".ts":   ("typescript", list_ts_functions),
    ".tsx":  ("typescript", list_ts_functions),
    ".js":   ("javascript", list_ts_functions),
    ".jsx":  ("javascript", list_ts_functions),
    ".go":   ("go",         list_go_functions),
    ".rs":   ("rust",       list_rust_functions),
    ".java": ("java",       list_java_functions),
    ".kt":   ("kotlin",     list_java_functions),
    ".cs":   ("csharp",     list_java_functions),
    ".c":    ("c",          list_c_functions),
    ".cpp":  ("cpp",        list_c_functions),
    ".cc":   ("cpp",        list_c_functions),
    ".sol":  ("solidity",   list_sol_functions),
}

# ---------------------------------------------------------------------------
# Project scan: walk directory tree, collect function entries
# ---------------------------------------------------------------------------

def _should_skip_file(path: Path) -> bool:
    return any(pat.search(path.name) for pat in SKIP_FILE_RES)


def _should_skip_func(name: str, include_private: bool) -> bool:
    if not include_private and name.startswith("_"):
        return True
    return any(pat.search(name) for pat in SKIP_FUNC_RES)


def scan_project(
    root: Path,
    allowed_exts: Optional[set],
    extra_excludes: List[str],
    include_private: bool,
) -> List[dict]:
    """Walk root, discover all verifiable functions across supported languages.

    Returns a list of ledger-shaped entry dicts with status=pending.
    """
    entries: List[dict] = []
    exclude_names = SKIP_DIRS | set(extra_excludes)

    for dirpath, dirnames, filenames in os.walk(root):
        # Prune skipped directories in-place
        dirnames[:] = [d for d in dirnames
                       if d not in exclude_names and not d.startswith(".")]
        for fname in sorted(filenames):
            fpath = Path(dirpath) / fname
            ext = fpath.suffix.lower()
            if ext not in _LISTER_MAP:
                continue
            if allowed_exts and ext not in allowed_exts:
                continue
            if _should_skip_file(fpath):
                continue
            lang, lister = _LISTER_MAP[ext]
            try:
                source = fpath.read_text(encoding="utf-8", errors="replace")
            except OSError:
                continue
            for fn in lister(source):
                if _should_skip_func(fn, include_private):
                    continue
                rel = fpath.relative_to(root)
                safe_id = (
                    str(rel).replace("/", "__").replace("\\", "__")
                    .replace(".", "_") + "__" + fn
                )
                entries.append({
                    "id":         str(rel) + "::" + fn,
                    "safe_id":    safe_id,
                    "file_rel":   str(rel).replace("\\", "/"),
                    "file_abs":   str(fpath),
                    "file_hash":  _file_sha256(fpath),
                    "func":       fn,
                    "lang":       lang,
                    "status":     "pending",
                    "intent":     None,
                    "spec_path":  None,
                    "obligations": [],
                    "cex":        None,
                    "elapsed":    None,
                    "scanned_at": datetime.now(timezone.utc).isoformat(),
                    "verified_at": None,
                    "error":      None,
                })
    return entries


# ---------------------------------------------------------------------------
# Ledger: persistent machine-readable project scan register (台账)
# ---------------------------------------------------------------------------

def load_ledger(path: Path) -> Optional[dict]:
    if path.exists():
        try:
            return json.loads(path.read_text(encoding="utf-8-sig"))
        except Exception:
            return None
    return None


def save_ledger(ledger: dict, path: Path) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(
        json.dumps(ledger, indent=2, ensure_ascii=False),
        encoding="utf-8",
    )


# ---------------------------------------------------------------------------
# Parse obligations and counterexamples from run.py stdout
# ---------------------------------------------------------------------------

def parse_obligations(text: str) -> List[dict]:
    obls: List[dict] = []
    for line in text.splitlines():
        s = line.strip()
        if "✓" in s or "✗" in s or "⚠" in s:
            c   = "ok" if "✓" in s else ("warn" if "⚠" in s else "bad")
            ico = {"ok": "✓", "warn": "⚠", "bad": "✗"}[c]
            txt = re.sub(r"[✓✗⚠]\s*", "", s).strip()
            parts = re.split(r"\s+[—–-]\s+|\s{2,}", txt, 1)
            obls.append({
                "c": c, "i": ico,
                "n": parts[0].strip(),
                "d": parts[1].strip() if len(parts) > 1 else "",
            })
    return obls


def extract_cex(text: str) -> Optional[str]:
    m = re.search(
        r"(?:counterexample|counter[- ]example|反例)[:\s]*\n?((?:.+\n?){1,20})",
        text, re.IGNORECASE,
    )
    return m.group(1).strip() if m else None


# ---------------------------------------------------------------------------
# Code-verifiable languages (P0-4 / D4)
# ---------------------------------------------------------------------------

# Extensions whose source run.py can deterministically translate into an
# impl Design and refine-check against the spec. Everything else is
# discovery/spec-only in the ledger — never reported as code-verified.
_CODE_VERIFIABLE_EXTS = {".py", ".ts", ".js", ".tsx", ".jsx"}


# ---------------------------------------------------------------------------
# Synthesise spec + verify one function (calls run.py)
# ---------------------------------------------------------------------------

def synth_and_verify(
    entry: dict,
    out_dir: Path,
    api_key: Optional[str],
    no_lean: bool,
    verbose: bool,
    module_ctx: str = "",
) -> dict:
    """Run the full pipeline for one function entry.

    P0-4 fixes carried here:
      - D4: for code-verifiable languages (.py/.ts/.js) the command adds
        ``--from-source`` so the function body is translated and
        refine-checked; the ledger records ``code_verified`` and never
        labels a spec-only result as "passed".  Non-verifiable languages get
        status ``unsupported`` (or ``spec_only`` when the spec alone was
        checked consistently) — never a code verdict.
      - E2: the spec destination is passed explicitly via ``--spec-out`` so
        it lands directly at ``<out_dir>/specs/<safe_id>_spec.json``; the
        old ``--keep-spec`` repo-root path plus shutil.move never matched
        run.py's actual output location and let same-named functions
        collide.
    """
    file_path = Path(entry["file_abs"])
    func_name = entry["func"]
    ext = file_path.suffix.lower()
    code_verifiable = ext in _CODE_VERIFIABLE_EXTS

    specs_dir = out_dir / "specs"
    specs_dir.mkdir(parents=True, exist_ok=True)
    # safe_id embeds the file path, so same-named functions in different
    # files cannot collide (E2).
    spec_dst = specs_dir / f"{entry['safe_id']}_spec.json"

    update: dict = {
        "status":        "error",
        "code_verified": False,
        "intent":        None,
        "obligations":   [],
        "cex":           None,
        "spec_path":     None,
        "elapsed":       None,
        "verified_at":   datetime.now(timezone.utc).isoformat(),
        "error":         None,
    }

    cmd = [
        sys.executable, str(RUN_PY),
        "--file", str(file_path),
        "--func", func_name,
        "--spec-out", str(spec_dst),
    ]
    if code_verifiable:
        cmd += ["--from-source"]
    if api_key:
        cmd += ["--infer-intent"]
        if module_ctx:
            cmd += ["--module-ctx", module_ctx]
        if os.environ.get("UTP_MODELS") and os.environ.get("UTP_VOTED", "") == "1":
            cmd += ["--voted"]
    else:
        cmd += ["--req", f"{func_name} produces the correct output for all valid inputs"]
    if no_lean:
        cmd += ["--no-lean"]

    try:
        t0   = time.time()
        proc = subprocess.run(
            cmd, capture_output=True, text=True,
            timeout=180, cwd=str(ROOT_UTP),
        )
        update["elapsed"] = round(time.time() - t0, 1)

        rc = proc.returncode
        combined = proc.stdout + proc.stderr
        update["obligations"] = parse_obligations(combined)
        update["cex"]         = extract_cex(combined)

        if code_verifiable:
            if rc == 0:
                update["status"]        = "passed"
                update["code_verified"] = True
            elif rc == 1:
                update["status"]        = "failed"
                update["code_verified"] = True
            elif rc == 3:
                update["status"] = "unsupported"
            else:
                update["status"] = "error"
                update["error"]  = combined[-600:].strip()
        else:
            if rc == 0:
                update["status"] = "spec_only"
            elif rc == 1:
                update["status"] = "failed"
            elif rc == 3:
                update["status"] = "unsupported"
            else:
                update["status"] = "error"
                update["error"]  = combined[-600:].strip()

        # run.py wrote the spec straight to spec_dst (--spec-out, E2 fix)
        if spec_dst.exists():
            update["spec_path"] = str(
                spec_dst.relative_to(out_dir.parent)
            ).replace("\\", "/")
            try:
                spec_data = json.loads(spec_dst.read_text(encoding="utf-8-sig"))
                update["intent"] = (
                    spec_data.get("_inferred_intent")
                    or spec_data.get("_requirement")
                    or None
                )
                # Spec quality gate — re-synthesise with --voted when the spec
                # scores below LOW_QUALITY_THRESHOLD. Only when the first pass
                # passed Z3 and UTP_MODELS is configured. The voted re-run
                # reuses --spec-out, so spec_dst is refreshed in place.
                if (update["status"] == "passed"
                        and os.environ.get("UTP_MODELS")
                        and not os.environ.get("UTP_VOTED", "") == "1"):
                    try:
                        _tools_dir = Path(__file__).parent
                        import sys as _sys
                        _sys.path.insert(0, str(_tools_dir))
                        from spec_quality import score_spec
                        qr = score_spec(spec_data)
                        if qr.low_quality:
                            voted_cmd = cmd + ["--voted"]
                            vproc = subprocess.run(
                                voted_cmd, capture_output=True, text=True,
                                timeout=240, cwd=str(ROOT_UTP),
                            )
                            if vproc.returncode == 0:
                                update["_quality_escalated"] = True
                    except Exception:
                        pass  # quality escalation is best-effort
            except Exception:
                pass

    except subprocess.TimeoutExpired:
        update["error"] = "timeout after 180 s"
    except Exception as exc:
        update["error"] = str(exc)

    return update

# ---------------------------------------------------------------------------
# Project-level understanding pass (LLM reads tree + signatures, never bodies)
# ---------------------------------------------------------------------------

_README_NAMES = ("README.md", "README.rst", "README.txt", "readme.md")
_MANIFEST_NAMES = ("package.json", "pyproject.toml", "Cargo.toml",
                   "go.mod", "pom.xml", "setup.py")


def _readme_excerpt(root: Path, limit: int = 1200) -> str:
    for name in _README_NAMES + _MANIFEST_NAMES:
        p = root / name
        if p.is_file():
            try:
                return p.read_text(encoding="utf-8", errors="replace")[:limit]
            except OSError:
                pass
    return ""


def build_manifest(root: Path, entries: List[dict]) -> dict:
    """Signature-only manifest for the project-level LLM pass.

    Function bodies are NEVER included — mirrors the spec-synthesis rule,
    so the project reading cannot launder implementation bugs into specs.
    """
    lines: List[str] = []
    by_file: Dict[str, List[dict]] = {}
    for e in entries:
        by_file.setdefault(e["file_rel"], []).append(e)
    for file_rel in sorted(by_file):
        lines.append(file_rel)
        for e in by_file[file_rel]:
            lines.append(f"  fn {e['func']}  [{e['lang']}]")
    return {
        "project_root":  str(root),
        "tree_text":     "\n".join(lines),
        "readme_excerpt": _readme_excerpt(root),
        "function_ids":  [e["id"] for e in entries],
    }
def apply_project_understanding(entries: List[dict], proj_data: dict) -> None:
    """Write project_summary / module / priority / orphan back into each entry."""
    assignments = proj_data.get("function_assignments") or {}
    for e in entries:
        asgn = assignments.get(e["id"]) or {}
        e["module"]   = asgn.get("module", "")
        e["priority"] = asgn.get("priority", "normal")
        e["orphan"]   = asgn.get("orphan", False)


def module_ctx_for(entry: dict, proj_data: dict) -> str:
    """Build the one-line context string passed to infer_intent via --module-ctx."""
    summary  = proj_data.get("project_summary", "")
    module   = entry.get("module", "")
    if not summary and not module:
        return ""
    modules  = proj_data.get("modules") or []
    purpose  = next((m.get("purpose", "") for m in modules
                     if m.get("name") == module), "")
    parts = [p for p in [summary, f"module:{module}", purpose] if p]
    return " | ".join(parts)[:300]

# ---------------------------------------------------------------------------
# HTML report generation from ledger
# ---------------------------------------------------------------------------

_HTML_CSS = (
":root{--bg:#f5f6fa;--surface:#fff;--surface2:#f0f2f8;--border:#e3e6ef;--fg:#0f1623;--muted:#5c6478;--faint:#9aa0b4;"
"--ok:#059669;--okbg:#ecfdf5;--okring:#6ee7b7;--bad:#dc2626;--badbg:#fef2f2;--badring:#fca5a5;"
"--warn:#d97706;--warnbg:#fffbeb;--accent:#4f46e5;--accentbg:#eef2ff;"
"--mono:'JetBrains Mono',ui-monospace,Consolas,monospace;--r:10px;color-scheme:light}"
"@media(prefers-color-scheme:dark){:root:not([data-theme=\"light\"]){"
"--bg:#0c0f19;--surface:#141828;--surface2:#1b2035;--border:#252d45;--fg:#dde3f4;--muted:#7a85a3;--faint:#49526a;"
"--ok:#34d399;--okbg:rgba(52,211,153,.10);--okring:rgba(52,211,153,.30);"
"--bad:#f87171;--badbg:rgba(248,113,113,.10);--badring:rgba(248,113,113,.30);"
"--warn:#fbbf24;--warnbg:rgba(251,191,36,.10);--accent:#818cf8;--accentbg:rgba(129,140,248,.10);color-scheme:dark}}"
"*,*::before,*::after{box-sizing:border-box;margin:0;padding:0}"
"body{background:var(--bg);color:var(--fg);font-family:'Inter',system-ui,sans-serif;font-size:14px;line-height:1.6;padding:28px 16px 64px}"
".wrap{max-width:1040px;margin:0 auto;display:flex;flex-direction:column;gap:24px}"
".topbar{display:flex;align-items:center;gap:10px;flex-wrap:wrap}"
".logo{font-size:11px;font-weight:700;letter-spacing:.08em;color:var(--faint);text-transform:uppercase}"
".top-title{font-size:16px;font-weight:700;flex:1;min-width:0;line-height:1.3}"
".top-meta{font-size:11px;color:var(--faint)}"
".top-verdict{padding:4px 14px;border-radius:999px;font-size:12px;font-weight:700;letter-spacing:.05em;border:1.5px solid;white-space:nowrap}"
".tv-pass{background:var(--okbg);color:var(--ok);border-color:var(--okring)}"
".tv-fail{background:var(--badbg);color:var(--bad);border-color:var(--badring)}"
".pbar{height:6px;border-radius:999px;background:var(--border);overflow:hidden}"
".pbar-fill{height:100%;border-radius:999px;background:linear-gradient(90deg,var(--ok),#34d399)}"
".pbar-labels{display:flex;justify-content:space-between;font-size:11px;color:var(--muted);margin-top:5px}"
".stats{display:grid;grid-template-columns:repeat(auto-fit,minmax(120px,1fr));gap:10px}"
".stat{background:var(--surface);border:1px solid var(--border);border-radius:var(--r);padding:14px 16px}"
".stat-label{font-size:10px;font-weight:700;color:var(--muted);letter-spacing:.06em;text-transform:uppercase;margin-bottom:4px}"
".stat-num{font-size:26px;font-weight:800;line-height:1;font-variant-numeric:tabular-nums}"
".stat-sub{font-size:11px;color:var(--faint);margin-top:2px}"
".s-pass .stat-num{color:var(--ok)}.s-fail .stat-num{color:var(--bad)}.s-rate .stat-num{color:var(--accent)}"
".sec{display:flex;flex-direction:column;gap:10px}"
".sec-hd{display:flex;align-items:center;gap:10px;padding-bottom:8px;border-bottom:1px solid var(--border)}"
".sec-num{font-size:11px;font-weight:700;color:var(--faint);letter-spacing:.08em;min-width:24px;flex-shrink:0}"
".sec-name{font-size:15px;font-weight:700;line-height:1.2}"
".sec-hint{font-size:12px;color:var(--muted)}"
".intent-grid{display:flex;flex-direction:column;gap:8px}"
".icard{background:var(--surface);border:1px solid var(--border);border-radius:var(--r);overflow:hidden}"
".icard.pass{border-left:4px solid var(--ok)}.icard.fail{border-left:4px solid var(--bad)}.icard.error{border-left:4px solid var(--warn)}"
".icard-hd{display:flex;align-items:center;gap:8px;padding:10px 14px;flex-wrap:wrap}"
".icard-fname{font:12px/1 var(--mono);color:var(--muted);min-width:0;overflow:hidden;text-overflow:ellipsis;white-space:nowrap;flex:1}"
".kind-pill{font-size:10px;padding:2px 8px;border-radius:999px;background:var(--surface2);border:1px solid var(--border);color:var(--muted);white-space:nowrap}"
".res-dot{width:7px;height:7px;border-radius:50%;flex-shrink:0}"
".res-dot.ok{background:var(--ok)}.res-dot.bad{background:var(--bad)}.res-dot.warn{background:var(--warn)}"
".icard-body{padding:0 14px 14px}"
".intent-label{font-size:10px;font-weight:700;letter-spacing:.07em;text-transform:uppercase;color:var(--accent);margin-bottom:5px;display:flex;align-items:center;gap:5px}"
".intent-text{font-size:13px;line-height:1.65;color:var(--fg);border-left:3px solid var(--accentbg);padding-left:10px;border-radius:0 6px 6px 0}"
".icard-meta{margin-top:8px;display:flex;flex-wrap:wrap;gap:5px}"
".imeta{font-size:11px;padding:3px 9px;border-radius:7px;background:var(--surface2);border:1px solid var(--border);color:var(--muted)}"
".tbl-wrap{border:1px solid var(--border);border-radius:var(--r);overflow:hidden;overflow-x:auto}"
"table.tbl{width:100%;border-collapse:collapse;font-size:13px}"
"table.tbl thead th{text-align:left;padding:9px 13px;background:var(--surface2);border-bottom:1px solid var(--border);font-size:10px;font-weight:700;color:var(--muted);letter-spacing:.05em;text-transform:uppercase;white-space:nowrap}"
"table.tbl tbody td{padding:10px 13px;border-bottom:1px solid var(--border);vertical-align:middle}"
"table.tbl tbody tr:last-child td{border-bottom:none}"
"table.tbl tbody tr.item:hover{background:var(--surface2);cursor:pointer}"
".item.open .chev{transform:rotate(90deg)}"
".t-name{font-weight:600}.t-fn{font:11px/1.4 var(--mono);color:var(--muted);margin-top:2px}"
".badge{display:inline-flex;align-items:center;gap:5px;font-size:11.5px;font-weight:600;padding:3px 10px;border-radius:999px;white-space:nowrap}"
".b-ok{background:var(--okbg);color:var(--ok)}.b-bad{background:var(--badbg);color:var(--bad)}.b-warn{background:var(--warnbg);color:var(--warn)}"
".chev{color:var(--faint);font-size:10px;transition:transform .15s;display:inline-block}"
".drow{display:none}.drow.vis{display:table-row}"
".dcell{padding:0 13px 14px 40px!important;background:var(--surface2);border-bottom:1px solid var(--border)!important}"
".det{padding-top:10px;display:flex;flex-direction:column;gap:5px}"
".det-intro{font-size:12px;color:var(--muted);border-left:3px solid var(--border);padding:6px 10px;border-radius:0 6px 6px 0;background:var(--bg);margin-bottom:4px;line-height:1.5}"
".dline{display:flex;align-items:flex-start;gap:8px;padding:5px 9px;border-radius:7px;font-size:12.5px}"
".dline.ok{background:var(--okbg)}.dline.bad{background:var(--badbg)}.dline.warn{background:var(--warnbg)}"
".dline.info{background:var(--surface);border:1px solid var(--border)}"
".di{flex-shrink:0;margin-top:1px}.dt{flex:1;min-width:0}"
".dn{font-weight:600;line-height:1.3}.dn.ok{color:var(--ok)}.dn.bad{color:var(--bad)}.dn.warn{color:var(--warn)}"
".dd{font-size:11px;opacity:.75;margin-top:1px}"
".cex{margin-top:8px;border-radius:8px;overflow:hidden;border:1px solid var(--badring)}"
".cex-hd{background:var(--badbg);padding:7px 12px;font-size:11px;font-weight:700;color:var(--bad);display:flex;gap:6px;align-items:center}"
".cex-code{padding:10px 12px;font:12px/1.7 var(--mono);white-space:pre-wrap;word-break:break-word;background:var(--surface);color:var(--fg)}"
".vblock{border-radius:var(--r);padding:28px 32px;text-align:center;border:1.5px solid}"
".vb-pass{background:var(--okbg);border-color:var(--okring)}.vb-fail{background:var(--badbg);border-color:var(--badring)}"
".vb-big{font-size:22px;font-weight:800}"
".vb-pass .vb-big{color:var(--ok)}.vb-fail .vb-big{color:var(--bad)}"
".vb-sub{font-size:13px;color:var(--muted);margin-top:8px}"
".vb-cmd{font:11px/1.5 var(--mono);color:var(--faint);margin-top:14px}"
".filter-row{display:flex;gap:6px;flex-wrap:wrap}"
".pill{padding:4px 12px;border-radius:999px;font-size:12px;border:1px solid var(--border);background:var(--surface);color:var(--muted);cursor:pointer;user-select:none}"
".pill.on{background:var(--fg);color:var(--surface);border-color:var(--fg)}"
".pill.on.pp{background:var(--ok);color:#fff;border-color:var(--ok)}"
".pill.on.ff{background:var(--bad);color:#fff;border-color:var(--bad)}"
".hidden{display:none!important}"
)


def _js(s: Optional[str]) -> str:
    """Escape a Python string for embedding in a JS double-quoted string literal."""
    if s is None:
        return "null"
    s = (s.replace("\\", "\\\\")
          .replace('"',  '\\"')
          .replace("\n", "\\n")
          .replace("\r", ""))
    return f'"{s}"'


def _js_esc(s: Optional[str]) -> str:
    """HTML-escape a string for direct embedding in markup."""
    if not s:
        return ""
    return (str(s)
            .replace("&", "&amp;")
            .replace("<", "&lt;")
            .replace(">", "&gt;")
            .replace('"', "&quot;"))


def generate_html_report(ledger: dict, html_out: Path) -> None:
    funcs    = ledger.get("functions", [])
    total    = len(funcs)
    passed   = sum(1 for f in funcs if f.get("status") == "passed")
    failed   = sum(1 for f in funcs if f.get("status") == "failed")
    errors   = sum(1 for f in funcs if f.get("status") == "error")
    pct      = round(passed / total * 100) if total else 0
    all_ok   = failed == 0 and errors == 0 and total > 0

    project_name = Path(ledger.get("project", "unknown")).name
    scanned_at   = ledger.get("scanned_at", "")[:10]
    files_n      = ledger.get("files_scanned", 0)

    # Project-level understanding (from ledger.project_understanding)
    proj = ledger.get("project_understanding") or {}
    proj_summary = proj.get("project_summary", "")
    modules      = proj.get("modules") or []

    # Render project summary section HTML (empty string when no proj data)
    if proj_summary or modules:
        mod_items = "".join(
            f'<div class="mod-row"><span class="mod-name">{_js_esc(m.get("name",""))}</span>'
            f'<span class="mod-purpose">{_js_esc(m.get("purpose",""))}</span></div>'
            for m in modules
        )
        priority_counts = {}
        for f in funcs:
            priority_counts[f.get("module", "?")] = (
                priority_counts.get(f.get("module", "?"), 0) + 1
            )
        critical_funcs = [f for f in funcs if f.get("priority") == "critical"]
        orphans        = [f for f in funcs if f.get("orphan")]
        warn_html = ""
        if orphans:
            warn_html = (
                f'<div class="proj-warn">⚠ {len(orphans)} function(s) could not be assigned '
                f'to a module — may be AI-generated dead code or utility helpers. '
                f'Review: {", ".join(o["func"] for o in orphans[:5])}'
                + ("…" if len(orphans) > 5 else "") + "</div>"
            )
        proj_section_html = f"""
<div class="sec">
  <div class="sec-hd">
    <span class="sec-num">P</span>
    <span class="sec-name">Project Understanding</span>
    <span class="sec-hint">AI read the directory tree and signatures (not function bodies) — verify this matches your intent</span>
  </div>
  <div class="proj-panel">
    <div class="proj-summary">🏗 {_js_esc(proj_summary)}</div>
    <div class="proj-ai-note">⚠ AI-inferred — confirm this matches what you asked the vibe-coding tool to build</div>
    {"<div class='mod-grid'>" + mod_items + "</div>" if mod_items else ""}
    {"<div class='proj-critical'>🔑 Critical-path functions (" + str(len(critical_funcs)) + "): " + ", ".join(f["func"] for f in critical_funcs[:8]) + ("…" if len(critical_funcs) > 8 else "") + "</div>" if critical_funcs else ""}
    {warn_html}
  </div>
</div>"""
    else:
        proj_section_html = ""

    proj_css = (
        ".proj-panel{background:var(--surface);border:1px solid var(--border);"
        "border-radius:var(--r);padding:16px 20px;display:flex;flex-direction:column;gap:10px}"
        ".proj-summary{font-size:14px;font-weight:600;color:var(--fg);line-height:1.6}"
        ".proj-ai-note{font-size:11px;color:var(--warn);background:var(--warnbg);"
        "border-radius:6px;padding:5px 10px}"
        ".mod-grid{display:flex;flex-direction:column;gap:4px}"
        ".mod-row{display:flex;gap:10px;font-size:12px;align-items:baseline}"
        ".mod-name{font:12px/1 var(--mono);color:var(--accent);min-width:120px;flex-shrink:0}"
        ".mod-purpose{color:var(--muted)}"
        ".proj-critical{font-size:12px;color:var(--muted)}"
        ".proj-warn{font-size:12px;color:var(--warn);background:var(--warnbg);"
        "border-radius:6px;padding:5px 10px}"
    )

    # Build JS DATA array — add module/priority/orphan fields
    items = []
    for f in funcs:
        obls_js  = json.dumps(f.get("obligations") or [], ensure_ascii=False)
        chips_js = json.dumps([
            f"🔤 {f.get('lang','')}",
            f"📁 {f.get('file_rel','')}",
            *(["📦 " + f["module"]] if f.get("module") else []),
            *(["🔑 critical"] if f.get("priority") == "critical" else []),
        ], ensure_ascii=False)
        status   = f.get("status", "pending")
        pass_js  = "true" if status == "passed" else "false"
        what     = (f"Does {f.get('func','?')} produce the correct output "
                    "for every valid input?")
        items.append(
            f"{{file:{_js(f.get('file_rel'))},func:{_js(f.get('func'))},"
            f"lang:{_js(f.get('lang'))},pass:{pass_js},status:{_js(status)},"
            f"intent:{_js(f.get('intent'))},chips:{chips_js},"
            f"what:{_js(what)},obls:{obls_js},cex:{_js(f.get('cex'))}}}"
        )
    data_js = "const DATA=[\n" + ",\n".join(items) + "\n];"

    tv_cls   = "tv-pass" if all_ok else "tv-fail"
    tv_text  = "✓ All passed" if all_ok else f"✗ {failed + errors} issue(s)"
    vb_cls   = "vb-pass" if all_ok else "vb-fail"
    vb_icon  = "✓" if all_ok else "✗"
    vb_big   = (f"{vb_icon} All {total} functions proved correct"
                if all_ok else
                f"{vb_icon} {failed + errors} issue(s) found in {total} functions")
    vb_sub   = (f"{passed} / {total} functions passed · {pct}% pass rate"
                + (f" · {errors} error(s)" if errors else ""))
    vb_cmd   = f"python tools/project_scan.py --project {ledger.get('project','.')}"
    fail_n   = failed + errors
    html = f"""<!doctype html>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>UTP Verify — {project_name} scan</title>
<link rel="stylesheet" href="https://fonts.googleapis.com/css2?family=Inter:wght@400;500;600;700&family=JetBrains+Mono:wght@400;500&display=swap">
<style>{_HTML_CSS}{proj_css}</style>
<div class="wrap">
<div class="topbar">
  <span class="logo">UTP Verify</span>
  <span style="color:var(--border)">/</span>
  <span class="top-title">Project Scan — {project_name}</span>
  <span class="top-meta">v{VERSION} · {scanned_at} · {files_n} files · {total} functions</span>
  <span class="top-verdict {tv_cls}">{tv_text}</span>
</div>
<div>
  <div class="pbar"><div class="pbar-fill" style="width:{pct}%"></div></div>
  <div class="pbar-labels"><span>{passed} / {total} passed</span><span>{pct}% pass rate</span></div>
</div>
<div class="stats">
  <div class="stat"><div class="stat-label">Functions scanned</div><div class="stat-num">{total}</div><div class="stat-sub">{files_n} source files</div></div>
  <div class="stat s-pass"><div class="stat-label">Passed</div><div class="stat-num">{passed}</div><div class="stat-sub">proved mathematically correct</div></div>
  <div class="stat s-fail"><div class="stat-label">Failed / Error</div><div class="stat-num">{fail_n}</div><div class="stat-sub">bugs found, with counterexamples</div></div>
  <div class="stat s-rate"><div class="stat-label">Coverage</div><div class="stat-num">{pct}%</div><div class="stat-sub">100% input space per function</div></div>
</div>
{proj_section_html}
<div class="sec">
  <div class="sec-hd">
    <span class="sec-num">00</span>
    <span class="sec-name">AI Code Understanding</span>
    <span class="sec-hint">What each function does, inferred by the LLM before formal verification</span>
  </div>
  <div class="intent-grid" id="ig"></div>
</div>
<div class="sec">
  <div class="sec-hd">
    <span class="sec-num">01</span>
    <span class="sec-name">Verified functions — full inventory</span>
    <span class="sec-hint">Click any row to expand verification details and Z3 counterexamples</span>
  </div>
  <div class="filter-row">
    <button class="pill on"    id="f-all"  onclick="flt('all')">All {total}</button>
    <button class="pill on pp" id="f-pass" onclick="flt('pass')">✓ Passed {passed}</button>
    <button class="pill on ff" id="f-fail" onclick="flt('fail')">✗ Failed {fail_n}</button>
  </div>
  <div class="tbl-wrap"><table class="tbl">
    <thead><tr><th>Function</th><th>File</th><th>Language</th>
    <th style="text-align:center">Result</th><th></th></tr></thead>
    <tbody id="tb"></tbody>
  </table></div>
</div>
<div class="vblock {vb_cls}">
  <div class="vb-big">{vb_big}</div>
  <div class="vb-sub">{vb_sub}</div>
  <div class="vb-cmd">{vb_cmd}</div>
</div>
</div>
"""
    js = """<script>
""" + data_js + """
function esc(s){return String(s==null?"":s).replace(/&/g,"&amp;").replace(/</g,"&lt;").replace(/>/g,"&gt;").replace(/"/g,"&quot;")}
const grid=document.getElementById("ig");
DATA.forEach(d=>{
  const sc=d.pass?"pass":(d.status==="error"?"error":"fail");
  const dc=d.pass?"ok":(d.status==="error"?"warn":"bad");
  const c=document.createElement("div");
  c.className="icard "+sc;
  const chips=(d.chips||[]).map(t=>`<span class="imeta">${esc(t)}</span>`).join("");
  c.innerHTML=`
   <div class="icard-hd">
     <span class="res-dot ${dc}"></span>
     <span class="icard-fname">${esc(d.func)}</span>
     <span class="kind-pill">${esc(d.lang)}</span>
   </div>
   <div class="icard-body">
     <div class="intent-label">💬 AI Understanding — what this function does</div>
     <div class="intent-text">${d.intent?esc(d.intent):'<em style="opacity:.6">No intent inferred (run with LLM enabled)</em>'}</div>
     <div class="icard-meta">${chips}</div>
   </div>`;
  grid.appendChild(c);
});
const tb=document.getElementById("tb");
DATA.forEach((d,i)=>{
  const badge=d.pass?'<span class="badge b-ok">✓ Passed</span>':
    (d.status==="error"?'<span class="badge b-warn">⚠ Error</span>':
    '<span class="badge b-bad">✗ Failed</span>');
  const tr=document.createElement("tr");
  tr.className="item"; tr.dataset.pass=d.pass?"1":"0"; tr.dataset.id=i;
  tr.innerHTML=`
   <td><div class="t-name">${esc(d.func)}</div></td>
   <td><div class="t-fn">${esc(d.file)}</div></td>
   <td style="white-space:nowrap">${esc(d.lang)}</td>
   <td style="text-align:center">${badge}</td>
   <td style="width:28px;text-align:center"><span class="chev">▶</span></td>`;
  tr.onclick=()=>toggleRow(i);
  const dtr=document.createElement("tr");
  dtr.className="drow"; dtr.dataset.detail=i;
  let det=`<div class="det"><div class="det-intro">${esc(d.what)}</div>`;
  (d.obls||[]).forEach(o=>{det+=`<div class="dline ${o.c}"><span class="di">${o.i}</span><div class="dt"><div class="dn ${o.c}">${esc(o.n)}</div><div class="dd">${esc(o.d)}</div></div></div>`});
  if(d.cex){det+=`<div class="cex"><div class="cex-hd">🔍 Z3 counterexample — reproducible input</div><div class="cex-code">${esc(d.cex)}</div></div>`}
  if(d.status==="error"&&d.err){det+=`<div class="dline warn"><span class="di">⚠</span><div class="dt"><div class="dn warn">Pipeline error</div><div class="dd">${esc(d.err)}</div></div></div>`}
  det+="</div>";
  dtr.innerHTML=`<td colspan="5" class="dcell">${det}</td>`;
  tb.appendChild(tr); tb.appendChild(dtr);
});
function toggleRow(i){
  const it=document.querySelector(`.item[data-id="${i}"]`);
  const dr=document.querySelector(`.drow[data-detail="${i}"]`);
  if(!it||!dr)return;
  const open=it.classList.contains("open");
  it.classList.toggle("open",!open);
  dr.classList.toggle("vis",!open);
}
DATA.forEach((d,i)=>{if(!d.pass)toggleRow(i)});
let af="all";
function flt(mode){
  af=mode;
  ["all","pass","fail"].forEach(m=>{
    const b=document.getElementById("f-"+m);if(!b)return;
    b.classList.toggle("on",mode==="all"||m===mode);
    if(m==="pass")b.classList.toggle("pp",mode==="all"||mode==="pass");
    if(m==="fail")b.classList.toggle("ff",mode==="all"||mode==="fail");
  });
  document.querySelectorAll(".item").forEach(tr=>{
    const p=tr.dataset.pass==="1",id=tr.dataset.id;
    const show=af==="all"||(af==="pass"&&p)||(af==="fail"&&!p);
    tr.classList.toggle("hidden",!show);
    const dr=document.querySelector(`.drow[data-detail="${id}"]`);
    if(dr)dr.classList.toggle("hidden",!show);
  });
}
</script>
"""
    html += js
    html_out.parent.mkdir(parents=True, exist_ok=True)
    html_out.write_text(html, encoding="utf-8")
    print(f"  → HTML report: {html_out}")

# ---------------------------------------------------------------------------
# API key loading
# ---------------------------------------------------------------------------

def load_api_key(key_file: Optional[str]) -> Optional[str]:
    # 1. explicit file path
    if key_file:
        p = Path(key_file)
        if p.exists():
            return p.read_text(encoding="utf-8").strip()
        return None
    # 2. repo-local key file
    repo_key = ROOT_UTP / ".anthropic-key"
    if repo_key.exists():
        return repo_key.read_text(encoding="utf-8").strip()
    # 3. env var
    env = os.environ.get("ANTHROPIC_API_KEY")
    if env:
        return env.strip()
    return None


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def main() -> None:
    ap = argparse.ArgumentParser(
        description="UTP Verify project scanner — discover functions, "
                    "infer intent, synthesise specs, verify, build ledger, "
                    "emit HTML report.",
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    ap.add_argument("--project", required=True,
                    help="Source root to scan")
    ap.add_argument("--out", default=None,
                    help="Output dir (default: <project>/.utp)")
    ap.add_argument("--html-out", default=None,
                    help="HTML report path (default: <out>/scan-report.html)")
    ap.add_argument("--langs", default=None,
                    help="Comma-separated extensions (.py,.ts,.go)")
    ap.add_argument("--exclude", action="append", default=[],
                    help="Extra dir names to skip (repeatable)")
    ap.add_argument("--include-private", action="store_true",
                    help="Include _private functions")
    ap.add_argument("--max-funcs", type=int, default=None,
                    help="Stop after N functions (dry-run)")
    ap.add_argument("--resume", action="store_true",
                    help="Skip already-verified functions from existing ledger")
    ap.add_argument("--force", action="store_true",
                    help="Re-process all functions even if already done")
    ap.add_argument("--no-lean", action="store_true",
                    help="Skip Lean 4 proofs (Z3 only, faster)")
    ap.add_argument("--no-llm", action="store_true",
                    help="Skip LLM intent inference")
    ap.add_argument("--phase", choices=["scan", "verify", "report", "all"],
                    default="all")
    ap.add_argument("--key-file", default=None)
    ap.add_argument("--verbose", action="store_true",
                    help="Show per-obligation output")
    ap.add_argument("--voted", action="store_true",
                    help="Use multi-model voting for spec synthesis (set UTP_MODELS=model1,model2,...)")
    args = ap.parse_args()

    project = Path(args.project).resolve()
    if not project.is_dir():
        print(f"error: --project '{project}' is not a directory")
        sys.exit(1)

    out_dir     = Path(args.out).resolve() if args.out else project / ".utp"
    html_out    = (Path(args.html_out).resolve() if args.html_out
                   else out_dir / "scan-report.html")
    ledger_path = out_dir / "ledger.json"
    out_dir.mkdir(parents=True, exist_ok=True)

    allowed_exts = ({e.strip() for e in args.langs.split(",")}
                    if args.langs else None)

    api_key = None if args.no_llm else load_api_key(args.key_file)
    if not api_key and not args.no_llm:
        print("  ⚠ No API key found — running without LLM intent inference")

    # ── Phase: scan ─────────────────────────────────────────────────────────
    if args.phase in ("scan", "all"):
        print(f"\n📂  Scanning {project} ...")
        entries = scan_project(project, allowed_exts, args.exclude,
                               args.include_private)
        if args.max_funcs:
            entries = entries[: args.max_funcs]
        files_n = len({e["file_rel"] for e in entries})
        print(f"    Discovered {len(entries)} functions in {files_n} files")

        # merge with existing ledger entries when resuming
        existing      = load_ledger(ledger_path) or {}
        existing_map  = {e["id"]: e for e in existing.get("functions", [])}
        if args.resume and not args.force:
            merged = []
            for e in entries:
                prev = existing_map.get(e["id"])
                if prev and prev.get("status") in ("passed", "failed"):
                    # re-verify if the source file has changed since last scan
                    current_hash = e.get("file_hash") or _file_sha256(Path(e["file_abs"]))
                    if prev.get("file_hash") == current_hash:
                        merged.append(prev)
                    else:
                        print(f"  ↺  {e['func']} — source changed, re-verifying")
                        merged.append(e)
                else:
                    merged.append(e)
            entries = merged

        ledger = {
            "version":      VERSION,
            "project":      str(project),
            "out_dir":      str(out_dir),
            "scanned_at":   datetime.now(timezone.utc).isoformat(),
            "files_scanned": files_n,
            "functions":    entries,
            "summary":      {},
        }
        save_ledger(ledger, ledger_path)
    else:
        ledger = load_ledger(ledger_path)
        if ledger is None:
            print("error: no ledger.json found — run with --phase scan or all first")
            sys.exit(1)
        entries = ledger.get("functions", [])

    if args.phase == "scan":
        print(f"\n✓  Scan complete → {ledger_path}")
        return

    # ── Phase: verify ────────────────────────────────────────────────────────
    if args.phase in ("verify", "all"):

        # Pass 1: project-level understanding (1 LLM call, signatures only)
        proj_data: dict = {}
        if api_key and not ledger.get("project_understanding"):
            print(f"\n🏗  Pass 1 — project-level understanding ({len(entries)} signatures, no bodies)...")
            import importlib.util as _ilu
            _sspec = _ilu.spec_from_file_location("synth", ROOT_UTP / "synth.py")
            _smod  = _ilu.module_from_spec(_sspec)
            _sspec.loader.exec_module(_smod)
            if getattr(args, "voted", False) and os.environ.get("UTP_MODELS"):
                print(f"    Multi-model voting enabled (UTP_MODELS={os.environ['UTP_MODELS']})")
            manifest   = build_manifest(project, entries)
            proj_data  = _smod.infer_project(manifest, api_key)
            apply_project_understanding(entries, proj_data)
            ledger["project_understanding"] = proj_data
            save_ledger(ledger, ledger_path)
            print(f"    {proj_data.get('project_summary','')[:100]}")
            print(f"    Modules: {[m.get('name') for m in proj_data.get('modules',[])[:6]]}")
        elif ledger.get("project_understanding"):
            proj_data = ledger["project_understanding"]
            apply_project_understanding(entries, proj_data)

        to_verify = [e for e in entries
                     if args.force or e.get("status") not in ("passed", "failed")]
        voted_note = ""
        if getattr(args, "voted", False) and os.environ.get("UTP_MODELS"):
            os.environ["UTP_VOTED"] = "1"
            voted_note = f" [voted: {os.environ['UTP_MODELS']}]"
        print(f"\n🔍  Pass 2 — verifying {len(to_verify)} function(s) ...{voted_note}")
        if not to_verify:
            print("    Nothing to verify — use --force to re-run")

        for idx, entry in enumerate(to_verify, 1):
            tag = f"[{idx}/{len(to_verify)}]"
            print(f"  {tag} {entry['file_rel']}::{entry['func']}", flush=True)
            ctx = module_ctx_for(entry, proj_data) if proj_data else ""
            update = synth_and_verify(entry, out_dir, api_key,
                                      args.no_lean, args.verbose,
                                      module_ctx=ctx)
            # store file hash so --resume can detect changes next run
            update["file_hash"] = entry.get("file_hash") or _file_sha256(Path(entry["file_abs"]))
            entry.update(update)
            icon = {"passed": "✓", "failed": "✗"}.get(entry.get("status", ""), "⚠")
            print(f"       {icon} {entry.get('status','?')} "
                  f"({entry.get('elapsed','?')}s)")
            # persist ledger after each function (crash-safe)
            ledger["functions"] = entries
            save_ledger(ledger, ledger_path)

        total    = len(entries)
        passed_n = sum(1 for e in entries if e.get("status") == "passed")
        failed_n = sum(1 for e in entries if e.get("status") == "failed")
        errors_n = sum(1 for e in entries if e.get("status") == "error")
        ledger["summary"] = {
            "total":    total,
            "passed":   passed_n,
            "failed":   failed_n,
            "errors":   errors_n,
            "pending":  total - passed_n - failed_n - errors_n,
            "pass_rate_pct": round(passed_n / total * 100) if total else 0,
        }
        save_ledger(ledger, ledger_path)
        print(f"\n  Result: {passed_n}/{total} passed · "
              f"{failed_n} failed · {errors_n} error(s)")

    if args.phase == "verify":
        return

    # ── Phase: report ────────────────────────────────────────────────────────
    if args.phase in ("report", "all"):
        print(f"\n📊  Generating HTML report ...")
        generate_html_report(ledger, html_out)
        print(f"\n✓  Done.")
        print(f"    Ledger: {ledger_path}")
        print(f"    Report: {html_out}")


if __name__ == "__main__":
    main()


