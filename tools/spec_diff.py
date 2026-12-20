"""
spec_diff: semantic version management for UTP spec files.

Detects breaking changes between two versions of a spec by running
utp-verify four times:

  a) check old  -> old spec is internally consistent
  b) check new  -> new spec is internally consistent
  c) refine old by new -> new is at least as strong as old
  d) refine new by old -> old is at least as strong as new

Classification:
  OLD_INVALID   old spec failed its own consistency check
  NEW_INVALID   new spec failed its own consistency check
  EQUIVALENT    both refinements hold (no semantic change)
  STRENGTHENING new refines old, old does not refine new (backward compatible)
  BREAKING      old refines new, new does not refine old (clients may break)
  INCOMPATIBLE neither refinement holds (specs diverged)

Usage:
    python tools/spec_diff.py old.json new.json [--z3 z3.exe] [--exe utp-verify.exe] [--json] [--watch]
"""
import argparse
import json
import os
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent

WATCH_POLL_SECONDS = 2.0


def _ensure_utf8_stdio():
    for name in ("stdout", "stderr"):
        stream = getattr(sys, name, None)
        if stream is None:
            continue
        try:
            stream.reconfigure(encoding="utf-8", errors="replace")
        except Exception:
            pass


def find_exe(override):
    if override:
        return override
    candidates = [
        ROOT / "utp-verify" / "target" / "release" / "utp-verify.exe",
        ROOT / "utp-verify" / "target" / "release" / "utp-verify",
        ROOT.parent / "utp-verify" / "target" / "release" / "utp-verify.exe",
        HERE / "utp-verify.exe",
    ]
    for c in candidates:
        if c.exists():
            return str(c)
    return "utp-verify"


def find_z3(override):
    if override:
        return override
    env = os.environ.get("UTP_Z3")
    if env:
        return env
    local = ROOT / "tools" / "z3-5.5.0-x64-win" / "bin" / "z3.exe"
    if local.exists():
        return str(local)
    return "z3"


def run(exe, z3, args):
    cmd = [exe] + args + ["--no-cache"]
    env = dict(os.environ)
    env["UTP_Z3"] = z3
    try:
        proc = subprocess.run(cmd, capture_output=True, encoding="utf-8",
                               errors="replace", timeout=300, env=env)
        out = (proc.stdout or "") + (proc.stderr or "")
        return proc.returncode == 0, out.strip()
    except Exception as exc:  # missing exe, timeout, ...
        return False, "error running {}: {}".format(" ".join(cmd), exc)


def spec_name(path):
    try:
        with open(path, "r", encoding="utf-8") as f:
            return json.load(f).get("name", "?")
    except Exception:
        return "?"


def diff(old, new, exe, z3):
    details = []

    old_ok, out = run(exe, z3, ["check", "--spec", old])
    details.append("check old ({}): {}".format(old, "pass" if old_ok else "fail"))
    if out:
        details.append(out)

    new_ok = False
    if old_ok:
        new_ok, out = run(exe, z3, ["check", "--spec", new])
        details.append("check new ({}): {}".format(new, "pass" if new_ok else "fail"))
        if out:
            details.append(out)

    new_refines_old = False
    old_refines_new = False
    if old_ok and new_ok:
        new_refines_old, out = run(exe, z3, ["refine", "--spec", old, "--imp", new])
        details.append("refine old by new: {}".format("pass" if new_refines_old else "fail"))
        if out:
            details.append(out)
        old_refines_new, out = run(exe, z3, ["refine", "--spec", new, "--imp", old])
        details.append("refine new by old: {}".format("pass" if old_refines_new else "fail"))
        if out:
            details.append(out)

    if not old_ok:
        classification = "OLD_INVALID"
    elif not new_ok:
        classification = "NEW_INVALID"
    elif new_refines_old and old_refines_new:
        classification = "EQUIVALENT"
    elif new_refines_old:
        classification = "STRENGTHENING"
    elif old_refines_new:
        classification = "BREAKING"
    else:
        classification = "INCOMPATIBLE"

    return {
        "old": old,
        "new": new,
        "old_name": spec_name(old),
        "new_name": spec_name(new),
        "old_ok": old_ok,
        "new_ok": new_ok,
        "new_refines_old": new_refines_old,
        "old_refines_new": old_refines_new,
        "classification": classification,
        "details": details,
    }


def mark(flag):
    return "\u2713" if flag else "\u2717"


def render_text(res):
    lines = [
        "Semantic diff: {} -> {}".format(res["old"], res["new"]),
        "Old spec:  {} consistent ({})".format(mark(res["old_ok"]), res["old_name"]),
    ]
    if res["old_ok"]:
        lines.append("New spec:  {} consistent ({})".format(mark(res["new_ok"]), res["new_name"]))
    if res["old_ok"] and res["new_ok"]:
        lines.append("New refines old: {}".format(mark(res["new_refines_old"])))
        lines.append("Old refines new: {}".format(mark(res["old_refines_new"])))
    lines.append("Classification: {}".format(res["classification"]))
    return "\n".join(lines)


def mtimes(paths):
    out = {}
    for p in paths:
        try:
            out[p] = os.path.getmtime(p)
        except OSError:
            out[p] = None
    return out


def main(argv=None):
    _ensure_utf8_stdio()
    ap = argparse.ArgumentParser(description="Semantic diff of two UTP spec versions")
    ap.add_argument("old", help="path to old spec JSON")
    ap.add_argument("new", help="path to new spec JSON")
    ap.add_argument("--exe", help="path to utp-verify executable")
    ap.add_argument("--z3", help="path to z3 executable")
    ap.add_argument("--json", action="store_true", help="emit JSON instead of text")
    ap.add_argument("--watch", action="store_true",
                    help="poll both specs for changes and re-run the diff")
    args = ap.parse_args(argv)

    exe = find_exe(args.exe)
    z3 = find_z3(args.z3)

    old = os.path.abspath(args.old)
    new = os.path.abspath(args.new)
    for p in (old, new):
        if not os.path.exists(p):
            print("error: spec not found: {}".format(p), file=sys.stderr)
            return 2

    res = diff(old, new, exe, z3)
    if args.json:
        print(json.dumps(res, indent=2, ensure_ascii=False))
    else:
        print(render_text(res))

    if not args.watch:
        bad = ("OLD_INVALID", "NEW_INVALID", "BREAKING", "INCOMPATIBLE")
        return 1 if res["classification"] in bad else 0

    print("--- watching for changes (Ctrl+C to exit) ---")
    try:
        last = mtimes([old, new])
        while True:
            time.sleep(WATCH_POLL_SECONDS)
            cur = mtimes([old, new])
            if cur != last:
                print()
                print("=" * 60)
                print("change detected at {}".format(time.strftime("%H:%M:%S")))
                res = diff(old, new, exe, z3)
                if args.json:
                    print(json.dumps(res, indent=2, ensure_ascii=False))
                else:
                    print(render_text(res))
                last = cur
    except KeyboardInterrupt:
        print()
        print("watch stopped")
    return 0


if __name__ == "__main__":
    sys.exit(main())
