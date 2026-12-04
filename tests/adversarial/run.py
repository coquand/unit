#!/usr/bin/env python3
"""Precise adversarial tests: each negative test names what must be rejected and why.

A test is a .seg file under tests/adversarial/ (any depth).  Annotations are
comments:

  --! reject NAME: TEXT      the declaration NAME fails, and its message contains TEXT
  --! scope-error: TEXT      resolution rejects the file, with TEXT in the message
  --! parse-error: TEXT      the parser rejects the file, with TEXT in the message
  --! accept NAME            NAME is checked and accepted (in the test and the control)
  ... --@bad                 this line belongs to the invalid derivation
  --@good TEXT               TEXT replaces this line in the control only

A file with any reject/scope-error/parse-error expectation is a negative test
and must have --@bad lines.  It is run twice:

  test     the file as written: exactly the expected rejections happen (no other
           declaration fails), each with its expected message;
  control  the --@bad lines removed and the --@good lines uncommented: everything
           is accepted.

So each negative test has its preliminaries, an accepted near miss (the control)
and an invalid derivation rejected at a named declaration for a named reason.
A file without expectations is a positive test: everything is accepted.  In every
run a timeout, an INTERNAL ERROR, an OVERRUN, or an unexpected PARSE/SCOPE ERROR
is a failure.

  python3 tests/adversarial/run.py [--checker PATH] [--jobs N] [FILE_OR_DIR ...]
"""
import argparse
import concurrent.futures
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent

REJECT = re.compile(r"^\s*--!\s*reject\s+(\S+?)\s*:\s*(.*?)\s*$")
FILEERR = re.compile(r"^\s*--!\s*(scope-error|parse-error)\s*:\s*(.*?)\s*$")
ACCEPT = re.compile(r"^\s*--!\s*accept\s+(\S+)\s*$")
GOOD = re.compile(r"^(\s*)--@good\s?(.*)$")
LISTED = re.compile(r"^  (\S+)  [0-9.]+ s$")


class Spec:
    def __init__(self, text):
        self.rejects = {}      # name -> [substrings]
        self.file_error = None  # (kind, substring)
        self.accepts = []
        self.has_bad = False
        for line in text.splitlines():
            if m := REJECT.match(line):
                self.rejects.setdefault(m.group(1), []).append(m.group(2))
            elif m := FILEERR.match(line):
                self.file_error = (m.group(1), m.group(2))
            elif m := ACCEPT.match(line):
                self.accepts.append(m.group(1))
            if "--@bad" in line:
                self.has_bad = True

    @property
    def negative(self):
        return bool(self.rejects) or self.file_error is not None


def control_text(text):
    out = []
    for line in text.splitlines():
        if "--@bad" in line:
            continue
        if m := GOOD.match(line):
            out.append(m.group(1) + m.group(2))
        else:
            out.append(line)
    return "\n".join(out) + "\n"


def parse_output(out):
    """The outcome of a run: file-level error, failures with messages, listing."""
    lines = out.splitlines()
    res = {"file_error": None, "failed": {}, "internal": [], "overrun": [],
           "listed": set(), "ok": False}
    i = 0
    while i < len(lines):
        line = lines[i]
        if line in ("SCOPE ERROR", "PARSE ERROR"):
            kind = "scope-error" if line == "SCOPE ERROR" else "parse-error"
            res["file_error"] = (kind, "\n".join(lines[i + 1:]))
            break
        if line.startswith("FAILED: "):
            name = line[len("FAILED: "):].strip()
            msg = []
            i += 1
            while i < len(lines) and lines[i].startswith("  ") and not LISTED.match(lines[i]):
                msg.append(lines[i])
                i += 1
            res["failed"].setdefault(name, []).append("\n".join(msg))
            continue
        if line.startswith("INTERNAL ERROR"):
            res["internal"].append(line)
        elif line.startswith("OVERRUN"):
            res["overrun"].append(line)
        elif m := LISTED.match(line):
            res["listed"].add(m.group(1))
        elif line.strip() == "OK":
            res["ok"] = True
        i += 1
    return res


def run_checker(checker, path, timeout):
    try:
        r = subprocess.run([str(checker), path.name, "-v"], cwd=path.parent,
                           capture_output=True, text=True, timeout=timeout)
        return r.returncode, r.stdout + r.stderr, False
    except subprocess.TimeoutExpired:
        return None, "", True


def judge(res, code, timed_out, spec, control):
    """Problems with one run (empty if it behaved as specified)."""
    if timed_out:
        return ["timeout"]
    p = []
    if res["internal"]:
        p.append("internal error: " + "; ".join(res["internal"]))
    if res["overrun"]:
        p.append("overrun: " + "; ".join(res["overrun"]))
    want_err = None if control else spec.file_error
    if res["file_error"]:
        kind, msg = res["file_error"]
        if want_err is None:
            p.append(f"unexpected {kind}: {msg.strip()[:300]}")
        elif want_err[0] != kind:
            p.append(f"expected {want_err[0]}, got {kind}: {msg.strip()[:300]}")
        elif want_err[1] not in msg:
            p.append(f"{kind} without '{want_err[1]}': {msg.strip()[:300]}")
        return p
    if want_err is not None:
        p.append(f"expected {want_err[0]} '{want_err[1]}', but the file was resolved")
        return p
    want = {} if control else spec.rejects
    for name, msgs in res["failed"].items():
        if name not in want:
            p.append(f"unexpected failure of {name}: {' / '.join(m.strip() for m in msgs)[:300]}")
    for name, subs in want.items():
        got = res["failed"].get(name)
        if got is None:
            p.append(f"{name} was not rejected" + ("" if name in res["listed"] else " (not checked)"))
            continue
        text = "\n".join(got)
        for s in subs:
            if s not in text:
                p.append(f"{name} rejected without '{s}': {text.strip()[:300]}")
    for name in spec.accepts:
        if name not in res["listed"]:
            p.append(f"{name} was not checked")
        elif name in res["failed"]:
            p.append(f"{name} was rejected")
    if not want and (code != 0 or not res["ok"]):
        p.append(f"not accepted (exit {code})")
    if want and code == 0:
        p.append("exit status 0 for a rejected file")
    return p


def run_test(checker, path, timeout):
    text = path.read_text()
    spec = Spec(text)
    problems = []
    if spec.negative and not spec.has_bad:
        problems.append("negative test without --@bad lines (no control)")
    code, out, to = run_checker(checker, path, timeout)
    problems += [f"[test] {x}" for x in judge(parse_output(out), code, to, spec, control=False)]
    if spec.has_bad:
        # the control runs next to the original, so that imports resolve
        ctl = path.parent / f".control-{os.getpid()}-{path.name}"
        try:
            ctl.write_text(control_text(text))
            code, out, to = run_checker(checker, ctl, timeout)
        finally:
            ctl.unlink(missing_ok=True)
            problems += [f"[control] {x}" for x in judge(parse_output(out), code, to, spec, control=True)]
    return path, spec, problems


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("paths", nargs="*", type=Path)
    ap.add_argument("--checker", type=Path, default=ROOT / ".lake/build/bin/seg")
    ap.add_argument("--jobs", type=int, default=os.cpu_count() or 4)
    ap.add_argument("--timeout", type=float, default=60)
    args = ap.parse_args()
    roots = args.paths or [HERE]
    # files named explicitly always run; in directories, lib/ holds helpers, not tests
    files = sorted({f.resolve() for r in roots
                    for f in ([r] if r.is_file() else
                              [g for g in r.rglob("*.seg") if "lib" not in g.relative_to(r).parts[:-1]])
                    if not f.name.startswith(".")})
    checker = args.checker.resolve()
    bad = 0
    with concurrent.futures.ThreadPoolExecutor(args.jobs) as ex:
        for path, spec, problems in ex.map(lambda f: run_test(checker, f, args.timeout), files):
            rel = path.relative_to(HERE) if path.is_relative_to(HERE) else path
            kind = "negative" if spec.negative else "positive"
            if problems:
                bad += 1
                print(f"FAIL {rel} ({kind})")
                for x in problems:
                    print("   ", x)
            else:
                print(f"ok   {rel} ({kind})")
    print(f"{len(files)} tests; {bad} failed")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
