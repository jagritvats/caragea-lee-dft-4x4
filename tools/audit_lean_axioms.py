#!/usr/bin/env python3
"""Type-check a Lean 4 file and audit the axioms of EVERY theorem in it.

Usage: python tools/audit_lean_axioms.py FILE.lean [FILE.lean ...]

For each file this script
  * rejects `sorry`, `admit`, `native_decide` and user `axiom` declarations;
  * collects every `theorem` / `lemma` (including `private` ones), qualified
    by the enclosing `namespace`s;
  * appends `#print axioms <name>` for each of them to a temporary copy of the
    file, runs `lean` on it, and requires that every theorem reports only
    axioms from {propext, Classical.choice, Quot.sound};
  * fails (exit code 1) on any Lean error or warning, on any missing report,
    or on any other axiom.
"""
import os
import re
import subprocess
import sys
import tempfile

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
DECL = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)?(?:theorem|lemma)\s+([^\s:({\[]+)")
NS_OPEN = re.compile(r"^\s*namespace\s+(\S+)")
SEC_OPEN = re.compile(r"^\s*section\b\s*(\S*)")
END = re.compile(r"^\s*end\b\s*(\S*)")
FORBIDDEN = re.compile(r"\b(sorry|admit|native_decide)\b|^\s*axiom\b", re.M)


def strip_comments(src):
    src = re.sub(r"/-.*?-/", lambda m: "\n" * m.group(0).count("\n"), src, flags=re.S)
    return re.sub(r"--[^\n]*", "", src)


def theorem_names(code):
    stack, names = [], []  # stack of ("ns", name) / ("sec", name)
    for line in code.splitlines():
        if m := NS_OPEN.match(line):
            stack.append(("ns", m.group(1)))
        elif m := SEC_OPEN.match(line):
            stack.append(("sec", m.group(1)))
        elif END.match(line) and stack:
            stack.pop()
        elif m := DECL.match(line):
            prefix = ".".join(n for kind, n in stack if kind == "ns")
            names.append(f"{prefix}.{m.group(1)}" if prefix else m.group(1))
    return names


def audit(path):
    with open(path, encoding="utf-8") as f:
        src = f.read()
    code = strip_comments(src)
    bad = FORBIDDEN.search(code)
    if bad:
        print(f"FAIL {path}: forbidden token {bad.group(0)!r}")
        return False
    names = theorem_names(code)
    if not names:
        print(f"FAIL {path}: no theorems found")
        return False
    # drop the file's own #print axioms lines; we audit every theorem ourselves
    body = "\n".join(l for l in src.splitlines() if not l.lstrip().startswith("#print axioms"))
    body += "\n\n" + "\n".join(f"#print axioms {n}" for n in names) + "\n"
    with tempfile.TemporaryDirectory() as td:
        tmp = os.path.join(td, "AxiomAudit.lean")
        with open(tmp, "w", encoding="utf-8") as f:
            f.write(body)
        proc = subprocess.run(["lean", tmp], capture_output=True, text=True, encoding="utf-8")
    out = proc.stdout + proc.stderr
    ok = proc.returncode == 0
    if re.search(r"\b(error|warning)\b", out):
        ok = False
    def public(name):
        # private declarations are reported as `_private.<module>.<n>.<Name>`
        return re.sub(r"^_private\.(?:[^.]+\.)*?\d+\.", "", name)

    reports = {}
    for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", out):
        reports[public(m.group(1))] = {a.strip() for a in m.group(2).split(",") if a.strip()}
    for m in re.finditer(r"'([^']+)' does not depend on any axioms", out):
        reports[public(m.group(1))] = set()
    used = set()
    for n in names:
        if n not in reports:
            print(f"  missing axiom report for {n}")
            ok = False
            continue
        extra = reports[n] - ALLOWED
        used |= reports[n]
        if extra:
            print(f"  {n}: disallowed axioms {sorted(extra)}")
            ok = False
    status = "OK" if ok else "FAIL"
    print(f"{status} {path}: {len(names)} theorems audited; axioms used overall: "
          f"{sorted(used) if used else 'none'}")
    if not ok:
        print(out)
    return ok


def main(argv):
    if len(argv) < 2:
        print(__doc__)
        return 2
    results = [audit(p) for p in argv[1:]]
    return 0 if all(results) else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
