#!/usr/bin/env python3
"""Deterministic adversarial tests, independent of #fails and summary filtering.

Every negative case is a separate process. Positive controls distinguish a
real rejection from broken syntax or an unusable test setup. Reports retain
the source, full diagnostics, exit status, and checker/source hashes.
"""
import argparse
import concurrent.futures
import os
import hashlib
import itertools
import json
from pathlib import Path
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parents[2]
BASE = "level a b ;\ndata N = z | s (n : N) ;\ndata Empty = ;\n"


def cases():
    # Constructor separation, beta reduction, closures and instantiation.
    for i, j in itertools.product(range(5), repeat=2):
        ni = "(" + "s (" * i + "z" + ")" * i + ")"
        nj = "(" + "s (" * j + "z" + ")" * j + ")"
        wrappers = {
            "direct": ("", ni, nj, "N"),
            "beta": ("id (x : N) : N = x ;\n", f"id {ni}", nj, "N"),
            "closure": ("module M (n : N) { f : N -> N = \\ x -> n ; } ;\n",
                        f"M[{ni}].f", f"M[{nj}].f", "(N -> N)"),
            "nested": ("module M (n : N) { module K { f : N -> N = \\ x -> n ; } ; } ;\n",
                       f"M[{ni}].K.f", f"M[{nj}].K.f", "(N -> N)"),
            "record": ("record Box { value : N ; } ;\n",
                       f"new Box[{ni}]", f"new Box[{nj}]", "Box"),
        }
        for kind, (setup, x, y, typ) in wrappers.items():
            yield (f"conversion-{kind}-{i}-{j}", i == j, BASE + setup + f"test : Id {typ} ({x}) ({y}) = refl ({x}) ;\n",
                   ("failed", {"test"}, "does not prove"))

    # All combinations of supplied order assumptions and a demanded lift.
    levels = ["a", "a+", "a++", "b", "b+", "(a \\/ b)"]
    for assumption in ["", "a < b", "b < a", "a = b", "a <= b"]:
        valuations = [(a, b) for a in range(7) for b in range(7)
                      if not assumption or eval(assumption.replace("=", "==")
                          if assumption == "a = b" else assumption, {}, {"a": a, "b": b})]
        def value(term, a, b):
            if "\\/" in term:
                return max(a, b)
            return {"a": a, "b": b}[term[0]] + term.count("+")
        for i, source in enumerate(levels):
            for j, target in enumerate(levels):
                # These simple order theories have a natural-number countermodel
                # whenever the inequality is not valid; domain includes offsets.
                good = all(value(source, a, b) < value(target, a, b) for a, b in valuations)
                premise = f"constraint {assumption} ;\n" if assumption else ""
                yield (f"universe-{assumption or 'none'}-{i}-{j}", good, BASE + premise + f"test : U {target} = U {source} ;\n",
                       ("failed", {"test"}, "type mismatch"))

    accesses = {
        "direct": ("module M { constraint b < a ; up : U a = U b ; } ;", "M.up"),
        "nested": ("module M { constraint b < a ; module K { up : U a = U b ; } ; } ;", "M.K.up"),
        "param": ("module M (c d : Level) { constraint d < c ; up : U c = U d ; } ;", "M[a,b].up"),
        "inner-param": ("module M { constraint b < a ; module K (x : N) { up : U a = U b ; } ; } ;", "M.K[z].up"),
        "alias": ("module M { constraint b < a ; up : U a = U b ; } ; module K = M ;", "K.up"),
        "open": ("module M { constraint b < a ; up : U a = U b ; } ; open M ;", "up"),
    }
    for kind, (setup, expr) in accesses.items():
        for allowed in [False, True]:
            premise = "constraint b < a ;\n" if allowed else ""
            # an alias of the module is itself rejected, as well as the use
            yield (f"guard-{kind}-{allowed}", allowed, BASE + premise + setup + f"\ntest : U a = {expr} ;\n",
                   ("failed", {"K", "test"} if kind == "alias" else {"test"}, "b < a"))

    # syntactic occurrences are rejected by resolution; occurrences through
    # hidden arguments by the checker, at the data type
    syn = ("scope", None, "not strictly positively")
    hid = ("failed", {"D"}, "strict positivity")
    for kind, setup, field, good, why in [
        ("direct", "", "D", True, None),
        ("w", "", "N -> D", True, None),
        ("negative", "", "D -> Empty", False, syn),
        ("double-negative", "", "(D -> Empty) -> Empty", False, syn),
        ("alias", "Neg (X : U a) : U a = X -> Empty ;", "Neg D", False, syn),
        ("hidden", "Neg {X : U a} (x : X) : U a = X -> Empty ;", "Neg x", False, hid),
        ("hidden-let", "Neg {X : U a} (x : X) : U a = X -> Empty ;", "let { T : U a = Neg x ; } in T", False, hid),
        ("hidden-beta", "Neg {X : U a} (x : X) : U a = X -> Empty ; id (T : U a) : U a = T ;", "id (Neg x)", False, hid),
        ("hidden-positive-unsupported", "Same {X : U a} (x : X) : U a = X ;", "Same x", False, hid),
    ]:
        yield f"positivity-{kind}", good, BASE + setup + f"\ndata D : U a = c (x : D) (f : {field}) ;\n", why

    # the absurd elimination used by wrong-rec-result: a recursive result r : N
    # used where Empty is needed must be rejected in the branch for s
    absurd = "absurd : Empty -> N = split { } ; "
    for name, text, good, why in [
        ("self", "bad : Empty = bad ;", False, ("scope", None, "not in scope: bad")),
        ("local-self", "bad : N = let { k : N = k ; } in z ;", False, ("scope", None, "not in scope: k")),
        ("empty-elim", "elim : Empty -> N = split { } ;", True, None),
        ("missing-branch", "f : N -> N = split { z -> z } ;", False,
         ("failed", {"f"}, "missing the branch for s")),
        ("extra-branch", "data B = yes ; f : N -> N = split { z -> z ; s n -> n ; yes -> z } ;", False,
         ("failed", {"f"}, "yes is not a constructor")),
        ("duplicate-branch", "f : N -> N = split { z -> z ; z -> s z ; s n -> n } ;", False,
         ("scope", None, "the name z is declared twice")),
        ("duplicate-unchecked-branch", "f : N -> N = split { z -> z ; z -> Empty ; s n -> n } ;", False,
         ("scope", None, "the name z is declared twice")),
        ("duplicate-constructors", "data Bad = c | c (n : N) ;", False,
         ("scope", None, "the name c is declared twice")),
        # (formerly "wrong-rec-result": its z branch is already ill typed, so it
        # never reached the recursive result; kept under an honest name)
        ("branch-type", "f : N -> Empty = split { z -> z ; s n | r -> r } ;", False,
         ("failed", {"f"}, "in the branch  z ")),
        ("wrong-rec-result-type", absurd + "f : N -> N = split { z -> z ; s n | r -> absurd r } ;", False,
         ("failed", {"f"}, "type mismatch for  r\n    expected : Empty")),
        ("rec-result-positive", absurd + "f : N -> N = split { z -> z ; s n | r -> s r } ;", True, None),
        ("record-refinement", "record Pack { T : U a ; value : T ; } ; bad : Pack[T := Empty] = new Pack[N,z] ;", False,
         ("failed", {"bad"}, "expected : Pack[T := Empty]")),
        ("record-refinement-positive", "record Pack { T : U a ; value : T ; } ; good : Pack[T := N] = new Pack[N,z] ;", True, None),
        ("idj", "bad : Empty = idJ N z (\\ y p -> Empty) z z (refl z) ;", False,
         ("failed", {"bad"}, "constructor z is not in Empty")),
    ]:
        yield name, good, BASE + text + "\n", why

    # Repeated record fields (the historic soundness defect: a projection's type
    # and value disagreed).  The records are written in the current syntax, so
    # that the rejection comes from the resolver, not from the parser.
    dup = ("scope", None, "already declared")
    for x, y in itertools.product(["N", "Empty"], repeat=2):
        yield (f"duplicate-fields-adjacent-{x}-{y}", False,
               BASE + "record R { T : U a ; T : U a ; value : T ; } ;\n"
               + f"r : R = new R[{x}, {y}, z] ;\ncontradiction : Empty = r.value ;\n", dup)
    yield ("duplicate-fields-separated", False,
           BASE + "record R { T : U a ; extra : N ; T : U a ; value : T ; } ;\n", dup)
    yield ("duplicate-fields-nested", False,
           BASE + "module M { record R { T : U a ; T : U a ; value : T ; } ; } ;\n", dup)
    yield ("duplicate-fields-derived", False,
           BASE + "record R { T : U a ; value : T ; T : U a = N ; } ;\n", dup)
    yield ("unique-fields-positive", True,
           BASE + "record R { T : U a ; value : T ; } ;\nr : R = new R[N, z] ;\nv : N = r.value ;\n", None)

def outcome(out):
    """The rejection a run reports: ("parse"|"scope", None, text) for a file-level
    error, else ("failed", names, text) with the failed declarations and their
    messages; INTERNAL ERROR and OVERRUN are reported as such."""
    lines = out.splitlines()
    for k, head in [("parse", "PARSE ERROR"), ("scope", "SCOPE ERROR")]:
        if head in lines:
            return (k, None, "\n".join(lines[lines.index(head) + 1:]))
    names = {l[len("FAILED: "):].strip() for l in lines if l.startswith("FAILED: ")}
    bad = [l for l in lines if l.startswith(("INTERNAL ERROR", "OVERRUN"))]
    return ("broken" if bad else "failed", names, out)


def reason_ok(r, why):
    """Was a rejection the intended one?  A parse error, an internal error, an
    overrun or a timeout never is."""
    if r.get("timeout"):
        return False
    kind, names, text = outcome(r["stdout"] + r["stderr"])
    want_kind, want_names, sub = why
    if kind != want_kind or sub not in text:
        return False
    return want_names is None or names == want_names


def run(checker, source, args=(), timeout=10):
    start = time.monotonic()
    try:
        r = subprocess.run([str(checker), str(source), *args], capture_output=True,
                           text=True, timeout=timeout)
        return {"returncode": r.returncode, "stdout": r.stdout, "stderr": r.stderr,
                "seconds": time.monotonic()-start,
                "accepted": r.returncode == 0 and r.stdout.rstrip().endswith("OK")}
    except subprocess.TimeoutExpired:
        return {"accepted": False, "timeout": True, "seconds": time.monotonic()-start}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--checker", type=Path)
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--jobs", type=int, default=min(8, os.cpu_count() or 4))
    # each case is tiny: a timeout means a hang, but loading the grammar takes a
    # moment, more when many checkers start at once
    ap.add_argument("--timeout", type=float, default=10)
    args = ap.parse_args()
    checker = args.checker or Path(subprocess.check_output(
        ["cabal", "list-bin", "exe:seg"], cwd=ROOT, text=True).strip())
    args.out.mkdir(parents=True, exist_ok=True)
    result = []
    with tempfile.TemporaryDirectory(prefix="unit-audit-") as temp:
        def one(item):
            idx, (name, expected, text, why) = item
            p = Path(temp)/f"case{idx}.seg"
            p.write_text(text)
            r = run(checker, p, timeout=args.timeout)
            r.update(name=name, expected=expected, source=text)
            # an expected rejection must also be for the intended reason
            r["match"] = (r["accepted"] == expected and not r.get("timeout")
                          and (expected or reason_ok(r, why)))
            if not r["match"] and not expected and not r["accepted"]:
                r["wrong_reason"] = True
            return idx, r
        with concurrent.futures.ThreadPoolExecutor(args.jobs) as ex:
            for idx, r in ex.map(one, enumerate(cases())):
                if not r["match"]:
                    repro = args.out/f"case{idx}.seg"
                    repro.write_text(r["source"])
                    what = "rejected for another reason" if r.get("wrong_reason") else f"expected {r['expected']}"
                    print(f"MISMATCH {r['name']}: {what}; {repro}", flush=True)
                result.append(r)
    report = {"checker": str(checker),
              "checker_sha256": hashlib.sha256(checker.read_bytes()).hexdigest(),
              "source_sha256": {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
                                for p in [*ROOT.glob("src/*.hs"), *ROOT.glob("app/*.hs")]},
              "cases": result}
    (args.out/"results.json").write_text(json.dumps(report, indent=2))
    print(f"{len(result)} cases; {sum(not r['match'] for r in result)} mismatches")
    raise SystemExit(1 if any(not r["match"] for r in result) else 0)


if __name__ == "__main__":
    main()
