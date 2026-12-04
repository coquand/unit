# Adversarial tests

These are hand-written tests of the soundness of the checker and of its
individual typing rules. Each negative test states precisely what must be
rejected and why. The format is described in the docstring of `run.py`.

    python3 tests/adversarial/run.py                 # all tests
    python3 tests/adversarial/run.py identity/       # one family

## Method

A negative test has three parts.

1. **Preliminaries.** A valid development of everything the test needs.
2. **A near miss that is accepted.** The *control* is the file with its
   `--@bad` lines removed and its `--@good` lines substituted. It must be
   accepted in full. Some tests also use `--! accept NAME` lines, which name
   declarations that must be checked and accepted.
3. **An invalid step.** It must be rejected at a named declaration, with a
   message that contains the expected text (`--! reject NAME: TEXT`), or by
   resolution (`--! scope-error: TEXT`). No other declaration may fail.

These outcomes are failures in every run:

- a timeout;
- an `INTERNAL ERROR`;
- an `OVERRUN`;
- a `PARSE ERROR` or `SCOPE ERROR` that the file does not expect.

So a test that rejects for the wrong reason fails, and so does a test that is
simply broken.

The `#fails { .. }` directive is weaker: it succeeds if *any* declaration in
its block fails. `tests/audit/run.py` now also checks the reason for each of
its expected rejections. Its README describes the cases this exposed.

## Coverage

| Directory | Tests | Negative | Subject |
|---|---:|---:|---|
| `inconsistency/` | 30 | 30 | attempted closed proofs of `Empty` |
| `foundations/` | 15 | 12 | principles absent from pure Unit |
| `substitution/` | 33 | 33 | dependent substitution, conversion, closures, eta, locks |
| `identity/` | 20 | 17 | identity types and path induction |
| `indexed/` | 33 | 31 | indexed inductive families |
| `universes/` | 30 | 30 | universe polymorphism and constraints |
| `modules/` | 49 | 49 | modules, records, refinements, instances |
| `interaction/` | 19 | 18 | combinations of these features |
| **Total** | **229** | **219** | |

What each directory covers:

- **`inconsistency/`** has one discriminator per impossible object. Each one
  derives `Empty` from the object, under a hypothesis. The objects are:
  - 0 = 1, and true = false;
  - an element of `Fin 0`, or of `Le 1 0`;
  - `Top = Empty` in `U l`, or `Top ≃ Empty`;
  - an inhabitant of `(A : U l) -> A`;
  - a path between two functions that differ at some argument.

  The same directory attempts `Empty` through:
  - self and forward reference;
  - missing branches and wrong recursive results;
  - conversion abuse;
  - `U l : U l`, and Russell's paradox for a type of sets;
  - negative data types, and duplicate record fields;
  - shadowing by `let`;
  - module parameters and level constraints.
- **`foundations/`** tests principles that pure Unit does not have:
  - axiom K, and uniqueness of identity proofs;
  - equality reflection, and definitional equality of parallel paths;
  - function extensionality by `refl`, and univalence by `refl`;
  - eta for data;
  - truncation.

  Positive controls show that transport and J compute on `refl`, and that
  the path algebra is derivable.
- **`substitution/`** tests substitution into Π and Σ types and under
  binders, capture and shadowing, and closures in different environments
  (let, where, module instances). It also covers eta, conversion under
  binders, projections of neutral terms, and locks (`opaque` and
  `transparent`), including through aliases and eta.
- **`identity/`** tests `refl` and `Id` typing, J with dependent motives (its
  arity, domains, base case, result type and endpoints), transport, sym,
  trans and ap. It also checks that paths at variables do not compute.
- **`indexed/`** covers `Fin`, `Vec`, `Le`, `Even`/`Odd`, typed expression
  trees with an evaluator, and inductive equality. For each it tests
  constructor indices, motives and recursive hypotheses at the wrong index,
  and impossible branches that must be either absent or present.
- **`universes/`** tests chains of 20 constraints, large offsets, joins and
  successors, and level equality. It also covers instantiation of
  constrained level products, constraints in nested modules (they must not
  leak), and collapsed contexts. Each negative test has a comment giving an
  explicit numerical assignment that satisfies the assumptions and falsifies
  the conclusion.
- **`modules/`** tests module parameters and the assumptions they carry,
  dependent record fields, `new`, eta and distinct instances, refinements
  `R[x := ..]`, duplicate labels, derived members, nested modules, instance
  identity, locks and constraints.
- **`interaction/`** combines features: indexed families in
  universe-polymorphic modules and records, splits in modules with several
  instances, hidden arguments with ill-typed solutions, shadowing by
  let/where/open, locks in modules, and universes of records.

## Findings (2026-12)

The findings that concern the Haskell checker are reported upstream as
[coquand/unit#2](https://github.com/coquand/unit/issues/2)
(text in `doc/upstream-issue-haskell.md`).

**Soundness.** No invalid derivation was accepted. Every invalid step was
rejected, for the intended reason.

**A bug found and fixed.** The property tests (`tests/props`) found that
read-back wrote an element of a record without parameters as `new R[]`.
The checker rejects that form, so filling a hidden argument with such an
element failed. The Haskell checker had the same bug. Both now write
`new R`, and `interaction/hidden-new-no-params.seg` is the regression test.

**Two completeness gaps, now fixed.**

- **A J motive written as a one-argument lambda.** `\ z -> D z` used to be
  rejected ("cannot infer a type"), although it is eta-equal to the valid
  motive `D`. `checkMotive` and the filling of J now check a one-binder
  lambda by binding `z` and inferring a family over the paths. The
  regression test is `identity/J-motive-eta.seg`.
- **Derived members and eta at a refined record variable.** For
  `q : Box[A := N, value := suc zero]`, the projection `q.get` (with
  `get = value`) used to differ from `q.value`. A variable's projections
  and its derived members now use the fields its type fixes (`vproj`,
  `selfEnv`). The regression test is `modules/refined-derived-member.seg`.

**Levels are semilattice terms, not natural numbers (decided 2026-12).**

- **A join on the right of a constraint.** The level solver encodes
  constraints as Horn clauses. It draws no conclusion from a join on the
  right of a constraint. So `constraint x+ <= x \/ y` does not give
  `U x : U y`, although `x+1 <= max(x, y)` forces `x+1 <= y` in ℕ. The
  solver decides the word problem for join-semilattices with an
  inflationary endomorphism (Bezem–Coquand), as `Level.hs` documents. In
  that semantics the inference does not hold, so the solver is complete for
  it. The Haskell solver works the same way.
- **The decision.** These semantics are kept: the solver stays polynomial
  and needs no case analysis on joins. A program that relies on ℕ-specific
  reasoning about levels is rejected, which is never unsound.
  `universes/join-hypothesis-semilattice.seg` pins the behaviour: it
  rejects `U x : U y` and accepts `U x : U (x \/ y)` under the constraint.

**Behaviours to keep in mind.**

- **A failed declaration is still used** by later declarations, at its stated
  type. The file as a whole fails (exit 1), but the per-declaration verdicts
  after a failure say nothing about soundness. `inconsistency/russell-sets.seg`
  shows this: once `data V : U l` fails, the rest of Russell's paradox is
  accepted. Final validation must require the whole file to pass.
- **Names that two `open`s both provide** are resolved silently. The first
  `open` wins, and a module's own member wins over an opened one. The types
  stay consistent (`interaction/open-two-instances.seg`).
- **`opaque` on a record field or a module parameter is accepted and has no
  effect.**
- **Some messages are imprecise.** They show "(no constant unfolded)" where
  members were unfolded, and records declared in modules print without their
  instance arguments.
