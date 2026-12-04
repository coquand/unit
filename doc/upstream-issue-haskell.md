# Haskell checker: `quote` writes `new R[]` for records without parameters (bug, with fix); two completeness gaps (with fixes) and a level-semantics question

**Filed upstream as [coquand/unit#2](https://github.com/coquand/unit/issues/2).** This file is the text of that issue.

The Lean port of the checker found these while testing. Its new property
tests (`segprop`) and adversarial suite (`tests/adversarial/`) were run
against the Lean implementation, which follows `src/Seg.hs` and
`src/Level.hs` closely. Each item below cites the Haskell code.

**Severity.** Each item makes the checker reject a valid program. No
invalid program is accepted, so there is no soundness issue: none of the
229 adversarial tests, attempted proofs of `Empty` included, was accepted
by either the Lean checker or the inspected Haskell logic.

**What was verified where.** No GHC toolchain was available, so nothing
here was run on the Haskell binary.

- Item 1 was reproduced with the Lean checker. The cited Haskell line is
  identical.
- Items 2 and 3 were reproduced with the Lean checker. The cited Haskell
  code makes the same decision.
- Item 4 was reproduced with the Lean checker only. It is expected to apply
  to the Haskell checker as well, since the code paths correspond.

---

## 1. Bug: read-back produces `new R[]`, which the checker rejects (fix included)

**Where.** `src/Seg.hs`, in `quoteWith`, the `VInst` case (around line 3278
before the fix):

```haskell
  VInst m r -> case [ x | (w, x) <- scEtas sc, eqVal w v0 ] of
    (x : _) -> Just (Var x)
    [] -> do
      me <- segPath (modId m) (modEnv m)
      as <- mapM (qArg . lookupDyn r) (paramNames (modUnits m))
      Just (New (MApp me as))
```

**Why it is wrong.** For a record without parameters, `as` is empty, so the
read-back is `new R[]`. Checking `MApp me []` then fails with "the module R
takes no arguments". The source form, and the form the checker accepts, is
`new R`.

**Effect.** Hidden arguments are filled through `quote`. So filling a
hidden argument whose solution is an element of a parameterless record
fails, and a correct program is rejected.

**Reproduction:**

```
data N = zero | suc (n : N) ;
record One { } ;
f {x : One} (p : Id One x x) : One = x ;
use : One = f (refl (new One)) ;               -- FAILED: the module One takes no arguments
direct : One = f {new One} (refl (new One)) ;  -- accepted
```

`use` and `direct` should both be accepted. `examples/recordeta.seg` (the
declaration `oneNew`) also shows it, as a read-back whose type does not
check: `(h : One) -> Id One h (new One[])`.

**Fix.** This one-line change was made in both implementations:

```haskell
      -- a record without parameters is  new R , not  new R[]  (which is rejected)
      Just (New (if null as then me else MApp me as))
```

The Lean fix is the same change in `Unit/Quote.lean`. With it:

- the reproduction is accepted;
- all regression tests, failing examples, the 348-case audit and the 226
  adversarial tests pass;
- the property tests report no violations;
- every development in the repository gives the same results as before
  (350 developments, 1,196,857 declarations, 0 failed).

The Haskell change has not been compiled.

---

## 2. Completeness: the level solver does not use joins on the right of a constraint

**Where.** `src/Level.hs`: `leClauses`, `cstrClauses`, `leastModel` and
`leq`.

```haskell
leClauses l m = [ (latoms m, b) | b <- latoms l ]   -- l <= m  as  atoms(m) -> b
```

**Example:**

```
level x y ;
module M { constraint x+ <= x \/ y ; ok : U y = U x ; } ;   -- M.ok is rejected
```

**In natural-number levels.** `x+1 <= max(x, y)` forces the maximum to be
`y`, so `x+1 <= y`, and `U x : U y` holds in every natural-number model of
the constraint. The same is true in products of chains.

**What the solver does.** To decide `x+1 <= y` it starts forward reasoning
from `{y}`. The clause `{x, y} -> x+1` never fires, because `x` is not
derived. So the inference is missed.

**Is this a bug?** It depends on the intended semantics. The header of
`Level.hs` states that levels are terms of a *join-semilattice with an
inflationary endomorphism*, and that the uniform word problem is decided as
in Bezem–Coquand (TCS 913, 2022). In that semantics, `x+ <= x \/ y` does not
entail `x+ <= y`: a join need not be one of its arguments. So the solver is
complete for its stated semantics. It is incomplete only for natural-number
levels, which is where the countermodels a user writes naturally live.

**Decision in the Lean port: keep the semilattice semantics.** The solver
is not changed. It stays polynomial, and rejecting a program that relies on
ℕ-specific reasoning about levels is never unsound. Handling ℕ would need
case analysis on each hypothesis `l <= a1 \/ .. \/ an` (consider each
`l <= ai`), which is exponential in general.

**Suggestion for the maintainers.** Document the behaviour. State in the
user-facing documentation, not only in the header of `Level.hs`, that
levels are terms of a semilattice rather than natural numbers, and that a
join on the right of a constraint is not used disjunctively. The Lean port
pins this with `tests/adversarial/universes/join-hypothesis-semilattice.seg`:
under `x+ <= x \/ y` it rejects `U x : U y` and accepts `U x : U (x \/ y)`.

---

## 3. Completeness: a J motive that is not a two-argument lambda is not eta-expanded

**Where.** `src/Seg.hs`, `checkMotive` (around line 1813):

```haskell
checkMotive cx c va vx = case c of
  Lam z (Lam q body) -> ...           -- checked against the expected binders
  _ -> do
    t <- inferD cx c                  -- otherwise its type must be inferred
    ...
```

**Example:**

```
level l ;
t (A : U l) (x : A) (D : (y : A) -> Id A x y -> U l) (d : D x (refl x))
  (y : A) (p : Id A x y) : D y p = idJ A x (\ z -> D z) d y p ;
-- rejected: cannot infer a type for  \ z -> D z
```

**Why it is wrong.** `\ z -> D z` is eta-equal to the valid motive `D`,
which is accepted. A lambda with one binder falls into the inference
branch, and an unannotated lambda has no inferable type.

**Fix (in the Lean port; the Haskell below is a translation and has not
been compiled).** A one-binder lambda is checked by binding `z : A` and
inferring the type of its body. That type must be `(q : Id A x z) -> U _`,
exactly as in the general branch. The motive of J is also filled under the
same binder. In `checkMotive`, after the `Lam z (Lam q body)` case:

```haskell
  Lam z body -> do
    let (cx1, vz) = extVar cx z va
    t <- inferD cx1 body
    case force cx1 t of
      VPi a2 g -> do
        if conv (cc cx1) a2 (VId va vx vz) then ok
          else failWith "J: the motive has the wrong second domain"
        let (cx2, vq) = extVar cx1 "$q" a2
        case force cx2 (capp g vq) of
          VU _ -> ok
          _    -> failWith "J: the motive does not land in a universe"
      _ -> failWith "J: the motive takes two arguments"
```

In the filling of `IdJ`, around line 2609:

```haskell
          Lam z body -> do
            let (cx1, _) = extVar cx z va
            fmap (Lam z . fst) (fillI cx1 body)
```

With this, `\ z -> D z` is accepted. A one-binder lambda over the wrong
paths is rejected with "the motive has the wrong second domain", and
`\ y -> P y` with `P y` a type is rejected with "the motive takes two
arguments". The Lean regression test is
`tests/adversarial/identity/J-motive-eta.seg`.

---

## 4. Completeness: derived members and eta do not see fixed fields of a refined record variable

**Where.** In `src/Seg.hs`: `vproj` (around line 518), and `memberAt` and
`selfEnvFixed` (around lines 759 and 776). Conversion is untyped.

**Example.** Take `record Box (A : U l) { value : A ; get : A = value ; }`.
At a variable of a refined type, these are all rejected:

```
b (q : Box[A := N, value := suc zero]) : Id N q.get q.value = refl q.value ;
c (q : Box[A := N, value := suc zero]) : Id N q.get (suc zero) = refl (suc zero) ;
e (q : Box[A := N, value := suc zero]) :
    Id (Box[A := N, value := suc zero]) q (new Box[N, suc zero]) = refl q ;
```

At the unrefined type, `g (q : Box[N]) : Id N q.get q.value = refl q.value`
is accepted.

**Why it happens.**

- `q.value` is elaborated to `suc zero`, using the fixed field in the type.
- The derived member `q.get` unfolds in the self environment to the neutral
  projection of `q`.
- Conversion is untyped, so it never relates the neutral projection to the
  fixed value.

For the same reason, eta for `q` at the refined type does not identify
`q.value` with `suc zero`.

**Fix (in the Lean port; the Haskell below is a translation and has not
been compiled).** A variable's projections and its derived members now use
the fields its type fixes, as checking already does for types
(`selfEnvFixed md fs fs`):

```haskell
vproj w@(VVar _ md fs) l
  | isDerived md l       = memberAt md fs w l
  | otherwise            = maybe (VProj w l) id (lookup l fs)   -- was: VProj w l

selfEnv md heads t = selfEnvFixed md heads heads t              -- was: .. [] t
```

For an element `new R[..]`, `selfEnv` is given only the record's heads,
and those are bound as heads anyway, so that case does not change. With
this, `b`, `c` and `e` above are accepted, and `q.get` at
`Box[A := N, value := suc zero]` is still not `zero`. The Lean regression
test is `tests/adversarial/modules/refined-derived-member.seg`.

---

## Related observations (not bugs; worth documenting)

- **A failed declaration stays in scope at its stated type.** The file
  fails (exit 1), but the verdicts on later declarations say nothing about
  soundness on their own. Example: after `data V : U l` fails, the rest of
  Russell's paradox through `V` is accepted. Tools that check selectively
  should require the whole file to pass.
- **Duplicate names from two `open`s are resolved silently.** The first
  `open` wins, and a module's own member wins over an opened one. The types
  stay consistent.
- **`opaque` on a record field or a module parameter is accepted and has no
  effect.** An error might be clearer.
- **The message "(no constant unfolded)"** also appears after members were
  unfolded.

## Status in the Lean port

- **Fixed:** items 1, 3 and 4. With the fixes, every development in the
  repository gives the same results as before, and all the test suites
  pass.
- **Kept by decision:** item 2. Levels keep the semilattice semantics,
  and a test pins the behaviour; only documentation is suggested.

## References in the Lean port

- **Fixes:**
  - item 1: `Unit/Quote.lean` (`quoteWith`, the `.inst` case);
  - item 3: `Unit/Check.lean` (`checkMotive`) and `Unit/Fill.lean` (J);
  - item 4: `Unit/Eval.lean` (`vproj`, `selfEnv`).
- **Regression tests:** `tests/adversarial/interaction/hidden-new-no-params.seg`,
  `tests/adversarial/identity/J-motive-eta.seg` and
  `tests/adversarial/modules/refined-derived-member.seg`; for item 2 (the
  kept semantics), `tests/adversarial/universes/join-hypothesis-semilattice.seg`.
- **Findings and method:** `tests/adversarial/README.md`.
- **Property tests:** `PropTest.lean`, `Unit/Props.lean`, `tests/props/run.sh`.
