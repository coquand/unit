# Typed abstraction: a large segment type with an untyped `\ x -> ..` in its arguments is rejected (sag/etale-gabber, sag/twisted)

**Filed upstream as [coquand/unit#3](https://github.com/coquand/unit/issues/3).** This file is the text of that issue.

Since b7c08188 ("Checker: abstraction is typed"), an untyped abstraction
inside the arguments of a **large** segment type makes the type fail with
"has a large free parameter: it is not in a universe". The same type with
the domain written, or without an abstraction, is accepted. This makes the
checker reject a valid program; it accepts nothing invalid.

Found by the Lean port of the checker, which follows `src/Seg.hs` here. No
GHC toolchain was available, so the Haskell behaviour is inferred from
reading the code (the paths are the same); the Lean checker reproduces it
and the fix below is tested there.

## Reproducer

`SC.seg`:

```
level l j ;
module Over (I : U l) (G : I -> U l) { record Ops {
  close : (A : U j) -> U (l \/ j) ;
  elim : [k] (A : U j) (Q : U k) -> (A -> Q) -> close A -> Q ;
 } ; } ;
```

`repro.seg`:

```
import SC ;
level m ;
module A (I : U m) (G : I -> U m) (sh : SC[m,m].Over[I, G].Ops) { } ;
module B (I : U m) (sh : SC[m,m].Over[I, \ x -> I].Ops) { } ;
module C (I : U m) (sh : SC[m,m].Over[I, \ (x : I) -> I].Ops) { } ;
```

`A` and `C` are accepted; `B` fails:

```
FAILED: B.sh
  in the type of sh:
  the segment SC[..].Over[..].Ops has a large free parameter: it is not in a universe
```

`Ops` is large because of the level-polymorphic field `elim`, so it is not
in a universe, but it is a type: `checkType` accepts it (`SegT m fs -> do _
<- checkSegT cx m fs; ok`).

## Where it hits

In `sag/etale-gabber` and `sag/twisted`, four declarations each, all of the
form `(shJ : SheafClosure[l,l].Over[J, \ j -> ..].Ops)` (e.g.
`EtaleGabber.seg` lines 32 and 99, `EtaleTreeClosure.seg` line 57). These
files were last changed before b7c08188.

## Cause

The domain of `\ x -> ..` is now a hole, so the type has a hole and goes
through the filling pass. `fillT` has no case for `SegT`, so it falls
through to `fmap fst (fillI cx e)`; `fillI`'s `SegT` case fills the module
and the arguments and then calls `retype`, which infers the type of the
segment, and `infer` of a large `SegT` fails. Without holes, `fillT` returns
the type unchanged and `checkType` accepts it.

## Suggested fix

Give `fillT` the `SegT` case of `fillI` without `retype`, as `checkType`
does:

```haskell
      SegT m fs -> do m' <- fillM cx m
                      md <- checkModHead cx m'
                      fs' <- fillInst cx (modEnv md) (modUnits md) [ (Just x, a) | (x, a) <- fs ]
                      Right (SegT m' [ (x, a) | (Just x, a) <- fs' ])
```

Where a segment must be in a universe it is still checked there: with this
change `f (I : U m) : U (m+) = SC[m,m].Over[I, \ x -> I].Ops` is still
rejected with the same message.

In the Lean port (`Unit/Fill.lean`, `fillT`) this fix makes `repro.seg`
check, `sag/etale-gabber` (19414 declarations) and `sag/twisted` (19534)
check with 0 failures, and leaves the regression output equal to
`tests.expected`. All 148 `sag/*/All.seg` developments then check with the
Lean checker.
