*Posted on [coquand/unit#2](https://github.com/coquand/unit/issues/2#issuecomment-7408958962).*

**Update: fixes for items 3 and 4, and a note on item 2.**

Since this issue was opened, items 3 and 4 are fixed in the Lean port, and
the Lean port has decided how to treat item 2. The Haskell below is a
translation of the Lean fixes and has not been compiled.

### Item 3 (J motive written as a one-binder lambda)

A one-binder lambda is checked by binding `z : A` and inferring the type of
its body. That type must be `(q : Id A x z) -> U _`, exactly as in the
general branch. In `checkMotive`, after the `Lam z (Lam q body)` case:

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

The motive of J must also be filled under the same binder. In the filling of
`IdJ`, around line 2609:

```haskell
          Lam z body -> do
            let (cx1, _) = extVar cx z va
            fmap (Lam z . fst) (fillI cx1 body)
```

With this fix:

- `\ z -> D z` is accepted.
- A one-binder lambda over the wrong paths is rejected with "the motive has
  the wrong second domain".
- `\ y -> P y`, where `P y` is a type, is rejected with "the motive takes
  two arguments".

### Item 4 (derived members and eta at a refined record variable)

A variable's projections and its derived members now use the fields its
type fixes. This is what checking already does for types
(`selfEnvFixed md fs fs`):

```haskell
vproj w@(VVar _ md fs) l
  | isDerived md l       = memberAt md fs w l
  | otherwise            = maybe (VProj w l) id (lookup l fs)   -- was: VProj w l

selfEnv md heads t = selfEnvFixed md heads heads t              -- was: .. [] t
```

For an element `new R[..]`, `selfEnv` is given only the record's heads.
Those are bound as heads anyway, so that case does not change.

With this fix, `b`, `c` and `e` from the issue are accepted. At
`Box[A := N, value := suc zero]`, `q.get` is still not `zero`.

### Item 2 (a join on the right of a constraint)

The Lean port keeps the semilattice semantics and leaves the solver
unchanged. The solver stays polynomial, and rejecting a program that relies
on ℕ-specific reasoning about levels is never unsound.

The suggestion is to document this in the user-facing documentation, not
only in the header of `Level.hs`. Two points need stating:

- levels are terms of a semilattice, not natural numbers;
- a join on the right of a constraint is not used disjunctively.

### Validation

With all three fixes (items 1, 3 and 4) in the Lean port:

- the regression tests, the failing examples, the 348-case audit and the
  229 adversarial tests pass;
- the property tests report no violations;
- all 350 developments in the repository give the same results as before
  (1,196,857 declarations, 0 failed).

The regression tests in the Lean port are:

- `tests/adversarial/identity/J-motive-eta.seg` (item 3);
- `tests/adversarial/modules/refined-derived-member.seg` (item 4);
- `tests/adversarial/universes/join-hypothesis-semilattice.seg` (item 2).
