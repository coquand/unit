# sag/serre-arith: the arithmetic of the Stages induction (sag/serre)

Upstream: olympichek/cubical-serre, src/Primes, src/Residues, src/PolynomialRoots,
and the arithmetic part of src/Stages.  No truncation: every existence statement is a
Sigma type, found by explicit bounded search (Search.Bounded).  No new axioms; the
Theory parameters are those of sag/pi3-s2-postnikov (only fe is used, through Logic).
No ring solver: ring identities are calc chains.

Check: `./segc sag/serre-arith all` (21 modules, 608 declarations, < 0.1 s).

## Files (all `level l`)

| file | contents |
|---|---|
| NatOrder | `Lt n k = Le (suc n) k` (NatArith.Le), `le-zero`, `le-suc`, `le-pred`, `lt-suc`, `le-suc-split`, `lt-suc-split`, `lt-weak`, `not-lt-zero`, `lt-or-le`, `lt-le-trans` |
| NatMul | `mul` (same definition as sag/serre Powers.mul), its laws, `pow1 q m = q^(m+1)` (same definition as Degree.e), `gap`, `Div`, `div-trans`, `div-le` |
| Search | `dec-and`; `Bounded[P, dec]`: `Below`, `Least`, `search N : Least N + Below N`, `least` |
| Residues | `Mod[n]` (modulus p = n+1): `Res`, `rep`, `res-eq`, `zeroR`, `next`, `reduce`, `quot`, `division`, `section`, `sec`, `reduce-p`, `add`, `mulR`, `one`, `neg`, `reduce-add`, `reduce-mul`, `ring : Ring.CRing`, `L = RL[ring]`, `res-set`, `ab : Torsor.Ab`, `res-dec`, `div-reduce` |
| Primes | `IsPrime`, `dec-div`, `prime-factor`, `fact`, `div-fact`, `prime-not-div-next`, `primeAbove` |
| PrimeField | `zero-not-one`; `Field[n, prime]`: `zero-one`, `nzd`, `cancel` |
| PolynomialRoots | `Roots[A, nontriv, dec, nzd]` (any CRing): `Monic`, `eval`, `quotient`, `divide`, `find-nonroot`, `rpow`, `power-differs`; `Witness[n, prime]`: `reduce-power`, `powerWitness` |
| StagesArith | `Stages[n, prime]`: `gap-nonzero`, `step`, `scale-nonzero` |

## Main statements (checked)

Write `M = Residues[l].Mod[n]` (residues modulo p = n+1).

- `Primes.IsPrime p = Lt 1 p * ((d : Nat) -> Lt 1 d -> Lt d p -> Not (Div d p))`,
  `Div d n = (k : Nat) * Id Nat (mul k d) n`.
- `Primes.primeAbove (N : Nat) : (p : Nat) * Lt N p * IsPrime p`  (a prime factor of N!+1).
- `M.reduce-add a b : Id M.Res (M.reduce (plus a b)) (M.add (M.reduce a) (M.reduce b))`,
  `M.reduce-mul a b : Id M.Res (M.reduce (mul a b)) (M.mulR (M.reduce a) (M.reduce b))`,
  `M.reduce-p : Id M.Res (M.reduce p) M.zeroR`, `M.ring : Ring.CRing`, `M.ab : Torsor.Ab`,
  `M.res-dec x y : Dec (Id M.Res x y)`.
- `PrimeField.Field[n, prime]` (prime : IsPrime (suc n)):
  `zero-one : Not (Id M.Res M.zeroR M.one)`;
  `nzd x y : Not (x = 0) -> Not (y = 0) -> Not (mulR x y = 0)`;
  `cancel x (nx : Not (x = 0)) y : mulR y x = 0 -> y = 0`  (upstream UnitsAreNotZeroDivisors).
- `PolynomialRoots.Witness[n, prime].powerWitness (m : Nat) (below : Lt (suc (suc m)) (suc n))
   : (q : Nat) * Not (Id M.Res (M.reduce q) (M.reduce (pow1 q (suc m))))`
  (d = m+2 < p; q^d = pow1 q (suc m)).
- `NatMul.gap (q m : Nat) : Le q (pow1 q m)`, i.e. `(k : Nat) * Id Nat (plus k q) (pow1 q m)`.
- `StagesArith.Stages[n, prime]`:
  `gap-nonzero q k d (g : plus k q = d) (diff : Not (reduce q = reduce d)) : Not (reduce k = 0)`;
  `step m below : (q : Nat) * (k : Nat) * Id Nat (plus k q) (pow1 q (suc m)) * Not (reduce k = zeroR)`;
  `scale-nonzero k x : Not (k = 0) -> Not (x = 0) -> Not (mulR k x = 0)`.

## Design choices

- Residues are `(r : Nat) * Lt r p`, not Fin.  `reduce` is iterated cyclic successor
  (`next` splits on the witness a of `a + (r+1) = p`); hence `reduce (x+1) = next (reduce x)`
  by definition, and `reduce (a+b) = next^a (reduce b)` by induction.  This gives
  `reduce-add`/`reduce-mul` without a division algorithm; the quotient `quot` and
  `division` (q p + r = x) are used only for the field argument.
- The field property is "no zero divisors" (what Stages uses), proved by the least
  c >= 1 with c y = 0 mod p: it divides p.  No Bezout, no inverses.
- The root bound is for any `Ring.CRing` with 0 /= 1, decidable equality to 0 and no
  zero divisors; points are a function `Nat -> R`, injective on 0..d.

## For sag/serre

Symlink NatOrder NatMul Search Residues Primes PrimeField PolynomialRoots StagesArith
(their other imports are already in sag/serre).  One name per notion: Powers.mul and
Degree.e have the same definitions as NatMul.mul and NatMul.pow1, so they should be
replaced by these (then `Degree.e n = pow1 q n` by definition).

Not done: the Int reduction (Stages in loop form does not use Int); inverses in F_p.
