# resultant-delta/: [QT] X.1.1 ii (the normalised omega_res at delta), XI.2.1 at d = delta, VIII.7.2 i, XI.2.2 i/iii at delta

Reference [QT]: C. Quitté, C. Tête, *Une approche combinatoire pour le
fondement du résultant multivarié* (arXiv:2308.12232); line numbers are
those of the pdftotext file m.txt.  X.1.1 ii at 21651 (proof 21705-21735),
VIII.7.3 at 20202, XI.2.1 at 26317, XI.2.2 at 26371, XI.1.1 (second proof,
case d = delta) at 26252.

Check: `cd unit && timeout 55 ./segc sag/resultant-delta all`
(284 modules, 0 failed, 11.2 s from a stopped server; the owned modules
take 0.06 s (`VectorSpec`), 0.17 s (`OmegaNormal`), 0.11 s (`AddColumn`),
0.02 s (`BPrime`); the copied `CriticalForms` 0.10 s;
second round: `PureCramer` 0.15 s, `ResRegular` 0.11 s, `TowerMap` 0.05 s,
`StdBezout` 0.06 s, `PhiRes` 0.15 s).

Assumptions: the Theory parameters of `All.seg` (function extensionality
`fe`, univalence for propositions `propUA`, replacement `images`,
`surjections`), the same as the linked directories.  No new axioms, no
univalence.  k is any commutative ring whose carrier is a set; no other
hypothesis.

Files.  Library files are relative links (read-only) to the files of
`../resultant-main` (hence resultant-degree, -saturation, -bezout,
-dominant, -regular, -strand, -standard, -graded, macrae, wiebe, cffr) and
its three owned files, to `../resultant-normal` (`HomBase`, `CayleySpec`,
`Specialise`, `Normal`, `StdRegular`, `Normalised`), to `../resultant-bezout`
(`Resultant`), to `../resultant-critical` (`SquareRows`, `CriticalMinors`).
resultant-generic's `Generic.seg` is linked twice: as `GenericCoprime.seg`
(the name resultant-main uses) and as `GenericP.seg` (the name
resultant-normal uses); `Generic.seg` is resultant-regular's (the generic
system), as in both.  **`CriticalForms.seg` is a copy** of
`../resultant-critical/CriticalForms.seg` with one line changed
(`GenericSystem` uses `GenericP[l].Over[K]` for `Generic[l].Over[K]`): the
original refers to resultant-generic's ring as `Generic`, which here is
resultant-regular's generic system, and a file-module takes the name of its
link, so the original cannot be linked next to `Specialise`.
Owned files: `VectorSpec`, `OmegaNormal`, `AddColumn`, `BPrime` (and the
copy `CriticalForms`); second round: `PureCramer`, `ResRegular`,
`TowerMap`, `StdBezout`, `PhiRes`.

## Route (measured before coding)

Target 1 is the vector analogue of resultant-normal's X.1.1 i
(`CayleySpec.Det`/`DetSpec` + `Normal.Main`), at d = delta, with the
standard side given by resultant-critical's IV.2.1 iv over k[p]
(`CriticalForms.GenericSystem`: omega_std = p^(dh-1) (X^(D-1))* is a strong
gcd of the pure forms of S_delta(p X^D)).

1. Generic strand at delta: `StrandResAt.Main[.., delta]` with P_gen regular
   (II.1.4, `Generic.Over.generic` through `Bridge.regseq`); the chain of
   Cor. 8.5 and `CayleySpec.pack` at its last two maps give a Final for
   S_delta whose h_c also cover the minors of the previous map.
2. `VectorSpec.Over.Det`: the form w = form(gamma) of that Final is a strong
   gcd of the pure forms of S_delta (IX.5.1, c = 1; CayleyVector.Vector.Res
   for a given Final), zero on Im S_delta (`CayleyVector.Kernel`).
3. phi of the generic strand is the strand of p X^D (`Specialise`'s
   `diff-std`, at degree delta: `OmegaNormal.Setup.G-map`); the strand of
   p X^D is a resolution over k[p] (`StdRegular.regseq`), so the minors of
   its penultimate map have Gr >= 2 (`OmegaNormal.gmL`) and IX.3.1
   (`CayleySpec.Spec.Depth`) gives Gr(phi(h)) >= 2.
4. `VectorSpec.Spec.pure-map`: phi(det(B_c, v)) = det(phi B_c, phi v).
5. `VectorSpec.Spec.Normalise` (abstract: any ring map with a section):
   e = phi(w(X^(D-1))) and r = p^(dh-1) are both strong gcds of the scalars
   det(S_c(p X^D), X^(D-1)), so e = r u with u a unit (I.5.7); then
   phi(w(v)) = u omega_std(phi v) for every v, and omega_res =
   iota(u^-1) w satisfies phi(omega_res(v)) = omega_std(phi v).  Unicity by
   CayleyVector.Unique.

Target 2: [QT] XI.2.1 defines Res as the normalised generator omega_res(nabla)
of R(B'_delta) and asserts R(B'_delta) = (omega_res(nabla)) by VIII.7.3
(m.txt 21734-21735).  Checked: VIII.7.3 for a presentation S with
D_(s+1)(S) = 0 and an added column v (`AddColumn`: the (s+1)-minors of
(S | v) generate the ideal of the det(S_c, v), by a three-case induction on
the columns, then StrongGcd.Transfer), in the form "MacRae of rank 0 iff
w(v) regular, and then R = (w(v))"; instantiated at B'_delta with v the
coordinates of the Bezoutian (`BPrime`).  The regularity of
omega_res(nabla) (the book: nabla torsion-free in B_delta, II.4.1 i, and
VIII.7.2 i, whose proof uses that the pure forms are Cramer forms) and the
comparison with R_(delta+1) (XI.1.1 at d = delta: needs XI.1.3 in degree
delta + 1, i.e. resultant-dominant's XI13 for the pair (delta, delta + 1),
which is stated there only for d >= delta + 1) were measured as out of
reach for this round (see Gaps).

## Route, second round (measured before coding)

Target 1, Res regular ([QT] VIII.7.2 i, m.txt 20186-20190).  The book's
argument needs each pure form mu_c = det(S_c, -) to be a Cramer form:
mu_c(v) y - mu_c(y) v in Im S_c.  The library's Cramer rules
(`Vasconcelos.Cramer`, coefficients adj(B^t)^t y) do not name the
coefficient of the last column, and identifying it needs the cofactor
symmetry det(B^t[k <- e_i]) = det(B[i <- e_k]).  Instead `PureCramer`
proves Cramer's rule with named coefficients, det(w) y = sum_k
det(w[k <- y]) w_k, in the exterior algebra: gen(y) c_v(w_1 .. w_m) =
sum_k vdot(v, w_k) w_1 .. y .. w_m by induction on m (contraction is a
graded derivation: `ExteriorVectorContraction.contract-right`,
`right-commute`), and gen(y) w_1 .. w_n = 0 (degree n + 1) with `mixed`;
then the top coefficient, at v the k-th basis covector.  The last
coefficient is mu_c(y) by definition of `CayleyVector.pure` (repl-last).
`ResRegular` is then the book's proof: b Res = 0 gives S_delta(b C) +
b mu_c(y) nabla = b mu_c(nabla) y = 0 (mu_c(nabla) = h_c Res); II.4.1 i in
coordinates (`Resultant.Over.Modified.u-zero`) gives b mu_c(y) = 0, so
h_c (omega_res(y) b) = 0 for all c, Gr(h) >= 2 gives omega_res(y) b = 0,
and omega_res is torsion-free: b = 0.

Target 2, phi(nabla)_(X^(D-1)) = p_1 .. p_n.  The Bezout matrix V of
`Bezout.Over.Format` is built from the coefficient list of P only, so it
commutes with the coefficientwise extension Phi : k[a][X] -> k[p][X] of
phi (`TowerMap`: Phi is `TowerEval.eval` at phi with X_k |-> X_k;
Phi(c X^a) = phi(c) X^a by a two-tower variant of `TowerEval.mono-agree`;
then sums, Kronecker matrix, det by `Naturality.det-nat`).  For p X^D
(`StdBezout`) the pivot of X_j^(d_j) is (j, X_j^(c_j)), the coefficient
list is p_j [g = X_j^(d_j)], `Kronecker.delta-mon` (over A[X]) collapses
the sum: V_ij = [i = j] p_j X_j^(c_j), V is diagonal
(`Triangular.lower-det`) and nabla(p X^D) = p_1 .. p_n X^(D-1).  The
coordinate at the mouton noir is then read off nabla = sum_j kappa_j
X^(row j) (`Resultant.nabla-iota`, `Bridge.kappa-iota`,
`CriticalMinors.row-y0`) (`PhiRes`).

Target 3, XI.2.2 (omega_res(nabla) = R_(delta+1)), measured and not
started (see Gaps).

## Statements checked

Setting: the generic system of n = T + 1 forms of degrees c_i + 1 over any
commutative ring k (`Generic.Over[K,setK,suc T,i |-> suc (c i)]`), A = k[a],
k[p] = k[p_1..p_n], phi : k[a] -> k[p] the specialisation to p X^D, iota
its section (`Specialise.Over`), delta = sum c_i, q = dim A[X]_delta,
s_delta = q - 1, S_delta = `ATR.RV.G 1` = `Strand...sylvester delta`,
X^(D-1) = the vector E (the mouton noir, at the row `CriticalMinors.y0`),
omega_std(v) = p^(dh-1) v_(X^(D-1)) (`CriticalForms.Over.omega`, with
`Res` = p_1^(dh_1 - 1) .. p_n^(dh_n - 1): `nu-value`, nu_i + 1 = dh_i).
`M` = `OmegaNormal.Main[K,setK,T,c]`, `B` = `BPrime.Main[K,setK,T,c]`.

| [QT] | statement | declaration |
|---|---|---|
| **X.1.1 ii, existence** | omega_res : A[X]_delta -> A is a strong gcd (I.5.9) of the pure determinantal forms det(S_c1, .., S_cs, v) of S_delta, zero on <P>_delta = Im S_delta: a generator of R*(B_delta) | `M.omega-res`, `M.strong-gcd`, `M.kernel-sylvester` |
| **X.1.1 ii, normalisation** | phi(omega_res(v)) = omega_std(phi v) = p^(dh-1) (phi v)_(X^(D-1)) for every v; in particular phi(omega_res(X^(D-1))) = p^(dh-1) | `M.phi-omega`, `M.phi-mouton` |
| **X.1.1 ii, unicity** | a strong gcd w1 of the pure forms of S_delta with phi(w1(X^(D-1))) = p^(dh-1) is t omega_res with t a unit, phi(t) = 1 (merely: the unit is given by a truncation); and phi(w1(v)) = omega_std(phi v) | `M.Unique.result`, `M.Unique.phi-w1` |
| IX.5.1 (c = 1) for a given Final | the form of gamma is a strong gcd of the pure forms | `VectorSpec.Over.Det.strong-gcd` |
| (I.5.9) | a unit multiple of a strong gcd of forms is one | `VectorSpec.Over.UnitMul.result` |
| IX.3.1 for pure forms | f(det(B_c, v)) = det(f B_c, f v) for a ring map f | `VectorSpec.Spec.pure-map` |
| X.1.1 ii proof (abstract) | the normalisation along a ring map with a section | `VectorSpec.Spec.Normalise` (`assoc`, `value`, `phi-omega`, `Unique`) |
| (X.1.1 ii proof) | phi of the generic strand at delta is the strand of p X^D; Gr >= 2 of the minors of its penultimate map over k[p] | `OmegaNormal.Setup.G-map`, `OmegaNormal.gmL` |
| VIII.7.3 (rank-1 module presented by S, D_(s+1)(S) = 0, quotient by v) | coker (S \| v) is MacRae of rank 0 with R = (w(v)) when w(v) is regular; conversely MacRae of rank 0 forces w(v) regular | `AddColumn.Over.Col.Main.macrae`, `AddColumn.Over.Col.Converse.result` |
| (VIII.7.3 proof) | the (s+1)-minors of (S \| v) and the det(S_c, v) generate the same ideal | `AddColumn.Over.Col.minor-in`, `pure-minor` |
| **XI.2.1 (d = delta)**, last sentence of X.1.1 ii | Res = omega_res(nabla); B'_delta = A[X]_delta / <P, nabla>_delta (presented by (S_delta \| nabla)) is MacRae of rank 0 with R(B'_delta) = (Res) whenever Res is regular, and only then | `B.Res`, `B.macrae`, `B.invariant`, `B.regular` |
| (XI.2.2 iii at delta, partial) | phi(Res) = p^(dh-1) phi(nabla)_(X^(D-1)) | `B.phi-Res` |
| Cramer's rule, named coefficients | det(w) y = sum_k det(w[k <- y]) w_k for w_1, .., w_n, y in R^n, any commutative ring | `PureCramer.Over.cramer` (from `expand`, `cramer-ext`) |
| (VIII.7.2 i proof: "mu est de Cramer") | for B : R^N -> R^(q+1), c, v: det(B_c, v) y = det(B_c, y) v + B C, C explicit | `PureCramer.Over.Pure.cramer-form`, `cramer-at` (for dim = s + 1 given by an equation) |
| **VIII.7.2 i** for B'_delta (with II.4.1 i) | the generic system over any commutative ring k: Res = omega_res(nabla) is regular | **`ResRegular.Main.regular`** |
| **XI.2.1 (d = delta)**, VIII.7.3, X.1.1 ii last sentence | B'_delta is MacRae of rank 0 with R(B'_delta) = (Res), no hypothesis | **`ResRegular.Main.macrae`**, `invariant` |
| (II.2.2 along a ring map) | f : A -> B extends to Phi : A[X] -> B[X], Phi(c X^a) = f(c) X^a, and Phi(nabla(P)) = nabla(f P) | `TowerMap.Map.Phi`, `on-mono`, `on-iota`, `Format.on-V`, **`Format.on-nabla`** |
| II.2.2 for p X^D | V_ij = [i = j] p_j X_j^(c_j) and nabla(p X^D) = p_1 .. p_n X^(D-1), any ring, any p | `StdBezout.Over.V-value`, **`nabla-value`** |
| **XI.2.2 iii (delta)**, normalisation of nabla | phi(nabla(P_gen))_(X^(D-1)) = p_1 .. p_n | **`PhiRes.Main.phi-nabla-mouton`** (and `phi-nabla`: Phi(nabla_gen) = nabla(p X^D)) |
| **XI.2.2 i/iii (delta)** | phi(Res) = p^(dh-1) p_1 .. p_n = p_1^(dh_1) .. p_n^(dh_n) | **`PhiRes.Main.phi-Res`**, **`phi-Res-dh`** |

## Hypotheses remaining

* None.  `B.macrae` takes `rr : Res regular`; it is discharged by
  `ResRegular.Main.regular` (`ResRegular.Main.macrae` has no hypothesis).
  X.1.1 ii
  (`OmegaNormal.Main`) has no hypothesis besides k a commutative ring
  (P_gen regular: II.1.4; p X^D regular: StdRegular; Gr(phi(h)) >= 2:
  gmL from the resolution of K_(.,delta)(p X^D)).

## Gaps

* XI.2.2 (comparison with R_(delta+1)): omega_res(nabla) = R_(delta+1), first
  up to a unit, then exactly, is not checked.  Measured route (the book's
  first proof of XI.1.1 at d = delta, m.txt 26240-26262):
  1. the exact sequence 0 -> B'_delta --(x X_l)--> B_(delta+1) -> G_(delta+1)
     -> 0: B'_delta presented by (S_delta | nabla) (`AddColumn`), the shift
     as in `DegreeStep.Shift` (plus X_l nabla in <P>_(delta+1),
     `Bezout.Format.cramer`, II.2.4 i), injectivity from VII.1.3 ii
     (`SaturationGeneric`) and II.4.1 ii at delta (`Saturation.Over.sat-delta`:
     F in <P>^sat of degree delta is in <P> + A nabla); all ingredients
     exist, but `DegreeStep` is written for B_d, d = a + delta + 1, so its
     module form has to be redone for the presentation (S_delta | nabla);
  2. XI.1.3 for G_(delta+1) (Gr F_0(G_(delta+1)) >= 2): resultant-dominant's
     `XI13` and `GenericXI13` (374 + 213 lines) index the pair (d, d+1) by
     `DegreeStep.dd a = a + delta + 1` throughout (the mult map from
     A[X]_d, the rows of degree d + 1 = `DS.dd (suc a)`), so the
     triangular-minor argument must be copied with mult from A[X]_delta;
     the book's argument holds for d >= delta (Divisibility.no-none in
     degree delta + 1);
  3. XI.1.2 module form (`ExactSequence.Over.Theorem.result`) then gives
     R(B_(delta+1)) = (R_(delta+1)) inside R(B'_delta) = (Res) (now
     unconditional, `ResRegular.Main.macrae`): R_(delta+1) = lambda Res;
  4. lambda = 1: phi(Res) = p^dh (`PhiRes.Main.phi-Res-dh`) and
     phi(R_(delta+1)) = p^dh (resultant-normal) give phi(lambda) = 1; lambda
     in k needs Res homogeneous of total degree sum dh_i in k[a] (X.1.1 ii,
     second sentence: the vector analogue of resultant-normal's `HomCayley`
     for the Cayley form of the strand at delta, then Res = omega_res(nabla)
     with nabla linear in each coefficient row) and R_(delta+1) homogeneous
     of the same degree (resultant-normal `HomGraded`), then lambda is
     homogeneous of degree 0 (Res regular), i.e. in k.
  Estimated as a round of its own (step 2 is the bulk).
* Homogeneity of omega_res(X^alpha) in P_i of weight dh_i - 1 (X.1.1 ii,
  second sentence) and of Res of weight dh_i: not formalised (as for
  X.1.1 i in resultant-normal; no multigrading of k[a]).  Unicity is
  therefore stated up to a unit w with phi(w) = 1, not among homogeneous
  generators.
* XI.2.2 i for an arbitrary P (Res(P) as the specialisation of the generic
  Res) and ii (Res regular for P regular), iv (the strong gcd over
  Sigma_2): not attempted here (XI.2.2 i/iii are checked at the generic
  system, for p X^D through phi).

## Notes on the text

* X.1.1 ii (m.txt 21651-21657): "un unique générateur omega_res ... tel que
  omega_res(X^(D-1)) contienne le monôme p^(dh-1)" is false when k is not
  reduced, by the counterexample of resultant-normal's note on X.1.1 i: for
  k = Z/4 and a_(i,gamma) a coefficient other than p_i, v = 1 + 2 a_(i,gamma)
  is a unit of k[a], v omega_res is another generator of R*(B_delta), and
  (v omega_res)(X^(D-1)) still contains p^(dh-1) with coefficient 1.
  Correct: unique up to a unit w with phi(w) = 1 (`M.Unique`); among
  generators homogeneous of the right weights it would be unique (not
  checked here).
