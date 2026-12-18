# resultant-delta/: [QT] X.1.1 ii (the normalised omega_res at delta) and XI.2.1 at d = delta

Reference [QT]: C. Quitté, C. Tête, *Une approche combinatoire pour le
fondement du résultant multivarié* (arXiv:2308.12232); line numbers are
those of the pdftotext file m.txt.  X.1.1 ii at 21651 (proof 21705-21735),
VIII.7.3 at 20202, XI.2.1 at 26317, XI.2.2 at 26371, XI.1.1 (second proof,
case d = delta) at 26252.

Check: `cd unit && timeout 55 ./segc sag/resultant-delta all`
(279 modules, 0 failed, 10.4 s from a stopped server; the owned modules
take 0.06 s (`VectorSpec`), 0.17 s (`OmegaNormal`), 0.11 s (`AddColumn`),
0.02 s (`BPrime`); the copied `CriticalForms` 0.10 s).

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
copy `CriticalForms`).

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

## Hypotheses remaining

* `B.macrae` takes `rr : Res regular`.  None elsewhere: X.1.1 ii
  (`OmegaNormal.Main`) has no hypothesis besides k a commutative ring
  (P_gen regular: II.1.4; p X^D regular: StdRegular; Gr(phi(h)) >= 2:
  gmL from the resolution of K_(.,delta)(p X^D)).

## Gaps

* Regularity of Res = omega_res(nabla) (equivalently, by `B.regular` and
  `B.macrae`, B'_delta MacRae of rank 0) is not proved.  The book gets it
  from nabla torsion-free in B_delta (II.4.1 i, available as
  `Saturation.Over.torsion-free`) and VIII.7.2 i, whose proof needs that
  each pure form mu_c is a Cramer form (mu_c(x) v - mu_c(v) x in the span of
  the columns S_c: Cramer's rule B adj(B) = det(B) I with the coefficient of
  the last column identified as det(S_c, v)); the library has
  adj(B) B = det(B) I (`Adjugate`) and Vasconcelos' Cramer with
  coefficients adj(B^t)^t, but not that identification.  Another route
  (phi(Res) regular in k[p] lifts to k[a] by the lowest homogeneous
  component in the a_(i,g) other than the p_i) needs the product formula
  for the components of non-homogeneous elements, which `Graded` does not
  state.
* XI.1.1 at d = delta, R(B'_delta) = R(B_(delta+1)) (and with the
  normalisations, omega_res(nabla) = R_(delta+1) w, phi(w) = 1), is not
  checked.  The first proof needs the exact sequence 0 -> B'_delta ->
  B_(delta+1) -> G_(delta+1) -> 0 (injectivity from VII.1.3 ii and II.4.1 ii
  `Saturation.Over.sat-delta`, both available) and XI.1.3 in degree delta + 1;
  `GenericXI13.Over.xi13` / resultant-dominant's `XI13` are stated for
  G_(d+1), d >= delta + 1 only (through `DegreeStep.dd`), so the
  triangular-minor argument would have to be redone for the pair
  (delta, delta + 1).  It also needs Res regular (above).
* phi(nabla_gen)_(X^(D-1)) = p_1 .. p_n (so phi(Res) = p^dh, XI.2.2 iii's
  monomial at delta): needs the Bezoutian construction to commute with
  phi; not formalised.
* Homogeneity of omega_res(X^alpha) in P_i of weight dh_i - 1 (X.1.1 ii,
  second sentence) and of Res of weight dh_i: not formalised (as for
  X.1.1 i in resultant-normal; no multigrading of k[a]).  Unicity is
  therefore stated up to a unit w with phi(w) = 1, not among homogeneous
  generators.
* XI.2.2 i, ii, iv (specialisation to any P, regularity for P regular, the
  strong gcd over Sigma_2): not attempted.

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
