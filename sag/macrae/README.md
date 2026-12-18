# macrae/: MacRae modules of rank 0 after Quitté–Tête [QT]

Worker B of `../RESULTANT-DESIGN.md`.  [QT] = C. Quitté, C. Tête, *Une
approche combinatoire pour le fondement du résultant multivarié*.
Owned files: `StrongGcd.seg`, `MacRae.seg`, `FreeResolvable.seg`,
`Exact.seg`, `Fitting.seg`, `FittingMatrix.seg`, `FittingLinear.seg`,
`FittingPad.seg`, `FittingSchanuel.seg`, `Invariance.seg`, `All.seg`.  Every other `.seg` file is a read-only relative
link to `../cffr` (the checked cffr development).

Check, from the `unit` root: `./segc sag/macrae all`.

Assumptions: the `Theory` parameters of `All.seg`, the same as in cffr:
function extensionality `fe`, univalence for propositions `propUA` (used
by the quotients of the library) and replacement (`images`,
`surjections`); no univalence, no new axioms.  The ring is an arbitrary
commutative ring `Rg : Ring[l].CRing` with `setR : isSet R`.

Notions are cffr's: matrices by columns (`Matrices`), minors as exterior
coordinates (`Minors.minors`), Gr >= 2 in explicit form
(`Lemma84.GrTwo`), regular elements (`Lemma86.RegularElement`).

| [QT] | statement | declaration |
|---|---|---|
| I.5.4 i | Gr(b) >= 2, h regular, h ∣ g b_K for all K ⇒ h ∣ g | `StrongGcd.Over.Neutral.result` |
| I.5.4 ii | Gr(b) >= 2, h ∣ b_K for all K ⇒ h a unit | `StrongGcd.Over.UnitDivisor.result` |
| I.5.7 | strong gcd (pgcd fort): a = g b, g regular, Gr(b) >= 2 | `StrongGcd.Over.StrongGcd` (accessors `SG`) |
| I.5.7 | a strong gcd is unique up to a unit | `StrongGcd.Over.strong-gcd-unique` |
| I.5.2 i | ⟨b⟩ ⊂ ⟨c⟩, Gr(b) >= 2 ⇒ Gr(c) >= 2 | `StrongGcd.Over.GradeMono.result` |
| I.5.8 | a ⊂ ⟨a'⟩ ⇒ g' ∣ g (strong gcds g, g') | `StrongGcd.Over.inclusion` (also `SG.greatest`); `same-ideal` |
| (I.5.7) | a strong gcd of a family is one of every family generating the same ideal | `StrongGcd.Over.Transfer.result` |
| I.5.10 iii | local–global for divisibility: h regular, Gr(c) >= 2, h ∣ c_i^(e_i) g ⇒ h ∣ g | `StrongGcd.Over.LocalDiv.result` |
| VIII.1 | F_0(coker u) = maximal minors of a presentation u : R^m → R^q | `MacRae.Over.Fitting0` |
| VIII.2.1 | MacRae of rank 0; invariant R(M), unique up to a unit | `MacRae.Over.MacRae0`, `invariant`, `invariant-unique` |
| VIII.1 | D_j(u) depends only on im u; im u' ⊂ im u ⇒ D_j(u') ⊂ D_j(u) | `FittingMatrix.Over.Columns.to-fit`, `from-fit` (with `Fitting.Over.Fit`) |
| VIII.1.2 (k = 0) | two presentations of the same module: D_q(u) = D_q'(u') | `FittingSchanuel.Over.VIII12.into`, `back` |
| VIII.1.2, tilde step | D_(k+n)(N × R^k) = D_n(N) | `FittingPad.Over.PadLemma.down`, `up` |
| VIII.1.2, automorphism step | D_j under a linear map | `FittingLinear.Over.Linear`, `LinearFun` |
| VIII.2.1 | MacRae of rank 0 and R(M) do not depend on the presentation | `Invariance.Over.Same.macrae`, `invariant-same`, `invariant-independent`; `MacRae.Over.invariant-ideal` |
| examples after VIII.2.1 | R/⟨g b⟩ with g regular, Gr(b) >= 2: R = (g); R/(a), a regular: R = (a) | `MacRae.Over.Cyclic.macrae`, `Principal.macrae`, `Principal.invariant-is-a` |
| IX.5.2 (characteristic 0) | a finite free resolution (layout of cffr Cor. 8.5 / Thm 8.7, rk(T+1) = d(T+2)) makes coker M(T+1) MacRae of rank 0 with R = the Cayley determinant | `FreeResolvable.Over.IX52.Res.macrae`, `invariant-is-det`, `strong` |
| XI.1.2 (ideal form) | local equality of F_0(E), F_0(F) at the generators c of F_0(G), Gr(c) >= 2 ⇒ R(E) = R(F) up to a unit | `Exact.Over.XI12.result` (families), `Exact.Over.Lemma.result` (presentations) |

Proof of I.5.10 iii: by I.5.4 i, c is regular modulo (h); cffr
Corollary 2.2 (`RegularIdeal.regular-powers`, for the action of R on R
modulo the principal ideal (h), `StrongGcd.principal`) gives the powers
c_i^(e_i) regular modulo (h).  [QT]'s proof via I.5.10 i (Gr of powers)
is not needed.

VIII.1.2 (route chosen).  "The same module" is given by matrices
P : R^q → R^q', Q : R^q' → R^q lifting an isomorphism coker u ≅ coker u'
and its inverse: P(im u) ⊂ im u', Q(im u') ⊂ im u, QP − 1 and PQ − 1 with
images in im u and im u' (`FittingSchanuel.Over.Data`).  Proof: Schanuel's
lemma is made explicit as the automorphism
Ψ(s, t) = (t + P(s − Qt), s − Qt) of R^q × R^q', which sends
N × R^q' (N = im u) onto R^q' × N' (`Into`; its inverse is the same
construction from (Q, P), `Inverse`).  Then
D_q(u) = D_q(N) = D_(q'+q)(N × R^q') ⊂ D_(q'+q)(R^q' × N') = D_q'(u'),
by `FittingMatrix`, `FittingPad`, `FittingLinear` (determinantal ideals
under a linear map, through Λ(T) and the basis expansion).  Ideals of
minors are handled through spans of products in the exterior algebra
(`Fitting.Span`, `Fitting.Step`); ideal membership `StrongGcd.InIdeal` is
"in every ideal containing the generators".  Only F_0 (maximal minors) is
done, not the higher Fitting ideals.

Gaps (not formalised):

- XI.1.2 in module form: the hypothesis is the local equality of the
  Fitting ideals, written in R: for each i an exponent e_i with
  c_i^(e_i) F_0(E) ⊂ F_0(F) and c_i^(e_i) F_0(F) ⊂ F_0(E)
  (`StrongGcd.InIdeal`).  [QT] obtains it from the exact sequence
  0 → E → F → G → 0 (G = 0 over R[1/c_i], so E ≅ F there, then VIII.1.2
  over R[1/c_i]).  VIII.1.2 is now checked over any ring, but the rest is
  not: F_0(G) ⊂ Ann(G) (Cramer), building the inverse over R[1/c_i] using
  exactness over the localisation, base change of the minors (cffr
  BaseChange has it), and bringing the ideal membership back from
  R[1/c_i] to R with one exponent per i.
- IX.3.1 (base change of a factorisation system): not done.  It needs the
  whole Cor. 8.5 chain over A' (the grades of every stage after base
  change) and the compatibility of minors with ring maps; not cheap.
- IX.5.2 in positive characteristic c (MacRae of rank c) is out of scope.
