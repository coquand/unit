# resultant-props: properties of the resultant, [QT] XII.5 and XI.2.2 iii

[QT] = Quitté–Tête, *Le résultant multivarié* (arXiv:2308.12232); line
numbers refer to the text extraction m.txt.

Res is resultant-spec's: Res(P) = psi_P(R_d) for P of format d_i = c_i + 1
over A along f : k -> A (`Res.Over[K,setK,T,c].Def[A,setA,f,P].Res`).

## Check

    cd unit && timeout 55 ./segc sag/resultant-props all

Library: links to the committed files of `../resultant-spec` (and its own
links); owned files: Divide, Permute, Scale.  Theory parameters `fe`,
`propUA`, `images`, `surjections`; no new axioms, no univalence.

## Statements

| [QT] | declaration | hypotheses |
|---|---|---|
| XII.5.1 Divisibilité (m.txt 28263): <Q> ⊂ <P> ⇒ Res(P) \| Res(Q) | `Divide.Over[A,setA,T,c,c',P,Q].Main[regP,regQ,inc].result` | P, Q regular (I.3.2) in A[X], Res over A itself |
| XII.5.3 Suite permutée (m.txt 28309), up to the sign: Res(P^τ) = Res(X^D_τ) Res(P), Res(X^D_τ) a unit of k, τ an adjacent transposition | `Permute.Over[K,setK,T,c,x].Main[A,setA,f,P].result`, `.unit` | none (every P, every f : k -> A) |
| XI.2.2 iii "en particulier" (m.txt 26385) for units: Res(a_1 P_1, .., a_n P_n) = a^dh Res(P) | `Scale.Over[K,setK,T,c,lam,lam',h].Main[A,setA,f,P].result` | a_i = f(λ_i), λ_i units of k |

Supporting results: `Permute.Reg.result` (the permuted generic system is
regular), `Permute.Gen.result` / `Scale.Gen.result` (generic case:
psi_τ(R_d) = R_d c, θ(R_d) = R_d c with c a constant), `Scale.ScaleReg.regular`
(unit multiples of a regular sequence are regular), `Permute.UnitDeg`
(a homogeneous unit has degree 0), `Scale.Cong` (Res depends only on the
coefficients).

## Route

- XII.5.1: MacRae form, without the elimination ideal.  For
  e = δ_P + δ_Q + 1, (Res P) and (Res Q) are the strong gcds of the maximal
  minors of S_e(P), S_e(Q) (ResRegular).  <Q> ⊂ <P> puts the image of S_e(Q)
  inside that of S_e(P), so every maximal minor of S_e(Q) is in the
  0-th Fitting ideal of S_e(P), i.e. divisible by Res P; hence Res P divides
  their strong gcd Res Q.
- XII.5.3 and XI.2.2 iii: the book's proof of XII.5.3 ("il suffit de faire
  la preuve en générique ... pour des raisons de poids, u ∈ k ... spécialiser
  sans affecter u"), with XII.5.1 (both ways) in place of the elimination
  ideal: the transformed generic system is regular and generates the same
  ideal, so its resultant is R_d u, u a unit; u is homogeneous of degree 0
  (total degree), so a constant of k; specialisation gives Res(P') = f(c) Res(P)
  for all P, and c is computed at P = X^D (XI.2.2 i: Res(X^D) = 1,
  Res(a X^D) = a^dh).

## Gaps (what remains for XII.5)

- XII.5.1 for arbitrary P, Q (not regular): the book goes through the
  generic system and the elimination ideal (XII.4.1, `<Res> = I_elim` in
  degree δ+1 generically), being done in `sag/resultant-elimideal`, and
  XI.4.1 (Res ∈ elimination ideal).  Not attempted here.
- XII.5.3, the sign: c_τ = Res(X^D_τ) = ε(τ)^(d_1..d_n) is not computed.
  The book gets it from XII.5.2 and XI.3.1 (Res of linear forms = det);
  equivalently it is the sign of the Cayley determinant of the permuted
  standard system.  Arbitrary σ follows from adjacent τ by composition
  (Res(P^(στ)) = c_τ c_σ Res(P)), not written.
- XII.5.2 (multiplicativité, m.txt 28276) and XII.5.4 (m.txt 28341): not
  formalised.  XII.5.2 needs either the multiplicativity of the MacRae
  invariant in exact sequences (VIII.2.6) or the primality of R_d over Z
  (XII.4.2) with the multi-weight homogeneity XI.2.2 iii for arbitrary a;
  XII.5.4 needs XII.5.2 and XII.5.3.
- XI.2.2 iii for arbitrary a_i (not units), and the multi-homogeneity of
  R_d of weight dh_i in the coefficients of P_i: not formalised.

## Notes on the text

None.
