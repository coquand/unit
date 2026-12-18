# resultant-spec/: [QT] XI.2.1, Res(P) for an arbitrary system P by specialisation

Reference [QT]: C. Quitté, C. Tête, *Une approche combinatoire pour le
fondement du résultant multivarié* (arXiv:2308.12232); line numbers are
those of the pdftotext file m.txt.  XI.2 at 26311 (the remark "pour P
régulière ... l'invariant de MacRae se spécialise (cf. IX.3.1)" at
26314-26316), XI.2.1 at 26317 (second case at 26338), XI.2.2 at 26371,
IX.3.1 at 20877, X intro at 21602-21604.

## Route (measured before coding)

Everything needed for the generic system is in ../resultant-normal:
`HomExists.Main.Rd` (R_d, the generator of R(B_d) homogeneous of total
degree D = sum dh_i with phi(R_d) = p^dh, unique as such), the
independence `HomIndependence` (R_d = R_d'), `CayleySpec.Spec` (IX.3.1,
first proof, at the last two maps, for any ring map), and
`Specialise.Strands` (the specialisation sends the generic strand to the
strand of p X^D).  There is no ring Z in the library, so the definition
is made along any ring map f : k -> A, and is then shown not to depend on
k (`ResBase`): Res along f equals Res over A itself (k = A, f = id).  So
the book's k = Z is replaced by "any k", with no loss.

1. `SpecMap`: psi : k[a] -> A, extending f, a_(i,g) |-> P_(i,g)
   (TowerEval.eval); two ring maps out of k[a] agreeing on k and on the
   a_(i,g) are equal (TowerEval.ind; `cover`: every index of the tower is
   some a_(i,g)); a ring map h with h(a_(i,g)) = P_(i,g) sends the strand
   of P_gen to the strand of P (Specialise.Strands with P for p X^D).
2. `Res`: Res(P) := psi(R_d) at d = delta + 1; independence of d from
   R_d = R_d'; base change: kappa psi = psi' (unicity of psi).
3. `ResRegular` (IX.3.1 for P regular): the strand of P is a resolution
   (StrandRes), so Gr >= 2 of the penultimate minors and the maximal
   minors of S_d(P) regular; CayleySpec gives psi(det) a strong gcd of the
   maximal minors of S_d(P), det = the generic Cayley determinant; R_d =
   det w with w a unit (I.5.7), so psi(R_d) = psi(w) psi(det) is one too.
4. `ResStandard`: psi = ev phi for P = p X^D (ev : k[p] -> A, p_i |-> p_i),
   so Res(p X^D) = ev(phi(R_d)) = ev(p^dh) = p^dh.
5. `ResBase`: theta : k[a] -> k'[a] over h : k -> k'; theta(R_d) is a
   generator over k'[a] (step 3 applied to the generic system over k',
   regular by II.1.4), homogeneous of degree D (theta keeps degrees),
   with phi'(theta(R_d)) = h_p(phi(R_d)) = p^dh; by unicity
   (HomExists.Main.unique) theta(R_d) = R'_d.  Hence Res_f(P) = Res_f'(P)
   whenever f' h = f.

## Statements checked

Format: n = T + 1 forms of degrees c_i + 1 (`c : Fin (suc T) -> Nat`),
P with coefficients in A (`SpecMap.Gen.Sys A`: P_i a coefficient vector
over the monomials of degree c_i + 1), d = a + delta + 1.  k, A any
commutative rings (carriers sets), f : k -> A any ring map.

| [QT] | statement | declaration |
|---|---|---|
| XI.2.1, generic P | Res(P_gen) := R_d (X.1.1 i, homogeneous normalised generator) | `Res.Over.Rgen` (= `HomExists.Main.Rd`) |
| XI.2.1, any P | Res(P) := psi(R_d), psi : k[a] -> A, a_(i,g) |-> P_(i,g), extending f | `Res.Over.Def.Res`, `Res.Over.Def.Res-at`, `SpecMap.Gen.Psi.psi`, `.psi-av`, `.psi-k`, `.unique` |
| XI.2.1 with XI.1.1 (1) | the definition does not depend on d >= delta + 1 | `Res.Over.Rgen-indep`, `Res.Over.Def.Res-indep` |
| XI.2.1, k = Z | Res(P) along f : k -> A equals Res(P) along f' : k' -> A when f' h = f; in particular equals Res(P) over A itself (k = A, f = id) | `ResBase.Indep.result`, `ResBase.Canonical.result` |
| (generic over k vs k') | theta(R_d) = R'_d for theta : k[a] -> k'[a] over any h : k -> k' | `ResBase.Over.result` |
| XI.2 (26314-26316), IX.3.1 (2) | P regular (degreewise): R(B_d(P)) = (Res(P)) for every d >= delta + 1, i.e. Res(P) is a strong gcd of the maximal minors of S_d(P) and B_d(P) is MacRae of rank 0 with invariant Res(P); any generator is Res(P) times a unit | `ResRegular.Main.Reg.strong`, `.macrae`, `.unique` (`strong-at`: at d itself) |
| same, regularity in the book's sense (I.3.2 in A[X]) | | `ResRegular.Main.BookReg.macrae` |
| IX.3.1 at the Cayley determinant | psi(det) is a strong gcd of the maximal minors of S_d(P), P regular | `ResRegular.Main.Reg.det-strong` |
| XI.2.2 ii | P regular: Res(P) is a regular element | `ResRegular.Main.Reg.regular`, `ResRegular.Main.BookReg.regular` |
| XI.2.2 i (3) | Res(p_1 X_1^d_1, .., p_n X_n^d_n) = p_1^dh_1 .. p_n^dh_n, p_i in any A | `ResStandard.Main.Res-std` (at d: `.result`) |
| XI.2.2 i | Res(X_1^d_1, .., X_n^d_n) = 1 | `ResStandard.One.result` |
| base change (4) | Res(kappa(P)) = kappa(Res(P)) for kappa : A -> B (Res(kappa(P)) along kappa f) | `Res.Over.Change.result` |
| (lemma) | the specialisation sends the generic strand to the strand of P | `SpecMap.Gen.Strands.Ml-map` |
| (lemma) | ring maps out of a polynomial tower agreeing on the base and the variables are equal | `SpecMap.agree`, `SpecMap.Gen.agree-av` |
| (lemma) | a ring map keeps the trivial grading | `ResBase.Triv.hom` |

With k = A and f = id, `Res.Over[A,..].Def[A,setA,RH.identity A,P].Res` is
the book's Res(P) for every A; base change over A then reads
Res(kappa P) = kappa(Res(P)) by `Res.Over.Change.result` (along kappa) and
`ResBase.Canonical.result` (along kappa = along id_B).

Check: `cd unit && timeout 55 ./segc sag/resultant-spec all`
(282 modules, 0 failed, 11.4 s from a stopped server; the owned modules
SpecMap 0.10 s, Res 0.05 s, ResRegular 0.11 s, ResStandard 0.10 s,
ResBase 0.25 s).

Assumptions: the Theory parameters fe, propUA, images, surjections of
All.seg; no new axioms, no univalence.  Library files are relative links
(read-only): resultant-normal's own files are linked from
../resultant-normal, and every other file under the same link as in
../resultant-normal (so `Generic.seg` is resultant-regular's, `GenericP.seg`
resultant-generic's, `SaturationGeneric.seg` resultant-saturation's).
Owned files: `SpecMap`, `Res`, `ResRegular`, `ResStandard`, `ResBase`.

Hypotheses remaining: in `ResRegular`, the regularity of P (as in the
book: the statement is about P regular), given degreewise
(`ResRegular.At.RegP` = StrandExact.RegSeq) or in the book's sense
(`Bridge.Over.BookReg`).  Nothing else: the definition, independence of
d and of k, normalisation and base change have no hypothesis.

## Gaps

* XI.2.1, the B'_delta reading (Res = omega_res(nabla), the generator of
  R(B'_delta)) and the cofactor ideals b_d (F_0(B_d) = Res(P) b_d,
  D_(s_d)(S_d) = Res(P) b_d): not formalised (need X.1.1 ii, the
  bezoutian nabla and X.2).  Res is defined from R(B_d), d >= delta + 1.
* XI.2.2 iii (homogeneity of weight dh_i in each P_i, Res(a_1 P_1, ..,
  a_n P_n) = a^dh Res(P)): not formalised; only the total degree D is
  known for R_d (resultant-normal, Gaps).
* XI.2.2 iv (Res as normalised strong gcd of det W^sigma_(1,d) for P
  covering the generalised standard system, X.7.1): not formalised.
* The regularity of P is used in the degreewise form or the book's form
  over A[X] (Bridge); "commutatively regular" is not needed.

## Notes on the text

None: no statement or proof of XI.2.1, XI.2.2 i-ii or IX.3.1 (as used)
had to be corrected.  (The corrected unicity of the normalised generic
generator over a non-reduced k, which XI.2.1 uses through "au sens de
X.1.1", is in ../resultant-normal, Notes on the text.)  Deliberate
reformulation: the book's base ring Z is replaced by any k with a map to
A, and Res is proved independent of k (`ResBase`), so no ring Z is needed.
