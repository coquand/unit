# sag/resultant-bezout: the Bezoutian, II.4.1 and omega_res(nabla)

Quitté–Tête, *Le résultant multivarié* ([QT], arXiv:2308.12232), Ch. II §2,
§4, §6 and the critical degree.  Check from `unit/`:

    ./segc sag/resultant-bezout all

Theory parameters: `fe`, `propUA`, `images`, `surjections`.  No new axioms,
no univalence.  Library files are relative symlinks to `../resultant-regular`
and `../wiebe` (Wiebe's theorem) and its four `../exterior` dependencies.
Owned files: `ExteriorWeight`, `RegOrder`, `Bezout`, `Homogeneous`,
`Saturation`, `Resultant`.

## Wiebe without univalence

`wiebe/All.seg` declares `univ`, but the files used here (WiebeLists,
WiebeMatrices, WiebeCore, WiebeSequences, WiebeChain, WiebeGeneric,
WiebeTransfer, Wiebe, and ExteriorRelation, Naturality, CharPoly,
DeterminantTrick) only use `fe` (via `Axioms.FunExtLemmas[fe]`).  The
univalent files of that development (ExteriorContrUA, AlgSIPUA, em/) are not
needed.  The files shared with `resultant-regular` are identical.  So they
are linked, not copied.

## Statements

Setting: A a commutative ring (a set), P_1..P_n forms of degrees c_j + 1 in
A[X_1..X_n] (`Bezout.Over[A,setA,n].Format[c,P]`), delta = sum c_j.
"P regular" is the book's I.3.2 (`Bridge.Over.BookReg`).

| [QT] | statement | declaration |
|---|---|---|
| II.2.2 | P = X V, V of the book's rigidified form | `Bezout.Over.Format.V`, `.bezout`, `.hyp` |
| II.2.2 | nabla = det V is a form of degree delta | `Format.nabla`, `Format.nabla-hom` |
| II.2.4 i | X_i nabla in <P> | `Format.cramer` |
| I.6.1 at (X, P) | (<P> : nabla) = <X> | `Saturation.Over.colon-nabla` |
| I.6.1 at (X, P) | (<P> : X) = <P, nabla> | `Saturation.Over.colon-X` |
| II.4.1 i | a nabla in <P> (a in A) gives a = 0 | `Saturation.Over.torsion-free` |
| II.2.3 | <P>^sat = {F : exists e, X_i^e F in <P> for all i} | `Saturation.Over.Sat` |
| II.4.1 ii | F in <P>^sat_delta gives F in <P>_delta + A nabla | `Saturation.Over.sat-delta` |
| II.4.1 ii | <P>^sat_d = <P>_d for d >= delta + 1 | `Saturation.Over.sat-above` |
| II.4.1 ii | converse inclusions | `Saturation.Over.in-sat`, `.sum-sat` |
| II.4.1 i, a = 1 | nabla in <P>_delta gives 1 = 0 | `Resultant.Over.nabla-not-in` |
| II.6.9 ii | the modified strand (K_(1,delta) + A, u -> u nabla) is exact at degree 1 | `Resultant.Over.Modified.u-zero`, `.boundary` |
| XI.2.1 (up to a unit) | Res(P) = omega_res(nabla) | `Resultant.Over.res` (with `Critical.Over.Main.Reg.omega-res`, `.strong-gcd`, `.unique`, `.kernel-sylvester`) |

Here `sat-delta` and `sat-above` take F homogeneous of degree delta,
resp. delta + d + 1, in <P>^sat.  `Resultant` takes n = T + 1.

Auxiliary: `ExteriorWeight.det` (a determinant of entries of weight w is of
weight sum w, used for nabla-hom); `RegOrder.FromBridge.tgr` (book-order
regularity gives Gr(P) >= n, the hypothesis of Wiebe's theorem; the true
grade is insensitive to order, so no permutation of regular sequences is
needed); `Homogeneous.Form` (a homogeneous element is the form of its
coefficients), `Homogeneous.Deg0`.

## Gaps

* The normalisation of omega_res ([QT] IV.2.1 ii–v at the standard system,
  X.1.1 weights, XI.1.1 independence of d) is not formalised: `res` is the
  resultant of [QT] XI.2.1 up to a unit of A (omega_res is a strong gcd,
  unique up to a unit, `Critical...unique`).
* [QT] II.2.4 ii (two Bezoutians differ by an element of <P>_delta) needs
  I.6.2, which is not in `wiebe`; so `res` is stated for the Bezoutian of
  `Bezout.Format`.  omega_res vanishes on <P>_delta (`kernel-sylvester`);
  its linearity (needed to pass from that to independence of nabla) is not
  stated in `Critical`.
* II.6.9 ii: exactness at degree 1 is checked; the Euler characteristic
  (rank 0 of B'_delta) and Im d~_1 = <P>_delta + A nabla are not stated.

## Notes on the text

None.  The proofs of II.4.1 and II.6.9 ii were followed as written
(m.txt 4999–5057, 6165–6265).
