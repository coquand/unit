# resultant-elim/: [QT] X.4.1 (omega_res is a Cramer form) and XII.1.1 (Res in the elimination ideal), generic and any P

Reference [QT]: C. Quitté, C. Tête, *Une approche combinatoire pour le
fondement du résultant multivarié* (arXiv:2308.12232); line numbers are
those of the pdftotext file m.txt.  X.4.1 at 22693 (proof 22697-22701),
XII.1.1 at 27561 (proof 27572-27581), XI.2.1 at 26317 (26325: "pour P
quelconque, c'est la spécialisation du résultant générique").  These are
plan steps 9-11 of ../resultant-cramer/README.md.

Check: `cd unit && timeout 55 ./segc sag/resultant-elim all` (306 modules,
0 failed, 12.9 s from a stopped server; the owned modules `CramerGeneric`,
`ElimGeneric`, `ElimSpec`, `CramerSpec` take 0.07, 0.25, 0.13, 0.36 s).

Assumptions: the Theory parameters of `All.seg` (function extensionality
`fe`, univalence for propositions `propUA`, replacement `images`,
`surjections`), the same as the linked directories.  No new axioms, no
univalence.  k and A are any commutative rings whose carriers are sets.

Files.  Library files are relative links (read-only): every committed
file of `../resultant-cramer` (its own links copied, its owned files as
`../resultant-cramer/*.seg`), the owned files `TowerMcCoy`, `RegularSat`,
`BdeltaRegular` of `../resultant-mccoy`, the files of `../resultant-spec`
not already present (`Hom*` as linked there, to `../resultant-normal`;
its owned `SpecMap`, `Res`, `ResRegular`, `ResStandard`, `ResBase`), and
`TowerMap` of `../resultant-delta` (committed).  Name clash avoided:
`ResRegular.seg` here is resultant-spec's (IX.3.1 for P regular, used by
`ResBase`); resultant-delta's `ResRegular` (VIII.7.2 i) is not used and
not linked.  Owned files: `CramerGeneric`, `ElimGeneric`, `ElimSpec`,
`CramerSpec`.

## Route (as planned in ../resultant-cramer/README.md, steps 9-11)

* Step 9 (`CramerGeneric`).  The bridge: evQ(a) = a(Q), where
  a = omega(X^(D-1)) = det(S_cmin(P_gen), X^(D-1)) (`OmegaPure.Main.a`) and
  a(Q) = det(S_cmin(Q), X^(D-1)) (`CircularUnit.Over.unit`): the column
  tuple cmin is format-only, `VectorSpec.Spec.pure-map` (IX.3.1 for pure
  forms), evQ(S_delta(P_gen)) = S_delta(Q) entrywise by
  `SpecMap.Gen.Strands.diff-at` with `RegularSat.Over.evQ-av`, and evQ of a
  Kronecker vector is a Kronecker vector.  So evQ(a) is a unit, hence
  regular (`TowerMcCoy.unit-reg`), and `BdeltaRegular.AtCircular` makes a
  B_delta-regular; with `OmegaPure.Main.Pair.result` (a y in Im S_delta)
  this is X.4.1 for the generic system.
* Step 10 (`ElimGeneric`).  X.4.1 at G = nabla, through iota0
  (`Bridge.fwd`), plus X_i nabla in <P> (II.2.4 i, `Bezout.Format.cramer`),
  plus `Homogeneous.Form` (a form of degree delta is iota0 of its
  coordinates) and `Bezout.piv` (X^alpha = X_i X^beta).
* Step 11.  `ElimSpec`: psi : k[a] -> A (`SpecMap.Gen.Psi`) extended to
  Phi : k[a][X] -> A[X] (`TowerMap.Map`), Phi(P_gen,i) = P_i, so Phi sends
  <P_gen> into <P>.  `CramerSpec`: X.4.1 specialises by bilinearity
  (C(e_x, e_y) in Im S_delta(P) for the basis vectors gives every C(F, G));
  omega_res is linear (a strong gcd of the linear pure forms), so
  Res(P) = psi(omega_res(nabla_gen)) = omega_res,P(nabla(P)), using
  Phi(nabla_gen) = nabla(P) (`TowerMap.Format.on-nabla`).

## Statements checked

Format: n = T + 1 forms of degrees c_i + 1 (`c : Fin (suc T) -> Nat`),
delta = sum c_i, A[X]_delta = A^q (q = `SL.q`, coordinates in the monomial
basis), S_delta : K_(1,delta) -> A[X]_delta the Sylvester map,
<P>_delta = Im S_delta (`StrandExact.InImage`), iota0 : A^q -> A[X].
Generic: `CG = CramerGeneric.Main[K,setK,T,c]`,
`EG = ElimGeneric.Main[K,setK,T,c]` over any k; A = k[a], P = P_gen,
Res = omega_res(nabla) (`BPrime.Main.Res`, XI.2.1 at delta).  Any P:
`ES = ElimSpec.Over[K,setK,T,c,A,setA,f,P]`,
`CS = CramerSpec.Over[K,setK,T,c,A,setA,f,P]`, f : k -> A any ring map (the
book's k = Z; k = A, f = id is Res over A itself), P any system over A.

| [QT] | statement | declaration |
|---|---|---|
| (bridge, step 9) | evQ(det(S_cmin(P_gen), X^(D-1))) = det(S_cmin(Q), X^(D-1)) | `CG.a-map` (`S-map`, `E-map`, `delta-map`) |
| VII.3.1 item 1 (as in its proof) | a = omega(X^(D-1)) is B_delta-regular: a y in Im S_delta => y in Im S_delta | `CG.a-reg`, **`CG.bdelta`** |
| **X.4.1, generic P** | omega_res(G) F - omega_res(F) G is in <P>_delta for all F, G in A[X]_delta | **`CramerGeneric.Main.cramer`** |
| XII.1.1 (Ann(B'_delta)), generic | omega_res(nabla) F - omega_res(F) nabla is in Im S_delta; in A[X]: in <P> | `EG.ann`, `EG.Form.ann-poly` |
| **XII.1.1, generic** | omega_res(nabla) <X>_(delta+1) in <P>: X_i (Res F) in <P> for every i and every F homogeneous of degree delta; Res X^alpha in <P> for every monomial of degree delta + 1 | **`ElimGeneric.Main.times-X`**, **`mono-in`** |
| **XII.1.1, generic** | X_i^(delta+1) Res in <P> for every i; Res in <P>^sat (and in A) | `EG.power-in`, **`ElimGeneric.Main.elim`** (`Saturation.Over.Sat`) |
| XI.2.1 | Res(P) := psi(omega_res(nabla_gen)) | `ES.resP` |
| (specialisation) | Phi : k[a][X] -> A[X] extending psi, Phi(P_gen,i) = P_i, Phi(<P_gen>) in <P> | `ES.Pf-map`, `ES.in-map` (`ElimSpec.hom-lin`) |
| **XII.1.1, any P** | Res(P) X^alpha in <P> for every monomial of degree delta + 1 | **`ElimSpec.Over.mono-in`** |
| **XII.1.1, any P** | X_i^(delta+1) Res(P) in <P> for every i; Res(P) in <P>^sat (and in A) | `ES.power-in`, **`ElimSpec.Over.elim`** (`ES.Sat`: II.2.3, any P) |
| XII.1.1 with resultant-spec's Res | if R_(delta+1) = lam omega_res(nabla) in k[a], then `Res.Over.Def.Res` (= psi(R_(delta+1))) is in <P>^sat | `ElimSpec.Over.FromMultiple.elim-R` |
| X.1 (omega_res for any P) | omega_res,P(v) = sum_x psi(omega_res(e_x)) v_x, linear; omega_res,P(e_y) = psi(omega_res(e_y)) | `CS.omegaP`, `omegaP-lin`, `omegaP-basis` |
| **X.4.1, any P** | omega_res,P(G) F - omega_res,P(F) G is in <P>_delta = Im S_delta(P) for all F, G | **`CramerSpec.Over.cramer`** |
| (X.1.1 ii) | omega_res is linear (a strong gcd of linear forms is linear) | `CS.om-lin` (`CramerSpec.Lin.SgcdLin`) |
| XII.1.1, "perçu comme omega_res(nabla)" | nabla(P) = Phi(nabla_gen); its coordinates are psi of the generic ones; Res(P) = omega_res,P(nabla(P)) | `CS.nabla-eq`, `nabla-coords`, **`res-omega`** |
| **XII.1.1 (Ann(B'_delta)), any P** | omega_res,P(nabla) F - omega_res,P(F) nabla is in <P>_delta | **`CramerSpec.Over.ann`** |
| (linear algebra) | C(F,G) = sum_x F_x C(e_x,G); C(F,G) = -C(G,F); Im B closed under linear combinations; Cramer from the basis vectors | `CramerSpec.Lin.expand`, `swap-eq`, `span`, `neg-in`, `Bil.result` |

## Hypotheses remaining

None in the statements above (no regularity of P is assumed for any P;
the generic system is regular by II.1.4 inside the linked files).
`FromMultiple` takes as hypothesis that R_(delta+1) (resultant-spec's
generic resultant) is a multiple of omega_res(nabla); see Gaps.

## Gaps

* Res(P) here is psi(omega_res(nabla_gen)) = omega_res,P(nabla(P)), the
  book's reading in XII.1.1.  resultant-spec defines Res(P) = psi(R_d),
  d >= delta + 1.  Their equality is XI.2.2 (R_(delta+1) = omega_res(nabla),
  plan A1), being checked in sag/resultant-delta (`DeltaCompare`, not
  committed, not linked).  Once it is, `FromMultiple[lam,e].elim-R` gives
  resultant-spec's Res(P) in <P>^sat (lam = the unit, up to the order of the
  factors).
* "omega_res(nabla) <X>_(delta+1) in <P>" is checked on the A-module
  generators of A[X]_(delta+1): X_i F with F of degree delta (generic), and
  the monomials X^alpha of degree delta + 1 (generic and any P); the
  closure of <P> under A-linear combinations is not restated.
* B'_delta and Ann(B'_delta) are not introduced as modules: "omega_res(nabla)
  in Ann(B'_delta)" is stated as omega_res(nabla) F - omega_res(F) nabla in
  <P>_delta for every F (the book's translation in A[X]).
* The second half of the book's proof of X.4.1 (b_delta divides
  det W_(1,delta), so b_delta is B_delta-regular) is replaced by the
  shortcut S2 of ../resultant-cramer/README.md: a = omega(X^(D-1)) itself is
  B_delta-regular and a y = S_delta C(y); V.5.2 iv (a = det W_(1,delta)) is
  used as a definition there.
* The WRITING.md `--opened` audit was not run; each owned module checks in
  under 0.4 s.

## Notes on the text

none.  (Checked: X.4.1 and its proof, m.txt 22693-22701; X.4.3,
22706-22709; XII.1.1 and its proof, 27561-27581.)
