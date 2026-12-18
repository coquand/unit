# resultant-cramer/: toward [QT] X.4.1 (omega_res is a Cramer form) and XII.1.1 (Res in the elimination ideal)

Reference [QT]: C. Quitté, C. Tête, *Une approche combinatoire pour le
fondement du résultant multivarié* (arXiv:2308.12232); line numbers are
those of the pdftotext file m.txt.

Check: `cd unit && timeout 55 ./segc sag/resultant-cramer all` (282
modules, 0 failed, about 11 s from a stopped server; the owned modules
`MinDiv`, `Height`, `Circular` take 0.01, 0.09, 0.04 s).

Assumptions: the Theory parameters of `All.seg` (function extensionality
`fe`, univalence for propositions `propUA`, replacement `images`,
`surjections`), the same as the linked directories.  No new axioms, no
univalence.

Files.  Every file of `../resultant-delta` is linked read-only: its own
links are copied (relative links to `../resultant-main`, `../resultant-normal`,
.., `../cffr`), its owned files (`VectorSpec`, `OmegaNormal`, `AddColumn`,
`BPrime`, the copy `CriticalForms`) are linked as `../resultant-delta/*.seg`.
Its files in progress (`PureCramer`, `ResRegular`, another worker's) are not
linked yet.  Owned files: `MinDiv`, `Height`, `Circular`.

## 1. What X.4.1 and XII.1.1 use (traced in the text)

XII.1.1 (m.txt 27561, proof 27572-27581).  For any P:
omega_res(nabla) A[X]_delta ⊂ <P, nabla>_delta, hence
omega_res(nabla) <X>_(delta+1) ⊂ <P>, hence Res(P) = omega_res(nabla) is in
<P>^sat ∩ A.  Proof: X.4.1 at G = nabla, and X_i nabla in <P> (II.2.4 i).

X.4.1 (m.txt 22693, proof 22697-22701).  For any P, omega_res(G) F -
omega_res(F) G is in <P>_delta.  Proof: enough for the generic P (the
property specialises); omega = b_delta omega_res; omega is Cramer (V.5.2 i);
det W_(1,delta) = omega(X^(D-1)) = b_delta omega_res(X^(D-1)); det W_(1,delta)
is B_delta-regular (VII.3.1), hence so is its divisor b_delta.

Backwards, the statements used:

| [QT] | m.txt | statement | used by |
|---|---|---|---|
| II.2.4 i | 4828 | X_i nabla in <P> | XII.1.1 |
| V.2.1, V.2.2 | 11394, 11414 | minDiv; W_1(P), W_(1,d)(P) = pi_J1 o S_d on the minDiv columns | V.5.1 |
| V.5.1 | 12264 | Omega(F): W_(1,delta) on J_(1,delta), X^(D-1) -> F; omega(F) = det Omega(F); A[X]_delta = J_(1,delta) + A X^(D-1) | X.4.1 |
| V.5.2 i, iv | 12552 | omega is Cramer (I.1.1, 1414); omega(X^(D-1)) = det W_(1,delta) | X.4.1 |
| X.1.1 ii, X.2.1 | 21651, 21754 | omega_res, and omega = b_delta omega_res (strong gcd of the pure forms) | X.4.1 |
| VI.1.1 | 14048 | circular system Q_i = X_i^(d_i - 1)(X_i - X_(i+1)); W_M(Q) = id - W_M(R) | VI.4.1 |
| VI.2.1, VI.2.2 | 14283, 14506 | the iterator w_(1,delta)(R); sink theorem (every iteration ends at X^(D-1)) | VI.4.1 |
| VI.3.1, VI.3.2 | 14581, 14620 | the height H0 on Z^n_0; H0(x - e_i) = H0(x) - 1 for every i with x_i > 0 | VI.2.2 |
| VI.4.1 | 14676 | W_(1,delta)(Q) triangular for the strata; det W_(1,delta)(Q) = 1 | VII.3.1 (1.) |
| I.3.1 | 2289 | McCoy: a polynomial "primitif par valeur" is regular | VII.2.2 |
| VII.1.1 | 17638 | B_(x_j) = A'_j[X]_(X_j) (generic) | VII.2.2 |
| VII.2.1 | 17805 | A[X]/<P>^sat embeds in prod_j B_(x_j) | VII.2.2 |
| VII.2.2 | 17843 | generic P, Q over k with Q(1) = 0: a in A with a(Q) = 1 is regular, and regular on A[X]/<P>^sat | VII.3.1 |
| II.4.1 i, ii | 4999 | nabla torsion-free; <P>^sat_delta = <P>_delta + A nabla (Wiebe) | VII.2.3 |
| VII.2.3, VII.2.4 | 17865, 17878 | a regular and regular on A[X]/<P>^sat gives a B_delta-regular | VII.3.1 |
| VII.3.1 (item 1) | 17927 | generic P: det W_(1,delta)(P) is B_delta-regular | X.4.1 |

Not used by X.4.1 or XII.1.1: V.2.4, V.3 (W_M), V.4 (J_h, W_(h,d), V.4.1
divisibility), V.6 (sigma versions), V.7, V.8, V.9 (weights), V.10 (depth of
the det W_(h,d)), VI.5-VI.8 (omega_Q(X^alpha) = 1, the bonus sections,
Gershgorin, monomial systems), VII.1.3 iii, VII.2.5, VII.3.1 items 2-5,
VII.3.2, VII.4, X.4.2-X.4.8.

## 2. What already exists in Unit

* omega_res for the generic system at delta, a strong gcd of the pure
  determinantal forms of S_delta with its factorisation mu_c = h_c omega_res
  (`OmegaNormal.Main.omega-res`, `strong-gcd`; `CayleyVector.Over.SG.factor`),
  zero on Im S_delta (`kernel-sylvester`), normalised (X.1.1 ii).
* Res = omega_res(nabla), B'_delta (`BPrime`, resultant-delta).
* II.2.4 i: `Bezout.Over.Format.cramer`.  II.4.1 i, ii: `Saturation.Over.torsion-free`,
  `sat-delta` (resultant-bezout), with II.1.4 (`Generic.Over.generic`).
* VII.1.1 (two halves, generic): `Localised.Over.At.inj`, `reach`, `Free`;
  VII.1.3 i, ii: `SaturationGeneric.Over.local-regular`, `kernel`, `sat`
  (resultant-saturation).
* Cramer's rule with named coefficients and "pure forms are Cramer forms"
  (pure_c(v) y = pure_c(y) v + B C): `PureCramer.Over.cramer`,
  `Pure.cramer-form` (resultant-delta, another worker, in progress).
* Linear algebra: `Adjugate.colform` (det A[k <- b]) and `adj-mul`,
  `Determinant.det-mul`, `det-id`; `SquareRows.Pivot` (an enumeration of
  Fin (s+1) with y0 = X^(D-1) last), `SquareRows.Over.perm-unit` (a
  permutation matrix has unit determinant), `SquareRows.Over.cols`.
* Monomials: `Divisibility.Format` (Div, InDiv, quot, None), `CriticalMinors`
  (mouton noir, `mouton-unique`, its row `y0`), `Encode.In.enc1` (the index of
  the column X^gamma e_i of S_d), `SystemQ.col-entry` style entry formulas,
  `Shift.sh` (the index after inl j: the cyclic successor needs only one
  more clause).
* One-variable McCoy: `PolyMcCoy`, `PolyRegular` (c(f) regular iff f
  regular); `TowerEval.Eval` (ring maps out of a tower), `TowerEval.var-reg`.

## 3. The shortest route to XII.1.1 (generic system), and its shortcuts

Shortcuts the existing formalisation allows:

* (S1) omega is a pure form.  Omega(F) has the minDiv columns of S_delta
  and F; with these columns listed in the order of SquareRows.Pivot (F
  last), omega(F) = pure_c(F) up to a sign fixed by the order of the
  columns (irrelevant for every use below).  So V.5.2 i is
  `PureCramer.Pure.cramer-form` and "omega = b_delta omega_res" is the
  factorisation `SG.factor` (b_delta = h_c): no separate construction of
  b_delta.
* (S2) X.4.1 needs ONE scalar.  With a = omega(X^(D-1)) = pure_c(E) and y
  = omega_res(G) F - omega_res(F) G: omega_res(y) = 0, so pure_c(y) =
  h_c omega_res(y) = 0, and cramer-form at v = E gives a y = S C in
  <P>_delta.  So X.4.1 = (a B_delta-regular) + linear algebra.  VII.3.1
  items 2-5, VII.3.2 and the sigma versions are not needed.
* (S3) One localisation.  VII.2.2 is stated through VII.2.1 (all the
  B_(x_j)); with VII.1.3 ii (`SaturationGeneric.kernel`: the kernel of
  A[X] -> B_(x_j) is <P>^sat, any single j) one j suffices.
* (S4) Any selection, a unit is enough.  H0 decreases along a move at ANY
  i in Div (VI.3.2), so the minimality of minDiv is not used; and only
  "det W_(1,delta)(Q) is a unit" is needed (a(Q) unit gives the same
  regularity), so no sorting of the monomials into strata: the column
  operations of the strata are done level by level, each level a product
  by I + Lambda with Lambda^2 = 0 (unit determinant by det-mul), ending at
  a permutation matrix (`SquareRows.Over.perm-unit`).
* (S5) VII.2.3 is II.4.1 (both halves checked, resultant-bezout) plus the
  bridge vectors <-> A[X] (`Bridge.Over.fwd`, `back`), as in
  resultant-saturation's README ("How sat combines with II.4.1").

Plan, bottom up (sizes in lines of .seg, estimated from comparable files):

| step | [QT] | content | status / size |
|---|---|---|---|
| 1 | V.2.1, V.5.1 (decomposition) | minDiv (least element of Div), unique; in degree delta, X^b = X^(D-1) or minDiv(X^b) exists | **done** (`MinDiv`, 90) |
| 2 | V.2.2, V.5.1, V.5.2 i, iv | the minDiv column of each row X^alpha /= X^(D-1) (Encode.enc1 at quot), rows in SquareRows.Pivot order; omega := pure_c; Cramer (S1); a := omega(X^(D-1)); omega = h_c omega_res | ~120 |
| 3 | VI.1.1 | circular system over any k (coefficient vectors, cyclic successor from `Shift.sh`), Q_i(1) = 0; column of S_delta(Q) at X^gamma e_i is e_(gamma + d_i e_i) - e_(gamma + c_i e_i + e_(i+1)) | **done** (`Circular`, 120) |
| 4 | VI.3.1, VI.3.2 | height of a monomial of degree delta, in N: T_j = sum_(k after j) alpha_k + sum_(k <= j) c_k, H0 = sum_j (max T - T_j); a move at i in Div lowers H0 by one | **done** (`Height`, 380) |
| 5 | VI.2.2, VI.4.1 | det W_(1,delta)(Q) (= a(Q)) is a unit (S4) | ~250 |
| 6 | I.3.1 | McCoy in a tower: f(xi) a unit (xi in k^m) gives f regular, one variable at a time by PolyRegular | ~150 |
| 7 | VII.2.2 | specialisation ev_Q : A[X] -> k (TowerEval), ev_Q(P_i) = Q_i(1) = 0; a(Q) unit gives a regular in A and modulo <P>^sat (S3, Localised.reach/inj, step 6) | ~200 |
| 8 | VII.2.3, VII.2.4 | a regular in A and modulo <P>^sat gives a B_delta-regular (S5) | ~120 |
| 9 | X.4.1 (generic) | omega_res(G) F - omega_res(F) G in Im S_delta (S2); needs omega_res linear (`form` is linear) | ~80 |
| 10 | XII.1.1 (generic) | omega_res(nabla) F in <P, nabla>_delta; omega_res(nabla) X_i F in <P>; Res in <P>^sat (X_k^(delta+1) Res in <P>) | ~100 |
| 11 | X.4.1, XII.1.1 (any P) | specialisation from the generic system, once Res(P) := phi_P(Res_gen) is defined (A3, another worker): images of Im S_delta are in Im S_delta(P) | ~80 |

Honest total: about 1450 lines after step 1; steps 1, 3, 4 are done
(about 590 lines), about 1100 remain, i.e. two to four sessions; step 5
(~250) and steps 6-7 (~350) are independent and can go in parallel.  Steps 2, 8, 9, 10 are short once their inputs exist.

## 4. Statements checked

| [QT] | statement | declaration |
|---|---|---|
| V.2.1 | minDiv(X^b): an i in Div(X^b) with b_j <= c_j for every j before i | `MinDiv.Format.MinDiv` (`min-index`, `min-in`, `min-least`) |
| V.2.1 | Div(X^b) is empty or minDiv(X^b) exists; minDiv is unique | `MinDiv.Format.min-div`, `unique` |
| (search) | least witness of a decidable alternative on Fin n | `MinDiv.first` |
| V.5.1 | in degree delta: X^b = X^(D-1) or X^b in J_1 (minDiv exists); X^(D-1) is not in J_1 | `MinDiv.Format.at-delta`, `mouton-no-min` |
| VI.1.1 | the circular system Q_i = X_i^(d_i) - X_i^(c_i) X_(i+1) over any ring k (X_(n+1) = X_1) | `Circular.Over.Qc`, `Q` (cyclic successor `Height.next`) |
| VI.1.1 | Q_i(1) = 0 | `Circular.Over.one-zero` |
| VI.2.1 | the column X^g e_k of S(Q) is e_(g + d_k e_k) - e_(g + c_k e_k + e_(k+1)), i.e. e_alpha - e_alpha' with alpha' the move of alpha | `Circular.Over.col-Q`, `row1`, `row2` |
| VI.3.1 | the height, in N: T_j(alpha) = sum_(k after j) alpha_k + sum_(k <= j) c_k, H0 = sum_j (max T - T_j) | `Height.Tm`, `Hm` (`Hgt` on any f : Fin n -> N) |
| VI.3.2 | alpha of degree delta, i in Div(alpha), alpha' the move at i: H0(alpha') + 1 = H0(alpha) | `Height.Format.Move.result` |
| (lemmas) | the move adds [k after j] to T_j (`tm-move`); raising a non-maximal entry lowers H by one (`Raise.result`); H(f + 1) = H(f) (`shift`); i in Div makes T_i non-maximal (`Format.steep`) | `Height` |

## 5. Gaps

* Steps 2 and 5-11 of the plan (above).  Step 4 does not prove "H0 = 0
  only at X^(D-1)": the route needs only the decrease along a move (a
  row in J_1 has a move by `MinDiv.at-delta`), so induction on H0
  terminates.
* minDiv uses the order of Fin n (inl's first), the book's order up to the
  renumbering of resultant-dominant; V.2.3 says the choice is arbitrary,
  and the route uses only "minDiv(X^b) is in Div(X^b)".

## Notes on the text

none.  (Checked: X.4.1 and its proof, m.txt 22693-22701; XII.1.1 and its
proof, 27561-27581; V.2.1-V.2.2, 11394-11429; V.5.1-V.5.2, 12264-12592;
VI.1.1, 14048-14066; VI.2.1-VI.4.1, 14283-14700; VII.2.1-VII.2.4,
17805-17880; VII.3.1, 17927-17960.)
