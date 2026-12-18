# resultant-mccoy/: [QT] I.3.1 in a polynomial tower, VII.2.1-VII.2.4 (plan steps 6-8 of ../resultant-cramer)

Reference [QT]: C. Quitté, C. Tête, *Une approche combinatoire pour le
fondement du résultant multivarié* (arXiv:2308.12232); line numbers are
those of the pdftotext file m.txt.  I.3.1 at 2289, VII.2.1 at 17805,
VII.2.2 at 17843 (proof 17849-17859), VII.2.3 at 17865 (proof 17867-17874),
VII.2.4 at 17876, VII.3.1 at 17927 (proof 17940-17944).

Check: `cd unit && timeout 55 ./segc sag/resultant-mccoy all` (285 modules,
0 failed, about 10 s from a stopped server; the owned modules
`TowerMcCoy`, `RegularSat`, `BdeltaRegular` take 0.05, 0.05, under 0.7 s,
every declaration at most 0.01 s).

Assumptions: the Theory parameters of `All.seg` (function extensionality
`fe`, univalence for propositions `propUA`, replacement `images`,
`surjections`), the same as the linked directories.  No new axioms, no
univalence.

Files.  Every committed file of `../resultant-cramer` is linked read-only:
its own links are copied (to `../resultant-delta`, `../resultant-saturation`,
`../resultant-bezout`, `../cffr`, ..; note `Saturation.seg` is
resultant-bezout's II.4.1 and `SaturationGeneric.seg` is
resultant-saturation's VII.1.3), its owned files `MinDiv`, `Height`,
`Circular` are linked as `../resultant-cramer/*.seg`.  `All.seg` is the
committed `All.seg` of resultant-cramer plus the owned files.  Owned files:
`TowerMcCoy`, `RegularSat`, `BdeltaRegular`.

## Statements checked

| [QT] | statement | declaration |
|---|---|---|
| (tower) | evaluation of D[T_1..T_q] at xi in D^q, one variable at a time; identity on D, T_k -> xi_k, c T^a -> c at xi = 1 | `TowerMcCoy.ev`, `ev-incl`, `ev-var`, `ev-mono-one` |
| I.3.1, one variable, "primitif par valeur" | f in D[T], f(c) regular in D => f regular in D[T] (c(f) faithful, then cffr PolyRegular) | `TowerMcCoy.Step.step-reg` (`kill-ev`) |
| **I.3.1, "primitif par valeur"** | f in D[T_1..T_q], f(xi) regular in D => f regular in D[T] | **`TowerMcCoy.mccoy`** |
| (rings) | a unit is regular; a ring map preserves finite sums, kills the ideal of generators it kills | `TowerMcCoy.unit-reg`, `hom-sum`, `hom-ideal` |
| VII.2.2 setting | phi = evQ o ev1 : A[X] -> k (a_(i,g) -> q_(i,g), X -> 1); phi(P_i) = Q_i(1) = 0, phi kills <P>, phi(X_j) = 1 | `RegularSat.Over.evQ`, `ev1`, `phi`, `phi-P`, `phi-ideal`, `phi-X` |
| I.3.1 as used in VII.2.2 | a in A with a(Q) regular is regular in A; x in A[X] with phi(x) regular is regular in A[X] | `RegularSat.Over.a-reg`, `phi-reg` |
| VII.2.1 (generic P) | y zero in every B_(x_j) is in <P>^sat; x regular on every B_(x_j) is regular on A[X]/<P>^sat | `RegularSat.Over.injects`, `fact` |
| VII.2.2 proof, one j | phi(x) regular: X_j^e x y in <P> gives X_j^M y in <P> for some M | `RegularSat.Over.Local.result` |
| **VII.2.2** | generic P, Q over k with Q(1) = 0, a in A with a(Q) regular: a regular in A, and a y in <P>^sat => y in <P>^sat | **`RegularSat.Over.Theorem.regular`, `Theorem.regular-sat`** (for x in A[X]: `mod-sat`) |
| VII.2.2, book's hypothesis a(Q) = 1 | the same | `RegularSat.Over.TheoremOne.T` |
| VII.2.3, on forms | P regular (degrees c_i + 1), a regular in A and on A[X]/<P>^sat, F in A[X]_delta, a F in <P> => F in <P> | `BdeltaRegular.Lemma.form` (proof `Form`) |
| **VII.2.3** (B_delta-regular, on vectors) | a y in Im S_delta => y in Im S_delta | **`BdeltaRegular.Lemma.bdelta`** |
| **VII.2.4** | generic P, Q(1) = 0, a(Q) regular: a is B_delta-regular | **`BdeltaRegular.Corollary.bdelta`** (also `Corollary.TH`, `Corollary.LM`) |
| VII.3.1 item 1, as reformulated in its proof | the same at the circular system Q of VI.1.1 | `BdeltaRegular.AtCircular.CO` |

## What step 9 (X.4.1, generic) consumes

Setting of step 9: k = `K` (with `setK`), n = T + 1, degrees c_i + 1, the
generic system `G = Generic.Over[K,setK,suc T,\ i -> suc (c i)]` (A = `G.CR`,
P = `G.av`), and the Sylvester map at delta of
`RS = Resultant.Over[G.CR,G.setCR,T,c,G.av,G.generic]`: `RS.S : Mat RS.k1
RS.kd` (= `Strand.Over.Forms.sylvester delta`), images
`StrandExact.Over[G.CR,suc T].InImage RS.k1 RS.kd RS.S y`.

1. The scalar a = omega(X^(D-1)) = det W_(1,delta)(P) in `G.CR.R`.
2. The circular system and its specialisation:
   `CQ = Circular.Over[K,setK,T,c]`,
   `evQ = RegularSat.Over[K,setK,suc T,\ i -> suc (c i),CQ.Q,CQ.one-zero].evQ
   : RingHom.Hom G.CR K` (a_(i,g) |-> Q_(i,g), `evQ-av`).
3. Hypothesis to supply (from step 5): `h : TE.Reg[(K,setK)].RI.RegI
   TE.Reg[(K,setK)].RI.zeroI (evQ.1 a)`; from a unit,
   `TowerMcCoy.unit-reg (K,setK) (evQ.1 a) v hv` with `hv : v (evQ.1 a) = 1`.
   Step 5 computes det W_(1,delta)(Q) over k; the identification
   evQ(det W_(1,delta)(P)) = det W_(1,delta)(Q) (a ring map commutes with
   det, entrywise evQ(entry of S(P)) = entry of S(Q) by `evQ-av`) is not
   in this directory.
4. The statement used by (S2):
   `BdeltaRegular.AtCircular[K,setK,T,c,a,h].CO.bdelta y hy :
   InImage RS.k1 RS.kd RS.S y` for `hy : InImage RS.k1 RS.kd RS.S (\ j ->
   G.CR.mul a (y j))`.  (`CO.LM.RS` is that `RS`.)  For any other Q with
   Q(1) = 0: `BdeltaRegular.Corollary[K,setK,T,c,qv,q1,a,h].bdelta`.
5. Also available: a regular in A (`CO.TH.regular`), and regular on
   A[X]/<P>^sat (`CO.TH.regular-sat`, SaturationGeneric's `Sat`).

## Gaps

* I.3.1 is formalised in the form "f(xi) regular => f regular" (enough for
  "primitif par valeur", the only form VII.2.2 uses), not as "c(f)
  faithful => f regular" for several variables (for one variable it is
  cffr `PolyRegular`).
* VII.2.1 and VII.2.2 for the generic system only (the reading of B_(x_j)
  and <P>^sat of `SaturationGeneric`); VII.2.1 for any P is not stated.
* VII.2.3 for n >= 1 forms of degrees >= 1 (the setting of
  resultant-bezout's II.4.1, `Saturation.Over`); the hypothesis "a regular
  on A[X]/<P>^sat" is used in the form "Sat(a y) => merely Sat(y)".
* VII.2.5 (B_d-regularity for d /= delta) and VII.3.1 items 2-5 are not
  attempted (not used by X.4.1, see ../resultant-cramer/README.md).
* Deliberate generalisation: the hypothesis a(Q) = 1 is weakened to "a(Q)
  regular in k" (the book's form is `TheoremOne`; a unit by `unit-reg`).

## Notes on the text

none.  (Checked: I.3.1 and the remark after it, m.txt 2266-2291; VII.2.1,
17805-17811; VII.2.2 and its proof, 17843-17859, including
a'(Q, 1) = 1 from Q_i(1) = 0; VII.2.3 and its proof, 17865-17874;
VII.2.4, 17876; VII.3.1 and the reformulation in its proof, 17927-17944.)
Deliberate reformulations: no quotient or localised rings (as in
resultant-saturation); A'_j[X] is replaced by the elements fixed by
Localised's sigma, and "a'/X_j^e regular in A'_j[X]_(X_j)" by "a' regular
in A[X]" (McCoy in A[X], which is all the proof needs).
