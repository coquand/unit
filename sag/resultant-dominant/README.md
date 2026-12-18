# resultant-dominant/: [QT] I.7.1, XI.1.4, XI.1.3 (Gr F_0(G_(d+1)) >= 2)

Reference [QT]: C. Quitté, C. Tête, *Une approche combinatoire pour le
fondement du résultant multivarié* (arXiv:2308.12232); line numbers are
those of the pdftotext file m.txt.  I.7.1 at line 3852, II.1.2 (covering
systems) at 4503, the system Q at 26000, XI.1.3 at 26003, XI.1.4 at 26064,
proof of XI.1.3 at 26210.

Target: the hypothesis `Form.XI13 a` of `sag/resultant-degree`
(`DegreeStep.seg`): the maximal minors of W = [mult | S_(d+1)], the
presentation of G_(d+1) = A[X]_(d+1)/<l, P>_(d+1), have Gr >= 2, for
d = delta + a.

Check: `./segc sag/resultant-dominant all` from the `unit` root (238
modules, 0 failed, about 7.0 s from a stopped server; the owned modules
take 0.05 s (`Dominant`), 0.01 s (`ExteriorNear`), 0.02 s (`Triangular`),
0.01 s (`MonomialOrder`), 0.07 s (`Shift`), 0.04 s (`SystemQ`), 0.17 s
(`XI13`), 0.01 s (`Instance`)).

Assumptions: the Theory parameters of `All.seg`, the same as
`sag/resultant-degree`: function extensionality `fe`, univalence for
propositions `propUA`, replacement (`images`, `surjections`).  No new
axioms, no univalence.  Library files are relative links (read-only) to
`../resultant-degree` (all its files, including its owned `DegreeStep`,
`ExactSequence`, `FittingScaled`), `../resultant-regular` (`Graded`,
`GradedTower`, `Lists`, `RegList`), `../resultant-generic` (`Coprime`,
`SlotGrade`, `Generic`), `../resultant-standard` (`StandardMinors`,
`Weight`) and `../resultant-bezout` (`ExteriorWeight`).  Owned files:
`Dominant`, `ExteriorNear`, `Triangular`, `MonomialOrder`, `Shift`,
`SystemQ`, `XI13`, `Instance`.

## Route

The book's route, with one change of presentation: "polynomial ring
R[U] with its total degree" is replaced by any N-graded ring
(`Graded.Graded`: components pr_d, separated and bounded), and "the
dominant homogeneous component" by the relation `Dominant.Over.Near k x x'`
(deg x, deg x' <= k and x_k = x'_k).

* I.7.1 is proved in the book's form, by the book's two inductions
  (`Dominant`, informal proof in the file comment).
* "The dominant component of det W(P) is det W(Q)" (XI.1.4 iii): Near is
  closed under 0, +, -, 1 and products (weights add), hence passes to
  determinants with column weights (`ExteriorNear`, from the exterior
  algebra model of the determinant).  Columns of S have weight 1, columns
  of mult (Kronecker entries 0, 1) weight 0.
* XI.1.4 i, ii: triangular determinants (`Triangular`) for the order of
  the monomial list (`MonomialOrder`: Before, the lexicographic order from
  the last variable, is the order of `Monomials.dec`).
* Variables are numbered so that l is the last variable (the book's X_1);
  Q_i = p_i X_i^(d_i) + q_j X_(inl j)^(d_i) for i = sh j, the first Q_i
  = p_i X_i^(d_i) (`Shift`, `SystemQ`).  This is the book's system up to
  the renumbering X_i <-> X_(n+1-i) (MonomialOrder's order is the book's
  X_1 > .. > X_n up to the same renumbering).
* The choice of kappa in Div(alpha) need not be minDiv: any element of
  Div(alpha) gives the same triangularity (the comparison of X^alpha and
  X^alpha' only uses kappa = sh j).
* The final step (XI.1.3 proof): both determinants are maximal minors of
  W, and Gr >= 2 passes from two of the minors to all of them
  (`Lemma84.Enlarge`).

## Results

| [QT] | statement | declaration |
|---|---|---|
| I.7.1 | A N-graded, deg F <= f, deg G <= g, F_f regular, G_g regular modulo F_f: F regular, G regular modulo F | `Dominant.Over.I71.regular`, `Dominant.Over.I71.regular-mod` |
| I.7.1 (consequence used, I.5.2 iii) | the same hypotheses: Gr(F, G) >= 2 | `Dominant.Over.I71.grade` |
| (XI.1.4 iii, "composante homogène dominante" of a determinant) | columns related by Near with weights w_j: det M, det M' Near with weight sum w_j | `ExteriorNear.Over.det` |
| II.1.2 | P covers Q (each coefficient of P_i is the one of Q_i, or of degree 0 with the one of Q_i zero) | `SystemQ.Over.Covers` |
| (XI.1.4 iii, columns) | P covers Q: each entry of a column of S(P) is Near 1 to the one of S(Q) | `SystemQ.Over.Degrees.near-col` |
| XI.1.4 i | W_1(Q) lower triangular, diagonal p_kappa; det W_1(Q) = prod p_kappa | `XI13.Over.At.lower1`, `diag1`, `det1Q` |
| XI.1.4 ii | W_2(Q') upper triangular, diagonal 1 or q_j; det W_2(Q') = prod (1 or q_j) | `XI13.Over.At.upper2`, `diag2k`, `det2Q` |
| XI.1.4 iii | P covers Q, p_i, q_j of degree 1, p_i regular, Gr(p_i, q_j) >= 2: (det W_1(P), det W_2(P')) is a regular sequence (I.7.1 applied: `I.regular`, `I.regular-mod`), so Gr >= 2 | `XI13.Over.At.Theorem.regular-sequence` (with `det1`, `det2`, `top1`, `top2`, `words`) |
| XI.1.3 (graded form) | under the same hypotheses, for every a: the maximal minors of W = [mult | S_(d+1)], d = delta + a, l = the last variable, have Gr >= 2, i.e. `Form[Xi (inr tt)].XI13 a` | `XI13.Over.At.Theorem.result` |
| XI.1.3 | A = R[p_1..p_n, q_1..q_(n-1)] over any ring R; every system P over A covering Q (e.g. Q itself, `q-covers`): `Form[Xi (inr tt)].XI13 a` for every a | `Instance.Over.System.Covering.xi13` |

Supporting lemmas: `Triangular.Over.lower-det`, `upper-det`;
`MonomialOrder.In.row-order`; `Shift.before-sh` (X^alpha' < X^alpha in
XI.1.4 i, ii), `Shift.delta-sh` (delta' <= delta, proof of XI.1.3);
`Instance.Over.gen-hom`, `const-hom` (the indeterminates have degree 1,
R has degree 0).

## Gaps

1. The generic system.  The book applies XI.1.3 to the generic system
   ("typiquement le jeu générique"), writing its coefficient ring
   k[all coefficients] as R[p, q] with R = k[the other coefficients].
   `Instance` proves XI.1.3 for systems over TrueGrade.ext (2n-1) R in
   the variables p, q.  The generic ring of `sag/resultant-regular`
   (`GenericRing`) adjoins all coefficients in its own order;
   identifying it with R[p, q], or grading it with weight 1 on the
   coefficients of Q and 0 on the others (GradedTower only grades with
   every indeterminate of degree 1; a step with an indeterminate of
   degree 0 is missing), is not formalised.  So XI13 is discharged for
   every system covering Q written over R[p, q], not yet for the generic
   system of resultant-regular as it is defined there.
2. l is the last variable `Xi (inr tt)` (the book's X_1 after the
   renumbering).  `DegreeStep.Over.Reg.Variable` accepts any variable;
   using the first variable instead would need the renumbering as a ring
   automorphism.
3. The other hypothesis of `DegreeStep` (`Inj`, [QT] VII.1.3 ii) is out
   of scope here.  I.7.2 was not needed and is not formalised.

## Notes on the text

None (no correction).  One remark: XI.1.3 (line 26010) lists the regular
sequence as (det W_(1,d+1)(P), det W_(1,d+1)(P')), XI.1.4 iii (line 26089)
as (det W_(1,d)(P'), det W_(1,d)(P)), and the end of its proof (line 26208)
in the first order again.  Both orders hold (Gr >= 2 is symmetric, and
the dominant components prod p, prod q are regular each modulo the
other); the formal statement uses the order of XI.1.3.
