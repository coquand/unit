# resultant-normal/: [QT] X.1.1, the normalisation of the MacRae generators of the generic system

Reference [QT]: C. Quitté, C. Tête, *Une approche combinatoire pour le
fondement du résultant multivarié* (arXiv:2308.12232); line numbers are
those of the pdftotext file m.txt.  X.1.1 at 21635 (proof 21664-21712),
IX.3.1 at 20877 (proof 20881-20907), XI.2.1 at 26317.


## Route (measured before coding)

The book (proof of X.1.1 i): over k = Z the units of Z[a] are +-1; the
specialisation a_(i,gamma) -> 0 (the generic system -> p X^D) sends a
generator R of R(B_d) to +-p^dh because "the MacRae invariant
specialises" (IX.3.1) and R(B_d(p X^D)) = (p^dh) (IV.1.1); change R to
-R; then base change Z -> k.

Here, for any commutative ring k, with no passage through Z:

1. phi : k[a] -> k[p], a_(i,gamma) |-> p_i [gamma = d_i e_i] (TowerEval.eval),
   and its section iota : k[p] -> k[a], p_i |-> a_(i, d_i e_i), phi iota = id.
2. phi applied entrywise to the strand K_(.,d)(P_gen) is the strand of p X^D
   (HomBase: f commutes with sums, the Kronecker symbols and signs, hence
   with the Koszul differentials, and with minors).
3. IX.3.1, first proof, at the last two maps of the complex (CayleySpec):
   with the factorisation (Cor. 8.5) of the generic strand, the h_c of the
   last map (minors(S_d) = h_c det) generate an ideal containing the
   minors of the penultimate map; over k[p], the minors of the
   penultimate map of the strand of p X^D have Gr >= 2 (that strand is a
   resolution), so Gr(phi(h)) >= 2 and phi(det) is a strong gcd of the
   maximal minors of S_d(p X^D).
4. Strong gcds are associated (I.5.7): phi(det) = p^dh u, u a unit of
   k[p] (p^dh from resultant-generic, IV.1.1 v over k[p]).
5. R_d := iota(u^(-1)) det is a strong gcd of the generic minors with
   phi(R_d) = p^dh; any other such R' is R_d w with w a unit, phi(w) = 1.

Input for 3: the standard system p X^D is a regular sequence (degreewise,
StrandExact.RegSeq) over k[p].  The book uses it without proof (II.1.5's
proof, m.txt 4593-4594: "La suite (p_1 X_1^d_1, .., p_n X_n^d_n) est
régulière").  It is proved here (StdRegular) by the w-trick of the book's
proof of II.1.4 (m.txt 4581-4585) with no other coefficients:
(1) in the tower k[p][X], p_1^(d_1+1), .., p_n^(d_n+1), X_1 - p_1, ..,
X_n - p_n has one element per indeterminate, each with a coefficient 1 in
its last indeterminate, so it is regular (Elementary.tower); (2) all are
homogeneous of positive total degree, so I.3.4 moves the powers to the end;
(3) modulo <X - p>, p_i^(d_i+1) = p_i X_i^(d_i), so X - p, p X^D is regular;
(4) I.3.4 moves X - p to the end, I.3.3 i keeps p X^D; Bridge.regseq reads
it degreewise.  Normalised.Main instantiates Normal.Main with it: X.1.1 i
holds with no hypothesis.

Unicity among homogeneous generators (HomUnique), with k[a] graded by the
total degree (GradedTower): if R1, R2 are generators of R(B_d),
homogeneous of the same degree, with phi(R1) = phi(R2) = p^dh, then
R2 = R1 w with w a unit (I.5.7); w is homogeneous of degree 0 (R1 regular:
the components of degree > 0 of w are killed by R1); p^dh phi(w) = p^dh,
so phi(w) = 1; iota phi is the identity on k, hence on the elements of
degree 0, which are the constants (induction on the tower); so
w = iota(phi(w)) = 1.

## Statements checked

| [QT] | declaration |
|---|---|
| X.1.1 i, existence: R(B_d) = (R_d), R_d a strong gcd of the maximal minors of S_d (generic system, any k) | `Normal.Main.Rd`, `Normal.Main.strong`, `Normal.Main.macrae` |
| X.1.1 i, normalisation: R_d specialises to p^dh = p_1^dh_1 .. p_n^dh_n | `Normal.Main.phi-Rd` |
| X.1.1 i, unicity: a generator R' with phi(R') = p^dh is R_d w, w a unit, phi(w) = 1 | `Normal.Main.Unique.value`, `.w-unit`, `.phi-w` |
| IX.3.1 (first proof, last two maps), for any ring map | `CayleySpec.Spec.Depth.result`, `CayleySpec.Spec.DetSpec.strong` |
| phi(Cayley det of generic strand) is a strong gcd of the minors of S_d(p X^D) | `Normal.Main.phi-det-strong` |
| phi(det) = p^dh u, u unit (I.5.7) | `Normal.Main.assoc` |
| the strand of P_gen specialises to that of p X^D | `Specialise.Over.Strands.Ml-map` |
| phi iota = id | `Specialise.Over.phi-iota` |
| a unit multiple of a strong gcd is one | `Normal.UnitMul.result` |
| II.1.5 proof (m.txt 4593): p_1 X_1^d_1, .., p_n X_n^d_n is a regular sequence of k[p][X] (book's sense, I.3.2), any k, any degrees | `StdRegular.Over.regular` |
| the same, degreewise (Normal's hypothesis RegStd) | `StdRegular.Over.regseq` |
| the form P_i = p_i X_i^(d_i) of Standard is p_i X_i^(d_i) in k[p][X] | `StdRegular.Over.form-std` |
| **X.1.1 i, no hypothesis**: R(B_d) = (R_d), phi(R_d) = p^dh, unicity up to w (any k) | `Normalised.Main.macrae`, `Normalised.Main.phi-Rd`, `Normalised.Main.N.Unique` (`N` = `Normal.Main` at `reg = StdRegular.Over.regseq`) |
| **X.1.1 i, unicity (corrected)**: two generators of R(B_d), homogeneous of the same total degree, with phi = p^dh, are equal (any k) | `HomUnique.Main.Unique.result` |
| (graded rings) g homogeneous of degree e and regular, g w homogeneous of degree e => w of degree 0 | `HomUnique.Cofactor.result` |
| (polynomial towers) ring maps agreeing on D agree on the elements of degree 0 of D[x_1..x_M] | `HomUnique.agree0` |

Here d is any degree (the layout parameter `a`, d = a + delta + 1),
n = T + 1 forms of degrees c_i + 1, k any commutative ring with
no hypothesis on k (a commutative ring whose carrier is a set).

Check: `cd unit && timeout 55 ./segc sag/resultant-normal all`
(231 modules, 0 failed; the owned modules HomBase 0.03 s, CayleySpec
0.10 s, Specialise 0.12 s, Normal 0.19 s, StdRegular 0.07 s, Normalised
0.00 s, HomUnique 0.08 s).

Assumptions: the Theory parameters fe, propUA, images, surjections of
All.seg; no new axioms, no univalence.  `Normal.Main` takes
`reg : At.RegStd` (p X^D regular over k[p]); it is discharged by
`StdRegular.Over.regseq`, so `Normalised.Main` and `HomUnique.Main` have
no hypothesis besides k a commutative ring whose carrier is a set.

## Gaps

* X.1.1 i, homogeneity of R_d in P_i of weight dh_i (existence of a
  homogeneous generator): not formalised.  Over a non-reduced k the
  constructed R_d need not be homogeneous (R_d = iota(u^-1) det, where the
  Cayley determinant det comes from an arbitrary factorisation of Cor. 8.5
  and is determined only up to a unit of k[a]).  What is missing is a
  homogeneous generator: the book gets it from k = Z (units +-1, and a
  divisor of a homogeneous element of Z[a] is homogeneous) and base change
  Z -> k; neither Z[a] nor these two facts are formalised here.  An
  alternative would be the explicit Cayley determinant as a quotient of
  homogeneous regular minors (then `HomUnique.Cofactor` gives
  homogeneity).  So the corrected unicity is proved as "at most one"
  (`HomUnique.Main.Unique`); with a homogeneous generator R of degree e
  it reads "R is the unique homogeneous generator of degree e with
  phi(R) = p^dh".
* The book's first step (the maximal minors of S_d are homogeneous in P_i
  of weight the number of columns in P_i) and the regularity of
  det W_(1,d) are not formalised (not needed for what is proved).
* Homogeneity is the total degree in all the generic coefficients
  (GradedTower), not the multi-degree (weight in each P_i separately): no
  multigrading of k[a] is formalised.  A generator homogeneous of weight
  dh_i in each P_i is homogeneous of total degree sum dh_i, so unicity for
  the total degree implies unicity for the book's multi-homogeneity.
* k reduced (the book's form, unicity among all generators): not
  formalised; it needs "a unit of a polynomial ring over a reduced ring is
  a constant" (then w in k^x and phi(w) = 1 give w = 1).
* X.1.1 ii (and the last sentence of i): the normalised omega_res at
  degree delta (specialising to p^(dh-1) (X^(D-1))*) is not formalised;
  the pieces are Critical.Main.Reg.omega-res (generic) and
  CriticalForms (standard), but the vector analogue of CayleySpec.DetSpec
  is not written.

## Notes on the text

* X.1.1 i (m.txt 21641-21642, proof 21670-21676): "un unique générateur Rd
  contenant le monôme p^dh" and "tout générateur de R(Bd) ... est homogène
  en chaque Pi" are false when k is not reduced: for k = Z/4,
  v = 1 + 2 a_(1,gamma) is a unit of k[a], vR_d is a generator, not
  homogeneous, still has coefficient 1 at p^dh and the same
  specialisation.  Correct: R_d is the unique homogeneous generator with
  coefficient 1 at p^dh (for a generator homogeneous of weight dh_i in each
  P_i, "coefficient 1 at p^dh" and phi(R) = p^dh are the same, since phi(R)
  is then c p^dh); unicity holds even among generators homogeneous of one
  common total degree, normalised by phi(R) = p^dh (`HomUnique.Main.Unique`, any
  k); the book's form (unique among all generators) holds for k reduced.
  In general a generator is unique up to a unit w with phi(w) = 1
  (`Normal.Main.Unique`).
* The inference of m.txt 21672-21673 ("tout générateur de R(Bd), en tant
  que diviseur de det W1,d, est homogène") needs k to be a domain, not
  only reduced: over k = Z x Z, (a, 1) divides the homogeneous regular
  element (a, a) = (a, 1)(1, a) of k[a] and is not homogeneous.  (For k
  reduced the conclusion still holds, the units of k[a] being constants,
  once a homogeneous generator is known, e.g. by the book's passage
  through Z.)
* II.1.5 (m.txt 4593-4594) uses without proof that p_1 X_1^d_1, ..,
  p_n X_n^d_n is regular; not a correction: it is true for any k and is
  proved here (`StdRegular`) by the w-trick of II.1.4.
* Deliberate reformulation (not a correction): no passage through Z; the
  sign choice +-1 is replaced by iota(u^-1).
