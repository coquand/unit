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

## Existence of a homogeneous generator (route chosen before coding)

Two routes were measured.  (b), the book's: over Z the units of Z[a] are
+-1 and a divisor of a homogeneous element of the domain Z[a] is
homogeneous, then base change Z -> k.  Nothing of it exists in the
library (no ring Z, no "Z[a] is a domain", no units of Z[a]), so it would
be a development of its own.  (a), the explicit Cayley determinant: the
factorisation of Cor. 8.5 can be chosen homogeneous, with only the
library's graded rings (Graded, GradedTower) and the exterior model.  (a)
was chosen.  Proof (any k):

1. Every entry of a map of the strand of P_gen is homogeneous of degree 1
   in the generic coefficients (sum_i sum_g eps_i(I) a_(i,g) [face = y]:
   signs and Kronecker symbols have degree 0) (HomExterior.diff).
2. A stage of Cor. 8.5 (alpha regular, beta, ∧^p(A) = beta alpha^T) is
   homogeneous when alpha, beta have degrees a, b with a + b = p
   (HomCayley.Degrees).  The top stage has degrees 0, 0.  At the next map
   B (Lemma 8.4): bhat = unstar(beta) has degree b, B_K = bhat_K gamma,
   and B_K has degree q = #K (a product of q columns of degree 1), so
   bhat_K gamma_J has degree q for every K (bhat_K = 0 for #K /= q).  As
   bhat is a regular family of elements of degree b (HomGraded.Fam): if
   q = b + b', gamma has degree b'; otherwise gamma = 0, and gamma regular
   gives 1 = 0, where every element has every degree.  The same at the
   last map: the Cayley determinant det1 = top(gamma) is homogeneous of
   some degree e (HomCayley.Chain, Det).  These stages are built along with
   the chain (no claim about Normal's chain is needed).
3. det1 and Normal's generator R_d^0 are strong gcds of the maximal minors
   of S_d, so R_d^0 = det1 w with w a unit (I.5.7).  Put
   R_d := iota(phi(w)) det1: a unit multiple of det1, so a generator, and
   phi(R_d) = phi(w) phi(det1) = phi(R_d^0) = p^dh (phi iota = id).
4. phi and iota keep degrees (HomGraded.keeps: a ring map out of a
   polynomial tower keeps degrees when it does on k and sends every
   indeterminate to degree 1: phi(a_(i,g)) = p_i [g = d_i e_i],
   iota(p_i) = a_(i, d_i e_i)), and p^dh has degree D = dh_1 + .. + dh_n
   (HomGraded.prod-hom).  phi(det1) has degree e and is regular (a factor
   of p^dh = phi(det1) phi(w)); by HomGraded.Fam, if D = e + b then phi(w)
   has degree b and R_d has degree b + e = D; if e > D then phi(w) = 0,
   p^dh = 0, 1 = 0 and R_d has every degree.  So R_d is homogeneous of
   degree D (HomExists.Main.Rd-hom), and by HomUnique it is the only
   generator homogeneous of degree D with phi = p^dh.
5. (with XI.1.1) R(B_d) = R(B_d') (resultant-main, GenericXI13), D and
   p^dh do not depend on d, so R_d' = R_d w with w of degree 0 and
   phi(w) = 1, i.e. w = 1: R_d = R_d' (HomIndependence.Over.At.result).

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
| **X.1.1 i, existence (homogeneity)**: R(B_d) = (R_d) with R_d homogeneous of total degree D = dh_1 + .. + dh_n in the generic coefficients and phi(R_d) = p^dh (any k) | `HomExists.Main.macrae`, `HomExists.Main.strong`, `HomExists.Main.Rd-hom`, `HomExists.Main.phi-Rd` (`D` = `HomExists.Main.D`) |
| **X.1.1 i, characterisation**: R_d is the only generator homogeneous of degree D with phi = p^dh (any k) | `HomExists.Main.unique` |
| **X.1.1 i with XI.1.1**: R_d = R_d' for d, d' >= delta + 1 (equality) | `HomIndependence.Over.At.result` |
| Cor. 8.5 with degrees: a homogeneous factorisation of a complex whose maps have entries of degree 1; its Cayley determinant is homogeneous | `HomCayley.Over.Chain.Res.stage`, `.final`, `HomCayley.Over.Det.det-hom` |
| the Cayley determinant of the generic strand is homogeneous and a strong gcd of the minors of S_d | `HomExists.Main.det1-hom`, `HomExists.Main.det1-strong` |
| the entries of the Koszul differentials of a system of forms with coefficients of degree 1 have degree 1 | `HomExterior.Over.OnStrand.Forms.diff` |
| (graded rings) cofactor of a regular homogeneous family, any degrees | `HomGraded.Over.Fam.Le.result`, `HomGraded.Over.Fam.Gt.result` |
| (polynomial towers) a ring map keeps degrees when it does on D and sends the indeterminates to degree 1 | `HomGraded.keeps` |
| phi, iota keep the total degree; p^dh has degree D | `HomExists.Main.phi-keeps`, `.iota-keeps`, `.pdh-hom` |

Here d is any degree (the layout parameter `a`, d = a + delta + 1),
n = T + 1 forms of degrees c_i + 1, k any commutative ring with
no hypothesis on k (a commutative ring whose carrier is a set).

Check: `cd unit && timeout 55 ./segc sag/resultant-normal all`
(277 modules, 0 failed, 11 s; the owned modules HomBase 0.03 s,
CayleySpec 0.10 s, Specialise 0.12 s, Normal 0.19 s, StdRegular 0.07 s,
Normalised 0.00 s, HomUnique 0.09 s, HomGraded 0.03 s, HomExterior
0.02 s, HomCayley 0.03 s, HomExists 0.19 s, HomIndependence 0.15 s).
Linked for HomIndependence: resultant-main's GenericXI13 and its
dependencies (Wiebe, Fitting, DegreeStep, Saturation, Bezout, XI13, ...),
with the same targets as in ../resultant-main; ExteriorWeight from
../resultant-bezout.

Assumptions: the Theory parameters fe, propUA, images, surjections of
All.seg; no new axioms, no univalence.  `Normal.Main` takes
`reg : At.RegStd` (p X^D regular over k[p]); it is discharged by
`StdRegular.Over.regseq`, so `Normalised.Main` and `HomUnique.Main` have
no hypothesis besides k a commutative ring whose carrier is a set; so
have `HomExists.Main` and `HomIndependence.Over` (GenericXI13.Over has
no hypothesis either).

## Gaps

* X.1.1 i, homogeneity in each P_i separately (weight dh_i in P_i): not
  formalised; R_d is proved homogeneous for the total degree (degree
  sum dh_i).  The Cayley-chain argument does not carry over cheaply: for
  the weight in one P_i, an entry of an inner Koszul differential (from
  X^alpha e_I to X^beta e_J) has weight [i in I] - [i in J], which is not
  constant on columns, so the stages are not homogeneous in the sense of
  HomCayley.Degrees; it needs weights of the form u(column) - v(row), with
  integer degrees.  No multigrading of k[a] is formalised either.
* The book's first step (the maximal minors of S_d are homogeneous in P_i
  of weight the number of columns in P_i) and the regularity of
  det W_(1,d) are not formalised (not needed for what is proved).
* Homogeneity is the total degree in all the generic coefficients
  (GradedTower).  A generator homogeneous of weight dh_i in each P_i is
  homogeneous of total degree sum dh_i, so unicity for the total degree
  (HomExists.Main.unique) implies unicity for the book's multi-homogeneity.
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
  k), and such a generator exists, of total degree sum dh_i
  (`HomExists.Main`, any k); the book's form (unique among all generators) holds for k reduced.
  In general a generator is unique up to a unit w with phi(w) = 1
  (`Normal.Main.Unique`).
* The inference of m.txt 21672-21673 ("tout générateur de R(Bd), en tant
  que diviseur de det W1,d, est homogène") needs k to be a domain, not
  only reduced: over k = Z x Z, (a, 1) divides the homogeneous regular
  element (a, a) = (a, 1)(1, a) of k[a] and is not homogeneous.  (For k
  reduced the conclusion still holds, the units of k[a] being constants,
  once a homogeneous generator is known: `HomExists.Main.Rd`.)
* II.1.5 (m.txt 4593-4594) uses without proof that p_1 X_1^d_1, ..,
  p_n X_n^d_n is regular; not a correction: it is true for any k and is
  proved here (`StdRegular`) by the w-trick of II.1.4.
* Deliberate reformulation (not a correction): no passage through Z; the
  sign choice +-1 is replaced by iota(u^-1) (Normal), and the homogeneity
  of a generator, which the book gets over Z from "a divisor of the
  homogeneous det W_(1,d) is homogeneous" (m.txt 21672), comes from a
  homogeneous choice of the factorisation of Cor. 8.5 (HomCayley) and the
  normalisation iota(phi(w)) det1 (HomExists).
