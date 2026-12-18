# resultant-graded/: [QT] I.3.2 in A[X] gives the strand's regularity, hence II.6.1 and IX.5.2 for the book's regular sequences

Reference [QT]: C. Quitté, C. Tête, *Une approche combinatoire pour le
fondement du résultant multivarié* (arXiv:2308.12232).  Plan:
`../RESULTANT-DESIGN.md`, `../resultant-generic/README.md` ("Target 2",
steps 1-3).

Check: `./segc sag/resultant-graded all` from the `unit` root (206
modules, 0 failed, about 5.6 s; the owned modules take under 0.06 s each).

Assumptions: the Theory parameters of `All.seg`, the same as
`sag/resultant-strand`: function extensionality `fe`, univalence for
propositions `propUA`, replacement (`images`, `surjections`).  No new
axioms, no univalence.  Library files are relative links to `../cffr`,
`../resultant-strand` and `../resultant-standard` (read-only), exactly the
library of `sag/resultant-strand`.  Owned files: `ExpDivide`, `Tower`,
`Bridge`.

## Results

A[X] = A[X_1..X_n] is cffr's tower `TrueGrade.ext n (A, setA)` (the last
variable on top, as in `Monomials.Exp`).  A form of degree c with
coefficient vector Q is the element `Bridge.Over.form c Q` = sum over the
monomials gamma of degree c (listed by `Monomials.dec`) of Q_gamma X^gamma.
"a regular modulo <J>" and "x in <J>" are cffr's `TrueGrade.RegEl` and
`TrueGrade.InI` in the ring A[X].

| [QT] | statement | declaration |
|---|---|---|
| (setting) | A[X_1..X_n], the coefficient of X^alpha, c X^alpha, sum_i v_i X^(f_i) | `Tower.Over.coefE`, `monoC`, `iota` |
| | coefficients are additive; x = y iff all coefficients agree; coefficient of c X^alpha at beta is c [alpha = beta] | `Tower.Over.E-add`, `E-sum`, `E-ext`, `E-mono` |
| | coefficient of x c X^g: c coef_d(x) at g + d, 0 where X^g does not divide | `Tower.Over.E-shift`, `E-shift-zero`; summed form `Tower.Over.Shift.result` |
| | divisibility of monomials decidable | `ExpDivide.quot-dec` |
| I.3.2 | a_1..a_m regular in A[X]: each a_(k+1) regular modulo <a_1..a_k> | `Bridge.Over.Regular`; for forms `Bridge.Over.BookReg` |
| (A[X]_d = K_(0,d)) | coefficients on the monomial basis of A[X]_d and back: kappa (iota0 y) = y | `Bridge.Over.kappa`, `iota0`, `kappa-iota` |
| | Q times X^w, read on the basis, is the strand's multiplication (`Cone.mulcoef`) | `Bridge.Over.ByForm.mulcoef-empty`, `iota-times` |
| | the image of S_d(P) lies in the ideal <P> of A[X] | `Bridge.Over.fwd` |
| (homogeneous components of a relation, II.6.1 proof) | for v in <P>, its degree-d coefficients lie in the image of S_d(P) | `Bridge.Over.back` |
| I.3.2 => I.3.2 read in each degree | P regular in A[X] (forms of any degrees) => `StrandExact.Over.RegSeq` | `Bridge.Over.regseq` (step `RegStep.result`) |
| II.6.1 | P regular in A[X] => K_(.,d)(P) exact at every K_(k+1,d), every d | `Bridge.Over.regular-exact` |
| IX.5.2 for B_d, d >= delta + 1 | P regular in A[X] (n forms of degrees c_i + 1 in n variables): the Cayley determinant of K_(.,d)(P) is a regular gcd of the maximal minors of S_d | `Bridge.Theorem.Reg.gcd-sylvester`, `det-regular` |

Proofs.  Tower: each fact by induction on n from the one-variable fact
(`Tower.One`: the coefficients of p (y X^h) by induction on h, from the
definition of the product p (b + X g) = b p + X (p g); then on the
quotient ring by quotient induction).  Shift: if a = g + d, E-shift and
[f_i + g = g + d] = [f_i = d]; otherwise both sides vanish.  Bridge (see
the head of `Bridge.seg`): the two directions use the cone decomposition
of the Sylvester map already in `StrandExact.Step.ds-absent`,
S_d(P)(x) = S_d(P')(x1) + Q x2, x2 on the list of K_(0,d-c)(P') shifted by
c = deg Q; `fwd` multiplies out, `back` takes x2 = the coefficients of
V_last (the shifted list lists every monomial of degree d - c once).
Then: Q y in the image of S_(c+e)(P') gives Q iota0(y) in <P'> (fwd and
iota-times); by I.3.2, iota0(y) in <P'>; by back, y = kappa(iota0 y) is in
the image of S_e(P').

## Representation (measured)

Two candidates were measured.  `sag/zmt-weighted4/CoefficientPolynomial`
with `CoefficientParts.Graded` (394 + 218 lines) gives the total-degree
projections pr_k with the product rule, but over a second sum library
(`Comb.Sums`) and `IdealPowers` / `PolynomialAction4`, in a development
whose Theory takes `univ`.  The bridge does not need the projections pr_k:
it needs only the coefficient of X^alpha in the tower and the coefficient
of a product by a monomial.  So `Tower.seg` re-derives exactly that over
cffr's `TrueGrade.ext` and `PolyRegular.coefQ` (64 declarations, 0.05 s),
with the sums of `FiniteIdeal.Sums` used by the strand.  "Homogeneous
component of degree d" is read as "the coefficients on the monomials of
degree d" (`kappa d`), which is what the strand's basis needs.

## Not done

- The converse (the strand's `RegSeq` => P regular in A[X]) is not
  formalised (bonus, not needed for the target).
- Homogeneous elements of A[X] as such (x = pr_d x) are not defined; a form
  of degree d is given by its coefficient vector (`form`), which is how
  [QT] II.1 writes P_i.  The identification "every homogeneous element of
  degree d is `form d` of its coefficients" is not stated.
- II.1.4 (regularity of the generic system: needs I.3.4/I.3.5, the
  permutation of homogeneous regular sequences) is not attempted; with it,
  `Bridge.Theorem` applies to the generic system.

## Notes on the text

none
