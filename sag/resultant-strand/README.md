# resultant-strand/: the degree-d strand of the Koszul complex ([QT], worker A)

Reference [QT]: C. Quitté, C. Tête, *Une approche combinatoire pour le
fondement du résultant multivarié* (arXiv:2308.12232).  Plan:
`../RESULTANT-DESIGN.md` (worker A, items 1-4).

Check: `./segc sag/resultant-strand all` from the `unit` root (cold: 203
modules, 0 failed, about 6 s; the owned modules each take under 0.1 s).

Assumptions: the Theory parameters of `All.seg`, the same as `sag/cffr`:
function extensionality `fe`, univalence for propositions `propUA` and
replacement (`images`, `surjections`); no new axioms.  The owned files use
`fe` (in `Count`, for equalities of graded dimensions) and the
propositional truncation (`Truncation`, from replacement) for images
(`StrandExact`, `StrandRes`); cffr Thm 6.8 (used by `StrandRes`) uses the
linked library's parameters.  No univalence.  The library files
are relative links to `../cffr/*.seg` (read-only), and `Divisibility`,
`Encode`, `Lonely` link `../resultant-standard` (read-only); the owned
files are `Monomials`, `Kronecker`, `Subsets`, `StrandSpace`, `Strand`,
`Count`, `Layout`, `Standard`, `JoinBlocks`, `Cone`, `StrandExact`,
`StrandRes`, and for the critical degree `StrandResAt`, `CayleyVector`,
`Critical`, `LonelyCritical`.

Setting: any commutative ring `Rg : Ring[l].CRing` (with `setR` where cffr
§8 needs it), n variables, m forms of degrees `b : Fin m -> Nat` given by
coefficient vectors `P i : Vec (N n (b i))` (matrices by columns, as in
`cffr/Matrices`).  Exponent vectors are tuples (`Exp n`), subsets of
{1..m} are tuples of bits (`Sub m`); equalities of points are Kronecker
symbols with values in the ring (`dN`, `dE`, `dS`, `dW`), and every list
of basis elements is proved to list each point once (`Kronecker.Delta.Holds`).

| [QT] | statement | declaration |
|---|---|---|
| II.5 | monomials of degree e in n variables, listed by Fin (N n e) (Pascal) | `Monomials.N`, `dec`, `dec-deg` |
| | decidable equality of exponent vectors | `Monomials.exp-dec` |
| II.5 (Div) | X_i^d divides X^alpha is decidable | `Monomials.divides-dec`, `monomial-divides-dec` |
| | each monomial of degree e is listed once | `Kronecker.Over.delta-mon` |
| II.6 | basis X^alpha e_I of K_(k,d) (dimension, list) | `StrandSpace.In.Kn`, `Kdec`, `dec-CF`, `Over.delta-K` |
| II.6 | the sign (-1)^eps_i(I), I\i | `Subsets.Over.eps`, `Subsets.rm`; sign identity `Subsets.Over.anti` |
| II.6 | X^beta P_i (monomial times form) | `Strand.Over.Forms.times-form` |
| II.6 | Koszul differential of the strand, K_(k+1,d) -> K_(k,d), as a matrix | `Strand.Over.Forms.diff` (entries `dcoef`, `dcoef-value`) |
| II.6 | Sylvester map S_d : K_(1,d) -> K_(0,d) | `Strand.Over.Forms.sylvester`; K_(0,d) = A[X]_d: `Count.In.k0-dim` |
| II.6 | d d = 0 (`Matrices.ComposeZero`), any ring, any P | `Strand.Over.Forms.compose-zero` |
| II.6 | expected ranks r_(k,d): dim K_(0,d) = r_0 + chi_d, dim K_(k+1,d) = r_(k+1) + r_k, r_n = 0 | `Count.Forms.dim-zero`, `dim-succ`, `r-top` (general m: `Count.In.ranks`, `Count.rho-top`) |
| II.6.3 i | chi_d = #{alpha : abs(alpha) = d, alpha < D} | `Count.C` (definition of chi, `Count.Forms.chi`) |
| II.6.3 ii | chi_delta = 1, chi_d = 0 for d >= delta + 1 | `Count.chi-critical`, `Count.chi-vanish` |
| II.6.4 iii | d >= delta + 1: r_0 = dim A[X]_d (s_d = dim A[X]_d) | `Count.Forms.sylvester-rank` |
| — | the strand in the layout of cffr Cor. 8.5 / Thm. 8.7 (d, M, rk with rk (t+1) + rk t = d (t+1), cz, ed) | `Layout.Over.Reverse` (`d`, `Ml`, `s`, `hd`, `cz`, `ed`), instance `Layout.Over.Sylvester` (`RV`, `ed`) |
| (IX.5.2 for the strand) | given gm, rg: the Cayley determinant is a regular gcd of the maximal minors of the last map G 1 = S_d | `Layout.Over.Sylvester.Cayley.gcd`, `det-regular` (`last-map`, `last-index`) |
| I.3.2 (read in each degree) | Q regular modulo <P'>: Q y in <P'>_(c+e) => y in <P'>_e, for y in A[X]_e = K_(0,e)(P'); P regular: each P_(m+1) regular modulo P_1..P_m | `StrandExact.Over.RegularMod` (`mult`, `Cone.Over.mulcoef`), `RegSeq` |
| II.6 (cone) | K(P_1..P_(m+1)) = cone of P_(m+1) on K(P'): the four blocks of the differential | `Cone.Over.Cone.e-aa`, `e-ap`, `e-pa`, `e-pp`; on vectors `block-absent`, `block-present` |
| II.6.1 | P regular => K_(.,d)(P) exact at every K_(k+1,d), every d, any number of forms | `StrandExact.Over.regular-exact` (step: `Step.exact`) |
| II.6.9 i (d >= delta+1) | P regular: the strand is a finite free resolution of B_d in the layout of cffr Thm 6.8 (top map injective) | `StrandRes.Over.Main.Reg.res` (`injective`, `pairs`) |
| II.6.6 i (d >= delta+1) | P regular: each differential T_i is stable of its expected rank r_(k,d) (or 1 = 0) | `StrandRes.Over.Main.Reg.stables` |
| II.6.6 i => hypotheses of IX.5.2 | P regular: gm (Gr >= 2 of the inner determinantal ideals) and rg (D_(s_d)(S_d) regular) | `StrandRes.Over.Main.Reg.gm`, `rg` (cffr Thm 6.8 + `GradeBridge`) |
| IX.5.2 for B_d, d >= delta+1 | P regular: the Cayley determinant of K_(.,d)(P) is a regular gcd of the maximal minors (order dim A[X]_d) of S_d; no remaining hypothesis | `StrandRes.Over.Main.Reg.gcd-sylvester`, `det-regular` (`gcd` in the layout's indexing) |
| IV.1 | the standard system p X^D: X^beta P_i = p_i X^(beta + d_i e_i), the strand explicit | `Standard.Over.P`, `times-form-standard`, `dcoef-standard` |
| II.6.9 i, II.6.6 i (any d) | P regular: the strand is a finite free resolution of B_d (layout of cffr Thm 6.8), inner maps stable of their expected ranks, gm and rg of Cor. 8.5, D_(r_0+1)(S_d) = 0 | `StrandResAt.Over.Main.Reg.res`, `stables`, `gm`, `rg`, `vanish-last` |
| II.6.4 iii, II.6.3 ii (d = delta) | dim A[X]_delta = s_delta + 1 (chi_delta = 1); in the layout dim F_0 = r_1 + 1 | `Critical.Over.Main.dim-critical`, `ed` |
| II.6.9 i (d = delta) | P regular: K_(.,delta)(P) is a finite free resolution of B_delta | `Critical.Over.Main.Reg.res` |
| II.6.6 i (d = delta) | P regular: inner maps stable of expected rank; S_delta stable of rank s_delta = dim A[X]_delta - 1 (D_(s_delta+1) = 0, D_(s_delta) regular) | `Critical.Over.Main.Reg.stables`, `sylvester-stable` |
| I.5.9 | strong gcd of a family of linear forms (torsion-free, mu_c = h_c w with Gr(h) >= 2); unique up to a unit | `CayleyVector.Over.StrongGcd`, `Unique.result` (`Divide`) |
| IV.2, VIII.3 | pure determinantal form v -> det(B_c1, .., B_cq, v) | `CayleyVector.Over.pure`, `pure-det` |
| IX.5.1 (c = 1) | complex (*) with dim F_0 = r_1 + 1: the form omega of beta_1 is a strong gcd of the pure determinantal forms of A_1 (vector Cayley determinant) | `CayleyVector.Over.Vector.Res.strong-gcd` (`omega`, `factor`, `omega-free`) |
| IX.5.2 / IV.2.1 v (form on the cokernel) | D_(q+1)(B) = 0: a strong gcd of the pure forms of B vanishes on Im B | `CayleyVector.Over.Kernel.result` |
| IX.5.1, IX.5.2 for B_delta (omega_res) | P regular: omega_res : A[X]_delta -> A, a strong gcd of the pure determinantal forms of S_delta (Gr(h) >= 2, torsion-free), zero on <P>_delta = Im S_delta, unique up to a unit: B_delta is MacRae of rank 1 with invariant omega_res | `Critical.Over.Main.Reg.omega-res`, `strong-gcd`, `kernel-sylvester`, `unique` |
| IV.2.1 i (II.5.3 at delta) | #{alpha : abs(alpha) = delta, Div(X^alpha) = {i}} + 1 = dh_i | `LonelyCritical.count-lonely-critical` |

Formats: in `Count.Forms`, `Layout`, `Standard` the degrees are
`d_i = c_i + 1` (so delta = sum c_i, `Count.delta-deg`), and `Layout` takes
n = T + 1 forms in n variables.

Not done:
- [QT] IV.1.1 (the maximal minors of S_d(p X^D) are 0 or monomials
  p^nu with nu_i >= dh_i, and n of them have strong gcd p^dh; II.5.3, the
  count dh_i of the monomials with Div = {i}).  Only the explicit form of
  the strand of p X^D (`Standard`) is checked.
- The bridge from the book's regularity in A[X] (all polynomials, I.3.2)
  to the degreewise form `RegSeq` used here (equivalent for forms: the
  homogeneous components of a relation are relations) is not formalised:
  there is no multivariate polynomial ring A[X] with its grading in the
  linked library.  `RegSeq` is stated in the strand's own basis
  (A[X]_e = K_(0,e), <P'>_d = image of S_d(P')).
- II.6.6 ii (any P: D_(r+1) = 0 without regularity; needs the generic
  system and specialisation) and II.6.7 (the direct proof via Wiebe) are
  not done; II.6.9 ii (B'_delta resolved by adjoining mult_nabla) needs a
  bezoutian determinant nabla and Wiebe's II.4.1, not formalised.
- d = delta: omega_res is defined as a strong gcd (any P regular), as in
  [QT] IX.5.1; its normalisation (X.1.1 ii: the generator whose value at
  X^(D-1) contains p^(dh - 1)) needs the generic ring and is not done, nor
  the Cramer property / Res = omega_res(nabla) (X.4, needs nabla).
- IV.2.1 ii-v for p X^D at delta (every pure form is a multiple of
  (X^(D-1))*, the selection-mechanism forms p^nu (X^(D-1))* with
  nu_i >= dh_i - 1, omega_res(p X^D) = p^(dh - 1) (X^(D-1))* a strong gcd
  of D*_(s_delta)(S_delta(p X^D))): only i (the count dh_i - 1) is checked.
  The resultant-standard machinery (StandardMinors, Weight) is fixed at
  d = delta + 1 + a; the delta case needs it redone with the mouton-noir
  row X^(D-1) removed.

Design choice (exactness, decided by measuring the library): the strand
is exact by the mapping cone directly on the strand (`Cone`,
`StrandExact`: induction on the number of forms, the last form being the
new one, as `StrandSpace` lists the basis), not through `koszul/`
(`KoszulCone`, `Grade.Lemma65`).  The latter works with ring elements of
a ring R; for R = A[X] it needs a multivariate polynomial ring with
homogeneous components and a comparison of its graded pieces with the
monomial vectors of the strand, none of which exists in the linked
library (`PolynomialRing` is one variable), while the cone on the strand
only needs the block form of the differential (4 entry lemmas) and the
lists shifted by deg P_(m+1) (`shift2`, `shift3`: the lists of degree
d - c are those of degree e when d = c + e, empty when d < c).  The three
files check in about 0.15 s.  The grade and rank statements then come
from cffr Thm 6.8 (`Thm68.theorem68`) on the strand read top first, with
the ranks identified by uniqueness (`StrandRes.ranks-unique`).
