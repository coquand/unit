# resultant-standard/: [QT] IV.1.1, the standard system p X^D in degree d >= delta + 1

Reference [QT]: C. Quitté, C. Tête, *Une approche combinatoire pour le
fondement du résultant multivarié* (arXiv:2308.12232).  Plan:
`../RESULTANT-DESIGN.md` (item 4 of worker A: R_d(p X^D) = p^dh).

Check: `./segc sag/resultant-standard all` from the `unit` root (cold:
199 modules, 0 failed, about 5.7 s; each owned module under 0.1 s).

Assumptions: the Theory parameters of `All.seg`, the same as `sag/cffr`
and `sag/resultant-strand`: function extensionality `fe`, univalence for
propositions `propUA`, replacement (`images`, `surjections`); no new
axioms, no univalence.  The owned files use `fe` only through the library
(`Minors.vec-ext` in `RowScale`).  Library files are relative links to
`../cffr`, `../resultant-strand` (`Monomials`, `Kronecker`, `Subsets`,
`StrandSpace`, `Strand`, `Count`, `Standard`) and `../macrae`
(`StrongGcd`, `MacRae`), all read-only.  Owned files: `RowScale`,
`Divisibility`, `Encode`, `StandardMinors`, `Lonely`, `Weight`.

Setting: any commutative ring `Rg` with `setR`, n variables, the format
d_i = c_i + 1 (delta = sum c_i), elements `p : Fin n -> R`, the degree
d = delta + 1 + a, and u = S_d(p X^D) = `Strand.Over.Forms.sylvester d` of
the system P_i = p_i X_i^(d_i) (`Standard.Over.P`), a matrix by columns
K_(1,d) -> K_(0,d) (`StandardMinors.Over.u`, sizes `m`, `q`).
Maximal minors are cffr's exterior coordinates `Minors.minors q m q u`
(= `MacRae.Fitting0`, F_0(B_d)).

| [QT] | statement | declaration |
|---|---|---|
| II.5 | Div(X^beta) = {j : X_j^(d_j) divides X^beta}, decidable; empty / singleton / two elements | `Divisibility.Format.InDiv`, `dec-div`, `classify` (`None`, `Lone`, `Two`) |
| IV.1 [3] | d >= delta + 1: Div(X^beta) is not empty | `Divisibility.Format.no-none` |
| IV.1 [1], [2] | the column X^gamma e_k of S_d has the single entry p_k, in the row X^gamma X_k^(d_k) | `StandardMinors.Over.sg-single`, `Explicit.u-sel` (via `Encode.eps-single`, `Divisibility.Over.dE-div`) |
| II.5.3 (= IV.1.1 i) | #{alpha : abs(alpha) = d, Div(X^alpha) = {i}} = dh_i = prod_(j/=i) d_j for d >= delta + 1 | `Lonely.count-lonely` (count of `lone-ind`, the indicator of Div = {i}: `lone-one`, `lone-zero-a`, `lone-zero-b`; `dh`) |
| IV.1.1 iii (divisibility) | every maximal minor of S_d(p X^D) is p^dh times a minor of a matrix u' | `Weight.Over.minor-factor` (`StandardMinors.Over.minor-factor` with R = prod_beta w_beta, and `Weight.Over.R-value`: R = p^dh) |
| IV.1.1 iii (explicit minor) | for each i a selection of columns (selection mechanism, kappa /= i on rows with #Div >= 2) gives the minor p^dh m_i, m_i a word in the p_j, j /= i | `StandardMinors.Over.Explicit[i].colsel`, `minor`, `mono`, `avoid` |
| IV.1.1 iv | p^dh is a strong gcd of the maximal minors of S_d(p X^D) | `Weight.Over.Theorem.strong` (also `StandardMinors.Over.Theorem.strong` for R) |
| IV.1.1 iv | the n explicit minors have strong gcd p^dh | `Weight.Over.Theorem.explicit-strong` |
| IV.1.1 v (= IV.0.1, d >= delta + 1) | B_d is MacRae of rank 0, R(B_d) = (p_1^(dh_1) ... p_n^(dh_n)) | `Weight.Over.Theorem.macrae`, `invariant` |

Tools proved on the way: `RowScale.wedge-rows` / `minors-scale` (scaling
the rows of a q x q matrix by w multiplies its maximal minors by
w_1 ... w_q; via `Determinant.Product`), `RowScale.diag-minor`;
`Encode.enc-mon`, `enc0`, `enc1` (a monomial, a basis element of K_(0,e),
X^gamma e_k of K_(1,d) found in its list), `Encode.dec-inj`, `row-inj`
(the monomials are listed without repetition).

Proof of iii-v.  Rows are the monomials X^beta of degree d, columns the
X^gamma e_k.  If Div(X^beta) = {j0}, every entry of the row X^beta is
p_j0 times an entry of u' (only k = j0 can hit it); otherwise u' = u on
that row.  Hence every maximal minor is (prod_beta w_beta) times a minor
of u', w_beta = p_j0 or 1, and prod_beta w_beta = p^dh by II.5.3.  For
the explicit minor the matrix of u' on the selected columns is diagonal,
with entries 1 (rows with Div a singleton) or p_kappa, kappa /= i, so
m_i is a word without p_i; with Gr(m_1, .., m_n) >= 2 the u'-minors (which
contain the m_i) have grade >= 2 (`Lemma84.Enlarge`), and with p_i
regular p^dh is regular.  II.5.3 is proved by counting along the last
variable with Count's `box` and `sh` (see the head of `Lonely.seg`).

## Hypotheses on p (the ring of the p_i)

[QT] takes p_1, .., p_n indeterminates, A = k[p_1, .., p_n].  Unit has no
multivariate polynomial ring with the needed grade facts, so the theorem
is stated over an arbitrary ring with given p_i and two hypotheses
(`Weight.Over.Theorem`, `StandardMinors.Over.Theorem`):

- `reg`: each p_i is regular;
- `coprime` (`StandardMinors.Over.Words`): [QT] I.5.3 for words in the
  p_i: if m_1, .., m_n are products of letters 1, p_j with no letter p_i
  in m_i, then Gr(m_1, .., m_n) >= 2 (`Lemma84.GrTwo`).

Both hold for indeterminates over any ring (I.5.3: a finite family of
monomials without common variable has grade >= 2).  Everything else
(the minor values, divisibility, II.5.3, R = p^dh, the explicit
minors) is proved over any ring with no hypothesis.

## Not done

- The generic ring A = k[p_1, .., p_n] itself and [QT] I.5.3 there
  (discharging `reg` and `coprime`): needs multivariate polynomials with
  the grade of monomial families.
- IV.1.1 ii in its literal form (each maximal minor is 0 or plus/minus a
  monomial p^nu, and a nonzero minor defines a selection mechanism) and
  the "nu_i >= dh_i" form of iii: what is checked is the divisibility
  of every maximal minor by p^dh (`minor-factor`), which is what iv and v
  use; the sign and the zero/nonzero dichotomy are not formalised.
- The case d = delta (IV.2, II.5.3 for d = delta: dh_i - 1, the MacRae
  rank 1 invariant omega_res).
