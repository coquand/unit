# resultant-regular/: [QT] II.1.4, the generic system is a regular sequence

Reference [QT]: C. Quitté, C. Tête, *Une approche combinatoire pour le
fondement du résultant multivarié* (arXiv:2308.12232).  II.1.4 is proved
as in the book: the w-trick and the permutation of homogeneous regular
sequences (I.3.4).

Check: `./segc sag/resultant-regular all` from the `unit` root (215
modules, 0 failed, about 6 s; every owned module takes under 0.6 s).

Assumptions: the Theory parameters of `All.seg`, the same as
`sag/resultant-strand` and `sag/resultant-graded`: function
extensionality `fe`, univalence for propositions `propUA`, replacement
(`images`, `surjections`).  No new axioms, no univalence.  Library files
are relative links to `../resultant-graded` (and through it to `../cffr`,
`../resultant-strand`, `../resultant-standard`), read-only.  Owned files:
`Lists`, `RegList`, `Graded`, `GradedTower`, `RegGen`, `Elementary`,
`GenericIndex`, `GenericRing`, `Generic`.

## Setting

k is any commutative ring (with `setK`).  Format: n variables, degrees
d_1, .., d_n (any d_i, also 0).  The generic coefficients a_(i,g), g a
monomial of degree d_i, are indeterminates over k.  They are enumerated
form after form, and in each form in the order of `Monomials.dec`, so
there are M = sum_i N(n, d_i) of them (`GenericIndex.Mb`, `emb`).  A =
k[a] is the tower `TrueGrade.ext M (k, setK)` (`Generic.Over.CR`), and
A[X] is `TrueGrade.ext n A` (`Generic.Over.E`).  P_i = `Bridge.Over.form
d_i (a_(i,-))` = sum_g a_(i,g) X^g (`Generic.Over.Pf`).  "Regular" in the
book's sense is `Bridge.Over.Regular` / `BookReg` ([QT] I.3.2 in A[X], from
`sag/resultant-graded`).  Inside the proof, a regular sequence modulo an
ideal is the list form `RegList.Over.RegL`; `RegGen.ToBridge.bridge`
converts it to `Bridge.Over.Regular`.

## Results

| [QT] | statement | declaration |
|---|---|---|
| I.3.2 (list form) | a_1..a_m regular modulo I: each a_(k+1) regular modulo I + <a_1..a_k> | `RegList.Over.RegL`, `Regular`; to the book's form `RegGen.ToBridge.bridge` |
| I.3.3 i | a prefix of a regular sequence is regular | `RegList.Over.prefix` |
| I.3.5 (2) | in a regular sequence, a_i is regular modulo E' + a_(i+1) | `RegList.Over.Swap.result` |
| I.3.5 | the swap of a_i, a_(i+1) is regular iff a_(i+1) is regular modulo E' | `RegList.Over.swap`, `swap-only-if` |
| (I.3.2 remark) | replacing a_i by a_i' = a_i mod the earlier terms keeps regularity | `RegList.Over.regL-cong` |
| (graded ring) | N-graded ring: homogeneous components, finitely many, separated | `Graded.Graded` |
| I.3.4 proof, step 2 | (a_1, a_2) regular, homogeneous of degree > 0, modulo a homogeneous ideal => a_2 regular | `Graded.Laws.Core.result` (component reduction `Graded.Laws.Components.result`) |
| I.3.4 | a regular sequence of homogeneous elements of degree > 0 stays regular after any product of adjacent transpositions | `Graded.Laws.permute` (one transposition `swapAt-reg`) |
| I.3.4 (use in II.1.4) | move a term to any place; move the terms selected by a test to the end | `Graded.Laws.move`, `Graded.Laws.Select.partition` |
| (II.1.4, grading) | total degree on k[a][X] (all indeterminates of degree 1) | `GradedTower.tower`, `GradedTower.Step.graded` |
| (II.1.4, "w is regular") | in a polynomial tower, one element per indeterminate with a coefficient 1 in it: the list is regular | `Elementary.tower` (one step `Elementary.Step.append`) |
| II.1.4, P_i = p_i^(d_i+1) mod w | modulo <c', X - p>: P_i is congruent to p_i^(d_i+1) | `Generic.Over.cong-P` |
| **II.1.4** (s = n) | the generic system P_1..P_n is a regular sequence of k[a][X] | **`Generic.Over.generic : B.BookReg n d av`** |
| II.6.1 for the generic system | K_(.,d)(P) exact at every K_(k+1,d), every d | `Generic.Over.strand-exact` |
| IX.5.2 for the generic system | n = T+1 forms of degrees c_i + 1, d = a + delta + 1: the Cayley determinant of K_(.,d) is a regular gcd of the maximal minors of S_d | `Generic.Corollary.gcd-sylvester`, `det-regular` |

Proof of `generic` (as in the book; file comment of `Generic.seg`):
(1) in the order of the tower, c' with the p_i replaced by p_i^(d_i+1),
then X_1 - p_1, .., X_n - p_n, is regular (`reg-E`, from
`Elementary.tower`); (2) all terms are homogeneous of degree > 0, so I.3.4
moves the p_i^(d_i+1) to the end (`reg-part`); (3) modulo J = <c', X - p>,
P_i = p_i^(d_i+1) (`cong-P`), so c', X - p, P is regular (`regP`); (4)
I.3.4 again moves P to the front and I.3.3 i keeps P (`regF`).

## Gaps (not done)

- s < n (II.1.4 with fewer forms than variables): only s = n.  (s forms
  in n variables over k is not the prefix of the case s = n over the same
  ring: the extra forms bring extra coefficients.)
- E an arbitrary graded module (I.3.2-I.3.5 for E-regular sequences): only
  E = the ring.
- "Commutatively regular" for all sigma in S_n: formalised as invariance
  under every finite product of adjacent transpositions (`permute`); that
  these generate S_n is not formalised.
- II.1.5 (a system covering the generalised standard system is regular):
  needs I.7.2 (Koszul homology, I.3.9), not formalised.

## Notes on the text

None: no statement or proof of I.3.3 i, I.3.4, I.3.5 or II.1.4 had to be
corrected.  (Checked in passing: in the worked example of II.1.4, m.txt
line 4569-4577, P1 = aX^2 + bXY + cY^2 = X^3 and P2 = d'Y^3 = Y^4 mod w
are right.)  Deliberate reformulations: the hypothesis d_i >= 1 of II.1.4
is not used; the book's "(w, X^(d+1)) is regular" is used in the
equivalent form "c', X - p, p^(d+1) is regular" (equal modulo w, obtained
from the tower order by one more application of I.3.4).
