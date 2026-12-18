# resultant-saturation/: [QT] VII.1.1 and VII.1.3 i, ii for the generic system ("pour saturer, un seul localisé suffit")

Reference [QT]: C. Quitté, C. Tête, *Une approche combinatoire pour le
fondement du résultant multivarié* (arXiv:2308.12232); line numbers are
those of the pdftotext file m.txt.  Saturated ideal II.2.3 at 4805,
VII.1 setting at 17617, VII.1.1 at 17638 (proof 17646-17661), VII.1.2 at
17663, VII.1.3 at 17689 (proof 17696-17730), its use in XI.1.1 at 25956.

Check: `./segc sag/resultant-saturation all` from the `unit` root (218
modules, 0 failed, about 6.7 s; the owned modules take 0.04 s
(`TowerEval`), 0.15 s (`Localised`), 0.03 s (`Saturation`)).

Assumptions: the Theory parameters of `All.seg`, the same as
`sag/resultant-regular`: function extensionality `fe`, univalence for
propositions `propUA`, replacement (`images`, `surjections`).  No new
axioms, no univalence.  The owned files use the propositional truncation
(from replacement) for the existential statements ("for some e", "y is in
<P>") and the localisation of cffr (`MonoidLocalization`, an effective
quotient).  Library files are relative links (read-only) to the files of
`../resultant-regular` (and through them `../cffr`, `../resultant-strand`,
`../resultant-standard`, `../resultant-graded`).  Owned files:
`TowerEval`, `Localised`, `Saturation`.

## Setting

As in `../resultant-regular` (`Generic.Over`): k any commutative ring,
A = k[a] with the generic coefficients a_(i,g) as indeterminates
(`G.CR`), E = A[X] (`G.E`), P_i = sum_g a_(i,g) X^g (`G.Pf`).  <P> is
`Localised.Over.I` (cffr `TrueGrade.InI`, the same membership as
resultant-graded's `Bridge.Over.InP n d av`: `Localised.Over.in-InP`,
by `refl`).  "y = 0 in B_(x_j)" is read without quotient rings as
"X_j^e y is in <P> for some e" (`Saturation.Over.KilledAt j y`), and
"x_i regular in B_(x_j)" as "X_i^a X_j^m y in <P> implies X_j^e y in <P>
for some e".  <P>^sat is the book's II.2.3: `Saturation.Over.Sat y` =
merely, for some e, X_k^e y in <P> for every k.

## Route (measured before coding)

Two routes were compared.  The book's (VII.1.1: B_(x_j) is isomorphic to
A'_j[X]_(X_j), A'_j the k-algebra of the coefficients other than the
p_i = a_(i,X_j^(d_i)); then x_i is regular there) needs A'_j[X] as a
second polynomial ring, with the coefficient enumeration minus n indices,
and the isomorphism of rings.  The direct reading kept here uses only E
and its localisation L = E[1/X_j]:

- sigma : E -> L, the k-algebra map with p_i |-> -P'_i / X_j^(d_i)
  (P'_i = P_i - p_i X_j^(d_i)) and every other indeterminate fixed: it is
  the book's evaluation U_i := -s_i / r_i of the injectivity proof.
- "H is free of the p_i" is replaced by sigma(H) = can(H) (`Free`), a
  subring containing k, the X_k and the a_(i,g), g /= g0_i.  The subring
  A'_j[X] of the book is contained in it; nothing else is needed.
- injectivity ("A'[X] cap <P> = 0", up to a power of X_j): sigma kills
  <P>, so a free H in <P> has can(H) = 0, i.e. X_j^N H = 0.
- surjectivity: every y has X_j^N y = H + (element of <P>), H free.
Then VII.1.3 i is three lines (multiply, kill, cancel the regular
X_j^l X_i^a X_j^m), and VII.1.3 ii follows from i for every j.  What had
to be built: the evaluation of a polynomial tower into any ring, induction
over a tower, and regularity of its variables (`TowerEval`, 37
declarations).

## Results

| [QT] | statement | declaration |
|---|---|---|
| (tower) | a ring map D -> B and values b_k extend to D[T_1..T_q] -> B, T_k |-> b_k | `TowerEval.Eval.eval`, `on-incl`, `on-var` |
| (tower) | a proposition on D[T] closed under + and *, true on D and the T_k, holds everywhere | `TowerEval.ind` |
| (tower) | two ring maps agreeing on the T_k and on c agree on c T^a | `TowerEval.mono-agree` |
| (tower) | each T_k is regular in D[T]; products and powers of regular elements are regular | `TowerEval.var-reg`, `Reg.reg-mul`, `Reg.reg-pw` |
| VII.1 setting | P_i = P'_i + p_i X_j^(d_i), P'_i free of the p_k | `Localised.Over.At.Pf-split`, `free-R` |
| VII.1.1 proof (evaluation U_i := -s_i / r_i) | sigma : A[X] -> A[X][1/X_j] kills every P_i, hence <P> | `Localised.Over.At.sigma`, `sigma-P`, `sigma-ideal` |
| VII.1.1, injectivity (A'[X] cap <P> = 0) | H free and in <P> gives X_j^N H = 0 for some N | `Localised.Over.At.inj` |
| VII.1.1, surjectivity (X_n^e H = H' mod <P>, H' in A'[X]) | for every y: X_j^N y = H + (element of <P>), H free | `Localised.Over.At.reach` |
| VII.1.3 i | x_i is regular in B_(x_j): X_i^a X_j^m y in <P> gives X_j^e y in <P> for some e | `Saturation.Over.local-regular` (proof `Regular`) |
| II.2.3 | <P>^sat = {y : exists e, for all k, X_k^e y in <P>} | `Saturation.Over.Sat` |
| VII.1.3 ii | the kernel of A[X] -> B_(x_i) is <P>^sat: X_i^e y in <P> gives y in <P>^sat, and conversely | **`Saturation.Over.kernel`**, `kernel-back` |
| VII.1.3 ii, as used in XI.1.1 (m.txt 25957) | X_i y in <P> gives y in <P>^sat | **`Saturation.Over.sat`** |

The statements hold for every format d_1, .., d_n (also d_i = 0), every
i, j (also i = j), and k any commutative ring.

## How `sat` combines with II.4.1 to give `Form.Inj` (sag/resultant-degree)

`DegreeStep.Over.Form.Inj a` (l = X_1, d = a + delta + 1) asks: for F in
A[X]_d (coefficients y on the monomial basis), X_1 F in <P>_(d+1) (the
image of S_(d+1)) gives F in <P>_d.  With the generic system (A = `G.CR`,
P = `G.av`), in four steps:

1. `Bridge.Over.fwd` and `Bridge.Over.ByForm.iota-times` (l = X_1):
   X_1 F in im S_(d+1) gives `X_1 * iota0 y` in <P> (ideal of A[X]),
   i.e. `LO.I.In (G.E.mul (G.Xv i1) (iota0 y))` (`Localised.Over.in-InP`
   identifies the two memberships).
2. `Saturation.Over.sat i1 (iota0 y)`: `iota0 y` is in <P>^sat.
3. II.4.1 ii (resultant-bezout, P regular, here by
   `Generic.Over.generic`): a form of degree d >= delta + 1 in <P>^sat is
   in <P>.  Its hypothesis must read `Saturation.Over.Sat (iota0 y)` (or
   imply it: any formulation of "exists e, X_k^e G in <P> for all k"
   follows from `Sat`, and `kernel-back` gives the per-variable form).
4. `Bridge.Over.back`: `iota0 y` in <P> gives y = kappa (iota0 y) in
   the image of S_d, i.e. F in <P>_d.

So `Inj` for the generic system = Bridge.fwd ; `sat` ; II.4.1 ;
Bridge.back.  Steps 1, 2, 4 are checked; step 3 is the other worker's.

## Gaps (not done)

- VII.1.1 as an isomorphism of rings A'_j[X]_(X_j) ~= B_(x_j) and VII.1.2:
  not stated; only its two halves, in the form used (injectivity up to a
  power of X_j, and surjectivity), with A'_j[X] replaced by the subring of
  free elements.  The book's more general context ("P_i = p_(i,n)
  X_n^(d_i) + P'_i with the p_(i,n) independent indeterminates", e.g.
  P_i = L_i(X^q)) is not covered: only the generic system.
- VII.1.3 iii (A[X]/<P>^sat embeds in A'_i[X]_(X_i); <P>^sat prime when k
  is a domain): not attempted.
- The combination into `Form.Inj` (above): waits for II.4.1 ii.

## Notes on the text

none.  (Checked: VII.1.1 statement and both halves of its proof, m.txt
17638-17661, the auxiliary statement "r_i regular => R cap <r_i U_i + s_i>
= 0", VII.1.3 i, ii and their proofs, 17689-17729; II.2.3, 4805.)
Deliberate reformulations: no quotient or localised ring B_(x_j) (its
elements and equalities are read in A[X] modulo <P> after a power of
X_j); the book's commutative square in the proof of ii is replaced by its
only input, (i) for every j, plus a common exponent for all k; A'_j[X]
replaced by the elements fixed by sigma.
