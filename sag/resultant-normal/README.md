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
proof, m.txt 4596: "La suite (p_1 X_1^d_1, .., p_n X_n^d_n) est
régulière").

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

Here d is any degree (the layout parameter `a`, d = a + delta + 1),
n = T + 1 forms of degrees c_i + 1, k any commutative ring with
no hypothesis on k (a commutative ring whose carrier is a set).

Check: `cd unit && timeout 55 ./segc sag/resultant-normal all`
(228 modules, 0 failed; the owned modules HomBase 0.03 s, CayleySpec
0.10 s, Specialise 0.12 s, Normal 0.19 s).

Assumptions: the Theory parameters fe, propUA, images, surjections of
All.seg; no new axioms, no univalence.  Hypothesis of `Normal.Main`:
`reg : At.RegStd`, the standard system p X^D is a regular sequence
(degreewise, StrandExact.RegSeq) over k[p].

## Gaps

* RegStd (p X^D regular over k[p]) is a hypothesis, not proved (the book
  also uses it without proof, m.txt 4596).
* X.1.1 i, homogeneity of R_d in P_i of weight dh_i: not formalised
  (unicity is stated up to a unit w with phi(w) = 1 instead).
* X.1.1 ii (and the last sentence of i): the normalised omega_res at
  degree delta (specialising to p^(dh-1) (X^(D-1))*) is not formalised;
  the pieces are Critical.Main.Reg.omega-res (generic) and
  CriticalForms (standard), but the vector analogue of CayleySpec.DetSpec
  is not written.

## Notes on the text

* X.1.1 i (m.txt 21641, proof 21672-21673): "un unique générateur Rd
  contenant le monôme p^dh" and "tout générateur de R(Bd) ... est homogène
  en chaque Pi" are false when k is not reduced: for k = Z/4,
  v = 1 + 2 a_(1,gamma) is a unit of k[a], vR_d is a generator, not
  homogeneous, still has coefficient 1 at p^dh and the same
  specialisation.  Correct: unique among homogeneous generators, or for
  k reduced; in general unique up to a unit w with phi(w) = 1 (what
  `Normal.Main.Unique` proves).
* Deliberate reformulation (not a correction): no passage through Z; the
  sign choice +-1 is replaced by iota(u^-1).
