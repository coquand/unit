# resultant-generic/: the generic ring of the standard system, [QT] I.5.3 for words, IV.1.1 v with no hypothesis

Reference [QT]: C. Quitté, C. Tête, *Une approche combinatoire pour le
fondement du résultant multivarié* (arXiv:2308.12232).  Plan:
`../RESULTANT-DESIGN.md` (Status 2026-12-18, next round item 1).

Check: `./segc sag/resultant-generic all` from the `unit` root (cold:
202 modules, 0 failed, about 5.8 s; the owned modules take under 0.03 s
each).

Assumptions: the Theory parameters of `All.seg`, the same as
`sag/resultant-standard`: function extensionality `fe`, univalence for
propositions `propUA`, replacement (`images`, `surjections`); no new
axioms, no univalence.  Library files are relative links to `../cffr`,
`../resultant-strand`, `../macrae` and `../resultant-standard` (all
read-only).  Owned files: `SlotGrade`, `Coprime`, `Generic`.

## Results

Gr >= 2 is cffr's explicit form `Lemma84.GrTwo`; "b regular modulo a" is
`TrueGrade.RegEl D 1 (\ i -> a) b`.  `Coprime p` (`Coprime.Over.Family`)
means: every p_i is regular and Gr(p_j, p_k) >= 2 for all k /= j.

| [QT] | statement | declaration |
|---|---|---|
| I.4.10 (k = 2, one slot) | Gr(a, k) >= 2 and Gr(b, k) >= 2 give Gr(ab, k) >= 2 | `SlotGrade.Over.Slot.result`; products in a slot `slot-prod` |
| (I.5.3, the step) | words m_i = g_i1 ... g_iN: if every choice (g_(i,s_i))_i has Gr >= 2, then Gr(m) >= 2 | `SlotGrade.Over.words-grade` (with a context family), `NoContext.result` |
| I.5.2 iii | a regular, b regular modulo a: Gr(a, b) >= 2 | `Coprime.Over.RegularPair.result` |
| (converse) | Gr(a, b) >= 2 gives b regular modulo a; Gr is symmetric | `Coprime.Over.mod-of-grade`, `swap` |
| I.5.3 for words, any ring | p coprime, n >= 1: if m_i is a product of letters 1, p_j with no p_i in m_i, then Gr(m_1, .., m_n) >= 2 (= `StandardMinors.Over.Words`) | `Coprime.StandardSystem.Theorem.words` (letter families: `Coprime.Over.Letters.result`) |
| IV.1.1 iv, v, coprime p | for coprime p_1..p_n (any ring), d >= delta + 1: p^dh is a strong gcd of the maximal minors of S_d(p X^D), B_d is MacRae of rank 0, R(B_d) = (p_1^dh_1 ... p_n^dh_n) | `Coprime.StandardSystem.Theorem.strong`, `macrae`, `invariant` |
| (regular sequences) | p_i regular and p_k regular modulo p_j for all k /= j give coprime p, hence IV.1.1 v | `Coprime.Over.Family.coprime-of-regular-mod` |
| the generic ring | A = k[p_1, .., p_n] for any commutative ring k (`TrueGrade.ext n K`), indeterminates `gen n` | `Generic.Over.gen` |
| I.5.3 input for indeterminates | the indeterminates are coprime: regular, Gr(p_j, p_k) >= 2 for k /= j | `Generic.Over.coprime` (step `Generic.Step.result`) |
| IV.1.1 v, generic coefficients | over k[p], n >= 1, d = delta + 1 + a: B_d(p X^D) is MacRae of rank 0 and R(B_d) = (p_1^dh_1 ... p_n^dh_n); no hypothesis | `Generic.Over.Resultant.macrae`, `invariant` |

Proofs.  Slot (`SlotGrade`): regular: ab x = 0 and k x = 0 give
a (b x) = 0 and k (b x) = 0, so b x = 0, then x = 0.  Multiple: (y0, y')
proportional to (ab, k) makes (y0, a y') proportional to (b, k), so
y0 = s b, a y' = s k; then (s, y') is proportional to (a, k), so s = t a,
y' = t k and y0 = t (ab).  words-grade: induction on the number of words,
the last word expanded by slot-prod and added to the context; families
are moved between index types by `reindex` (`Lemma84.Enlarge`: Gr >= 2
depends only on the values).  Letters: look at the letter b_i0 of the last
slot: 1 (done), or p_j; then at b_j: 1, or p_k with k /= j, and the pair
(p_j, p_k) is among the values.  This is not [QT]'s proof of I.5.3 (which
uses monomial divisibility in k[T]): it works in any ring for pairwise
coprime elements.

The generic ring (`Generic`), choice measured: cffr already has
k[X_1..X_n] as `TrueGrade.ext n` (iterated `PolynomialRing`, the last
variable on top), with base change of regularity along D -> D[X]
(`TrueGradeTools.Up1.el`, from `PolyRegularMod`); the iterated form costs
one step lemma (`Generic.Step`, 40 declarations, 0.02 s) and the induction
is one line.  Step: constants of regular elements are regular
(`PolyRegular.Ideal.up`); X is regular, and regular modulo any ideal of
constants, by its coefficient 1 (`PolyRegular.Family.forward`,
`PolyRegularMod.Family.forward`); Gr(c(p_j), c(p_k)) >= 2 since p_k
regular mod p_j goes up; Gr(c(p_j), X) >= 2 by I.5.2 iii, and
Gr(X, c(p_j)) by symmetry.

## The open question of the design note

"Does R(B_d(pX^D)) = (p^dh) hold for any regular sequence p_1..p_n?"
Answer checked here: it holds (d >= delta + 1, n >= 1) as soon as each p_i
is regular and Gr(p_j, p_k) >= 2 for j /= k, e.g. when p_k is regular
modulo p_j for all k /= j (`coprime-of-regular-mod`): in particular for
regular sequences that stay regular in every order (homogeneous of
positive degree in a graded ring, [QT] I.3.4).

Conversely `coprime` (`StandardMinors.Over.Words`) contains every pair:
for k /= j the words m_j = p_k, m_i = p_j (i /= j) avoid their index, and
their values are {p_j, p_k}; so, given `reg`, the hypotheses of
`Weight.Over.Theorem` are equivalent to Coprime p (only the direction
Coprime => Words is formalised).  For an arbitrary regular sequence of an
arbitrary (non-graded) ring we do not know a proof that p_k is regular
modulo p_j for j + 1 < k; whether R(B_d) = (p^dh) holds without it is
not decided here.

## Not done (target 2: measured plan, no code)

What exists.  (1) `TrueGrade.ext n` = k[X_1..X_n] with coefficients
(`PolyRegular.coefQ`) but no grading.  (2) `sag/zmt-weighted4/
CoefficientPolynomial` builds D_t = A[U_1..U_t] the same way
(PolynomialRing.Extension, last variable on top) WITH the total-degree
grading as the abstract record `CoefficientParts.Graded` (pr k additive,
idempotent, orthogonal, pr k (x y) = pr (k - e)(x) y for y of degree e,
variables of degree 1, x = sum_j U_j low_j x in degree >= 1), 394 lines;
it is in a development whose `Theory` takes `univ`, but the files
CoefficientPolynomial, CoefficientParts, PolynomialCoefficients, PolyCoef,
IdealPowers, PolynomialAction4, ZInt do not mention `univ` (their
transitive closure, through CFN/HilbertCFN, is not measured).
(3) `artin-rees/Bigraded`: the two-variable case R[U][V].
(4) The strand (`resultant-strand`): A[X]_e = Vec (N n e) by the monomials
`Monomials.dec` (Exp (n+1) = Exp n * N, the last variable last, as in the
tower), forms times monomials `Strand.Over.Forms.times-form`, and the
degreewise regularity `StrandExact.Over.RegularMod` / `RegSeq`.

Plan, in order (estimated sizes from the analogous files):
1. A[X] with components: take the tower of (2) for A[X_1..X_n] (link the
   files after measuring their closure; else re-derive GradingStep over
   `TrueGrade.ext`, about 250 lines, since it only uses PolynomialRing and
   coefficient lists).
2. Coordinates: the monomial X^alpha in the tower (product of powers of
   the variables, recursion on Exp n), the map iota_e : Vec (N n e) ->
   A[X]_e, v |-> sum_k v_k X^(dec k), and the coordinate map
   kappa_e : A[X] -> Vec (N n e) (the coefficient of X^alpha: coefQ of
   the last exponent, recursively); lemmas kappa_e (iota_e v) = v
   (`Kronecker.Over.delta-mon` is the "listed once" fact needed),
   iota_e (kappa_e x) = pr e x, and kappa_(e+c) (X^beta F) =
   times-form beta F for F a form of degree c.  This is the expensive
   step (about 300-400 lines): the multiplication of the tower against
   the Pascal enumeration of monomials.
3. Bridge I.3.2 -> degreewise (`StrandExact.Over.RegSeq`): if P_(m+1) is
   regular modulo (P_1..P_m) in A[X] (`TrueGrade.RegEl` on the tower) and
   the P_i are forms, then for y in A[X]_e with Q y in <P'>_(c+e),
   iota y is in <P'> in A[X]; write iota(Q y) = sum U_i P_i, apply pr
   (degree e + c) and kappa: y = sum kappa_(e - d_i)(U_i) . P_i in the
   strand's basis (the homogeneous components of a relation are
   relations).  About 150 lines once 2 is there; the converse is not
   needed.
4. The generic system (II.1.4): P_i = sum_alpha p_(i,alpha) X^alpha over
   k[p_(i,alpha)] (a tower over the coefficient indeterminates, then the
   X); [QT]'s proof reduces modulo the regular sequence w (the other
   coefficients and X_i - p_i) to (w, X_i^(d_i + 1)) and then PERMUTES a
   homogeneous regular sequence (I.3.4, with I.3.5); II.1.5 (systems
   covering p X^D) uses I.7.2 (control by the dominant homogeneous
   components, via the auto-duality of the Koszul complex).  Both need
   graded regular sequences in A[X] (step 1) and I.3.4, not in Unit;
   a large step (I.3.4 + I.3.5 about 300 lines over a graded ring; the
   reduction modulo w needs regular sequences modulo an ideal, which
   `TrueGrade.RegSeq` provides).

Also not done: n = 0 (the empty family has no Gr >= 2 in a nonzero ring;
IV.1.1 is stated for n >= 1), and everything listed as not done in
`../resultant-standard/README.md` (IV.1.1 ii literally, d = delta).
