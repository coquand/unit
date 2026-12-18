# The multivariate resultant in Unit (design)

Reference: C. Quitté, C. Tête, *Une approche combinatoire pour le fondement du
résultant multivarié* (arXiv:2308.12232, local copy ~/CANONICITY/mouton.pdf),
cited below as [QT] with its numbering.  Motivation: rdkc.pdf (Anokhina–Morozov–
Shakirov) states "resultant = determinant of the Koszul complex" without
proof; [QT] makes it a definition and a theorem over any ring, and its
Ch. IX is cffr §8 (already checked in sag/cffr).

## Setting [QT II]

- Format D = (d_1..d_n), d_i >= 1; critical degree delta = sum (d_i - 1).
- A any commutative ring; A[X]_e = homogeneous forms of degree e in n variables,
  the free A-module on the monomials X^alpha, |alpha| = e.
- P = (P_1..P_n), P_i a form of degree d_i (its coefficient vector).
- B_d = A[X]_d / <P>_d.  The Sylvester map
  S_d : A[X]_(d-d_1) x ... x A[X]_(d-d_n) -> A[X]_d, (U_i) |-> sum U_i P_i
  presents B_d.
- K_(.,d)(P): the degree-d part of the Koszul complex of P.  Term k is
  the sum over |I| = k of A[X]_(d - d_I) e_I.  Its last map is S_d.
  Every term is finite free over A, with a monomial basis.
- chi_d = #{alpha : |alpha| = d, alpha_i < d_i for all i}: 0 for d >= delta+1,
  1 for d = delta (the "mouton noir" X^(D-1)) [II.6.3, II.6.4].

## The chain of results for steps 1-2

| [QT] | statement | needs |
|---|---|---|
| II.6.1, II.6.9 | P regular => K_(.,d)(P) exact, B_d finite free resolution of rank chi_d | Koszul exactness for a regular sequence, degreewise |
| II.1.4, II.1.5 | generic P (and any P covering p X^D) is regular | regular sequences in A[X]; I.3.4 (permuting homogeneous regular sequences) or I.7.2 (dominant components) |
| VIII.2.1 | MacRae rank 0: F_0(M) = R(M) b, R(M) regular, Gr(b) >= 2 (strong gcd of F_0) | Fitting ideal F_0 = maximal minors of a presentation; independence of the presentation (VIII.1.2) |
| IX.5.2 | a module with a finite free resolution of characteristic 0 is MacRae of rank 0; R = Cayley determinant | cffr Thm 8.7 + Cor 8.5 (checked) |
| IX.3.1 | MacRae invariant / Cayley factorisation commutes with base change | |
| X.1.1 i | generic P, d >= delta+1: R(B_d) has a unique generator R_d with coefficient 1 on p_1^(dh_1)...p_n^(dh_n) (p_i = coefficient of X_i^(d_i) in P_i); R_d homogeneous of weight dh_i in P_i | weights; units of k[indets] homogeneous => in k; IV.1 (R_d of p X^D = p^dh) |
| XI.1.1 | R_d = R_(d+1) for d >= delta+1 | first proof: XI.1.2 (exact sequence 0 -> E -> F -> G -> 0, Gr F_0(G) >= 2 => R(E) = R(F)), XI.1.3/XI.1.4 (two triangular minors, I.7.1), injectivity of X_1 on B_d (VII.1.3 + II.4.1, uses Wiebe) |
| XI.2.1, XI.2.2 | Res(P) := normalised R_d (generic), specialised to any P; Res(X^D) = 1, Res of a regular sequence regular, weights dh_i | the above |

dh_i = d_1...d_n / d_i (weight of Res in P_i).

## What is already in Unit

cffr §8 (Lemma84, Cor85, Thm87, Lemma86: Cayley determinant = regular gcd of
maximal minors), Thm68 (grades along a resolution), Cor75Inst (exactness
criterion), Vasconcelos, koszul/ (Koszul complex of a vector on a module,
grade, KoszulCone, KoszulExact), Lemma 6.7 / local gcd tools, wiebe/,
exterior/ (minors as exterior coordinates), matrices by columns
(cffr/Matrices: u : Fin p -> Vec q).

Missing: monomials and forms of degree e as Fin-indexed free modules;
the strand K_(.,d)(P); Fitting ideals and the MacRae invariant as notions;
multivariate polynomial rings with gradings/weights (for "generic",
normalisation, regularity of the generic system).

## Work split (round 1, parallel, disjoint directories)

**Worker A, sag/resultant-strand/**: the graded side, for an arbitrary ring A
and arbitrary forms P given by coefficient vectors.
1. Mon n e (exponent vectors of degree e), enumerated by Fin (N n e) with
   N n e = binom(e+n-1, n-1); decidable equality; X_i^(d_i) | X^alpha
   decidable.
2. Forms of degree e = Vec (N n e); multiplication of a monomial by a form
   (shift of coefficients); S_d and the Koszul differentials of K_(.,d)(P)
   as cffr matrices; composites zero (ComposeZero).
3. Dimension count: chi_d as the alternating sum of ranks; chi_d = 0 for
   d >= delta+1, = 1 for d = delta (via the monomial complement S_0,d =
   {alpha : alpha_i < d_i}); the ranks r_k of II.6 in the layout of
   Thm68/Cor85.
4. The standard system X^D (and p X^D): the strand is explicit; R_d(p X^D)
   = p^dh [IV.1].  (Gives the normalisation target.)
Exactness of the strand for a regular P is NOT in round 1 (see below).

**Worker B, sag/macrae/**: MacRae of rank 0, abstractly over any ring.
1. F_0(M) for a presentation u : R^m -> R^q (maximal minors, cffr Minors);
   independence of the presentation up to equality of ideals [VIII.1.2].
2. MacRae rank 0 = F_0 has a strong gcd (Gr(b) >= 2, Lemma84.GrTwo);
   R(M) unique up to a unit; R(R/(a)) = a for a regular.
3. IX.5.2 for characteristic 0: a finite free resolution in the layout
   of Cor85/Thm87 with r_0 = 0 makes coker MacRae with R = Cayley
   determinant (Thm87).
4. XI.1.2: 0 -> E -> F -> G -> 0 exact, E, F MacRae rank 0, Gr F_0(G) >= 2
   => R(E) = R(F) (local gcd principle, [QT I.5.10]).
5. Base change (IX.3.1) for the factorisation, if cheap.

## Later rounds (not started)

- Exactness of K_(.,d)(P) for P regular (Koszul exactness degreewise, by
  KoszulCone and induction on n).
- Multivariate polynomial ring k[indets] with weights; regularity of the
  generic system (II.1.4); normalisation (X.1.1).
- XI.1.3/XI.1.4 and the injectivity of X_1 (VII.1.3, II.4.1 via Wiebe):
  independence of d.  Then Definition XI.2.1 and Proposition XI.2.2.
- Step 3 (d = delta, omega_res, vector Cayley determinant) and step 4
  (Cramer property via Ch. V-VII, Res in the elimination ideal).

## Rules for workers

Read ~/CANONICITY/seg/WRITING.md before the first file.  Check with
`./segc sag/<dir> changed` from unit/ (`all` only at a landing).  Every shell
command under 60 s (`timeout 55`); every module under 10 s.  No ring
solver: identities as a mathematician writes them.  Library files are
relative links (as in sag/cffr); owned files only in your directory; never
edit another directory.  Do not commit.  README.md in the directory: the
[QT] statement -> declaration table and the exact assumptions ("no new
axioms", name the Theory parameters).

## Later: univalent layer `sag/resultantu` (decided 2026-12-18)

Not now; added after the funext-only core (resultant-strand, macrae) is in place,
following the cffr / cffru split.  Over `../cffru/`, Theory parameter `univ`.
Reuse `DetLine`, `DetCompare`, `DkFree` rather than re-proving invariance:
- Det(K_{•,d}) and the canonical a_Det : Det → ∧^top A[X]_d (χ_d = 0); R(B_d) = its image, no "up to a unit";
- no monomial orderings or signs: Res(P_σ) sign = action of σ on the line; normalisation Res(X^D) = 1 = a basis of the line;
- χ = 1 (d = δ): ω_res as a canonical line-valued linear form on B_δ, Res = ω_res(∇);
- VIII.1.2 basis-change half = `DkFree.Dk.change`; independence of d as a canonical iso Det(K_d) ≅ Det(K_{d+1}) over A (DetCompare style).
Does not help: graded pieces, χ_d, strand exactness, II.1.4, Wiebe/Cramer, normalisation, base change IX.3.1.

## Status 2026-12-18 (commit e1e49cdf)

Checked: macrae (194/0), resultant-strand (196/0), resultant-standard (199/0); see each README.
- d ≥ δ+1, P regular (degreewise): strand exact, Cayley det = regular gcd of maximal minors of S_d (`StrandRes.Over.Main.Reg.gcd-sylvester`).
- Standard system: R(B_d(pX^D)) = (p^d̂) with hypotheses p_i regular + I.5.3 for words (`Weight.Over.Theorem`).
Next round (two fresh workers):
1. graded multivariate ring k[indets] / A[X] with homogeneous components: bridge I.3.2 ↔ degreewise RegSeq, discharge `reg`/`coprime` for indeterminates (I.5.3), generic system + II.1.4 regularity, toward normalisation X.1.1;
2. the case d = δ: χ = 1, vector Cayley determinant ω_res, IV.2 for p X^D.
Open question: does R(B_d(pX^D)) = (p^d̂) hold for any regular sequence p_1..p_n?
