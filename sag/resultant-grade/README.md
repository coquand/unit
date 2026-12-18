# sag/resultant-grade: Gr(omega_res) >= 2 for the generic system, and <P>^sat ∩ A = <Res> with no hypothesis ([QT] X.4.2, X.4.4 i, X.4.5, X.10.4, XII.3.2, XII.4.1 i)

Quitté–Tête, *Résultant multivarié* (arXiv:2308.12232); line numbers are
those of the pdftotext file m.txt.  This directory discharges the
hypothesis `GrOmega` of `../resultant-elimideal` (`ElimGenerator.Main.Gen`).

Check: `./segc sag/resultant-grade all` (from `unit/`): 317 modules, 0
failed, about 15 s from a stopped server; the owned modules take 0.06 s
(`Augmented`) and 0.13 s (`GradeOmega`).

## Statements

Setting: the generic system of n = T + 1 forms of degrees c_i + 1 over any
commutative ring k whose carrier is a set, A = k[a], q = dim A[X]_delta,
s_delta = q - 1, S_delta : K_(1,delta) -> A^q, omega_res the normalised
form of X.1.1 ii (`OmegaNormal.Main.omega-res`), Res = omega_res(nabla).
`GO` = `GradeOmega.Main[K,setK,T,c]`, `AU` = `Augmented.Over[R,setR]`.

| [QT] | statement | declaration |
|---|---|---|
| X.4.2 (m.txt 22703) | generic: Ker omega_res = <P>_delta = Im S_delta | **`GO.injective`** |
| X.4.5 (m.txt 22772), any ring | a resolution 0 -> K_(T+1) -> .. -> K_0 with dim K_0 = rho_0 + 1 and a form Om with Om ∘ M_0 = 0 and Ker Om = Im M_0: Gr(D_(rho_0)(M_0)) >= 2 (cffr Thm 6.8 on the augmented complex) | `AU.Augment.grade-syl` (Thm 6.8 in the layout of `Layout.Reverse`: `AU.Resolved.gm`) |
| X.4.5, the inclusion D_(r1)(u1) ⊂ Im mu (m.txt 22786-22790) | B : R^N -> R^(s+1), Om a strong gcd of the pure forms of B: the s-minors of B lie in the ideal of the Om(e_x); with Gr(D_s(B)) >= 2 this gives Gr(Om(e_x)) >= 2 | `AU.FromMinors.inc`, `AU.FromMinors.result` (coefficient of y of degree g-1 in the ideal of its form: `AU.InForm.result`) |
| **X.4.4 i (m.txt 22716)**, generic | Gr(D_(s_delta)(S_delta)) >= 2 and Gr(omega_res(X^alpha), \|alpha\| = delta) >= 2 | `GO.grade-sylvester`, **`GO.gr-omega`** (: `ElimGenerator.Main.GrOmega`) |
| **X.10.4 (m.txt 25830)** | Gr(omega_res,P_gen) >= 2 (proved here by the route of X.4.2 / X.4.4 i, not by X.10.2-X.10.3) | **`GO.gr-omega`** |
| **XII.3.2 iii, XII.4.1 i (m.txt 28166, 28226)** | generic system over any k: <P>^sat ∩ A = <Res>, no hypothesis | **`GO.elim-ideal`** |
| **XII.3.2 i, X.4.4 ii** | generic: every linear form on A[X]_delta zero on Im S_delta is t omega_res, no hypothesis | **`GO.basis`** |

## Route (measured before coding)

The book's route (X.4.4 i via X.4.2 and X.4.5) turned out to be the
cheap one, because the generic input it needs is already checked:

1. X.4.2.  The book proves Ker omega = <P>_delta (VII.3.2 i) from the
   Cramer property of omega = det(S_cmin, -) and the B_delta-regularity of
   a = omega(X^(D-1)) (VII.3.1, via the circular system).  Both are in the
   library: `OmegaPure.Main.cramer` (a F = omega(F) X^(D-1) + S_delta C(F))
   and `CramerGeneric.Main.bdelta` (VII.2.4 / VII.3.1 item 1 of
   resultant-mccoy, the bridge to the circular system of resultant-elim).
   With omega = b_delta omega_res (`OmegaPure.factor`), omega_res(F) = 0
   gives a F in Im S_delta, hence F in Im S_delta.
2. X.4.5.  The augmented complex K_(.,delta) -> A, numbered from the
   bottom (K'_0 = A, K'_(e+1) = K_(e,delta), maps Om then the strand,
   ranks 1 then the strand's), is exact at every K'_(e+1): at K'_1 by
   step 1, elsewhere by StrandExact (P_gen regular).  Being indexed from the
   bottom, the augmentation is a shift by one, definitional by `split`, so
   the layout of `Layout.Reverse` and cffr Thm 6.8 apply exactly as in
   `StrandResAt.Main.Reg` (written here for any such data: `Resolved`).
   S_delta is now an inner map, so Gr(D_(s_delta)(S_delta)) >= 2.
3. D_(s_delta)(S_delta) ⊂ <omega_res(e_x)>: an s-minor of S_delta on the
   columns c is a coefficient y_J of y = S_c1 ^ .. ^ S_cs; y_J = eps_J
   (star y)_(compl J), star y has degree 1, its coefficient at {u} is
   top(y ^ u) = mu_c(u) = h_c omega_res(u) (X.1.1 ii strong gcd), and
   omega_res(u) = sum_x u_x omega_res(e_x).  No sign bookkeeping beyond
   eps_J^2 = 1 is needed (the minor is in the ideal whatever its sign).
   Then I.5.2 i (`StrongGcd.GradeMono`).
4. `ElimGenerator.Main.Gen[gr-omega]`.

Not used: X.10.2-X.10.3 (the book's other proof of X.10.4, which needs
omega_res of the system P_red and I.7.2, and in the book only over a gcd
domain), and the identification of the s_delta-minors with h_c omega_res(e_x)
with exact signs (only membership in the ideal is needed).

## Assumptions

No new axioms.  Theory parameters of `All.seg`: `fe` (function
extensionality), `propUA` (propositional univalence), `images`,
`surjections` (replacement), as in the other sag/resultant-* directories.
No univalence.

## Hypotheses remaining

None.  `GO.elim-ideal` and `GO.basis` take only k (a commutative ring
whose carrier is a set), T and the degrees c.

## Gaps

- X.4.4 i for a regular non-generic P with omega_res injective: the
  general lemma is checked (`AU.Augment`, `AU.FromMinors`), but it is
  instantiated only at the generic system.
- XII.3.2 ii, iv, XII.4.1 ii (Res, omega_res(X^alpha) a regular sequence)
  and XII.3.2 for a non-generic P with Gr(omega_res,P) >= 2: not stated.
- XII.2.1-XII.2.3, XII.2.5, XII.2.6, XII.3.1: not done (as in
  resultant-elimideal).
- X.10.2, X.10.3 (covering systems): not done (not needed for X.10.4 here).

## Files

Owned: `Augmented.seg`, `GradeOmega.seg`, `All.seg`.  Every other `.seg`
is a link to a committed file: resultant-elimideal's links copied as they
are, and its owned files `ResLink`, `ElimRadical`, `ElimGenerator` linked
as `../resultant-elimideal/*.seg`.  `All.seg` is resultant-elimideal's
plus the two owned files.

## Notes on the text

None.
