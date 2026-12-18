# resultant-degree/: [QT] XI.1.1, independence of the degree d >= delta + 1 of R(B_d)

Reference [QT]: C. Quitté, C. Tête, *Une approche combinatoire pour le
fondement du résultant multivarié* (arXiv:2308.12232); line numbers are
those of the pdftotext file m.txt.  XI.1.1 at line 25892, the common part
of the first two proofs at 25928, XI.1.2 at 25974, XI.1.3 at 26003,
XI.1.4 at 26064, first proof at 26232.  Plan: `../RESULTANT-DESIGN.md`.

Check: `./segc sag/resultant-degree all` from the `unit` root (220
modules, 0 failed, about 6.5 s; the owned modules take 0.06 s
(`FittingScaled`), 0.09 s (`ExactSequence`), 0.01 s (`DegreeStep`)).

Assumptions: the Theory parameters of `All.seg`, the same as
`sag/resultant-strand`: function extensionality `fe`, univalence for
propositions `propUA`, replacement (`images`, `surjections`).  No new
axioms, no univalence.  The owned files use the propositional truncation
(from replacement) for "y is in <P>_d" and for finite choice, and `fe`
through the library (`Fitting.vec-ext`).  Library files are relative links
(read-only) to `../cffr`, `../resultant-strand`, `../resultant-standard`
(`Divisibility`, `Encode`, `Lonely`, `RowScale`), `../resultant-graded`
(`ExpDivide`, `Tower`, `Bridge`) and `../macrae` (`StrongGcd`, `MacRae`,
`FreeResolvable`, `Exact`, `Fitting*`, `Invariance`).  Owned files:
`FittingScaled`, `ExactSequence`, `DegreeStep`.

## Route (measured before coding)

[QT] gives three proofs of XI.1.1.  The third (d >= delta + 1) needs
det W^sigma_(1,d) | det W^sigma_(1,d+1) (V.7.1), "R_d is the strong gcd of
the det W^sigma_(1,d)" (X.7.1), then weights and normalisation in the
generic ring; the second needs the multiplicativity VIII.2.6 and the free
resolvability of the cokernel; none of these is in Unit.  The first needs
the exact sequence 0 -> B_d -> B_(d+1) -> G_(d+1) -> 0 (multiplication by
X_1), XI.1.2 in module form, and Gr F_0(G_(d+1)) >= 2 (XI.1.3).  Chosen:
the first proof, for the ideals R(B_d), d >= delta + 1, P regular (the
book's second statement, "pour P régulière"), with the two large inputs
as explicit hypotheses:

1. XI.1.2 in module form (`ExactSequence`).  `macrae` had only the ideal
   form (`Exact.Lemma`, local equality of F_0 given as memberships).  The
   localisation is replaced by VIII.1.2 up to a scalar, which stays in A
   (`FittingScaled`): an a-isomorphism (P, Q) of the cokernels gives
   a^e F_0(E) in F_0(F) and back.  The a are the maximal minors of the
   presentation (phi | u') of G; Cramer gives a R^q' in im (phi | u')
   (F_0(G) kills G), which defines Q.
2. Multiplication by X_1 sends <P>_d into <P>_(d+1): through A[X]
   (`Bridge.fwd`, `Bridge.back`), proved.
3. Injectivity of X_1 on B_d: hypothesis `Inj` ([QT] VII.1.3 ii + II.4.1).
4. Gr F_0(G_(d+1)) >= 2: hypothesis `XI13` ([QT] XI.1.3).

## Results

| [QT] | statement | declaration |
|---|---|---|
| VIII.1.2 up to a scalar (the step "G = 0 over A[1/a]" of XI.1.2) | P : R^q -> R^q', Q : R^q' -> R^q with P(im u) in im u', Q(im u') in im u, QP - a, PQ - a with images in im u, im u': a^(q'+q) D_q(u) in D_q'(u') and a^(q'+q) D_q'(u') in D_q(u) | `FittingScaled.Over.CIso.into`, `back` (`Data.half`) |
| (its steps) | L(s,t) = (s - Qt, P(s - Qt) + a t); L(N x R^q') in N' x R^q; L' L = a; D_j(a G) contains a^j D_j(G) | `FittingScaled.Over.CPsi`, `Into.result`, `Twice.result`, `Scale.result` |
| (XI.1.2 proof) F_0(G) in Ann(G) | a q' x q' minor a of W: a y = W x, x explicit (Cramer) | `ExactSequence.Over.AnnMinor.value` |
| XI.1.2 (module form) | 0 -> coker u -(phi)-> coker u' -> coker (phi, u') -> 0 exact (phi(im u) in im u', phi injective modulo the relations), E, F MacRae of rank 0, Gr F_0(G) >= 2: R(E) = R(F) up to a unit | `ExactSequence.Over.Theorem.result` (G presented by `pres`) |
| (common part of the first two proofs) | multiplication by a linear form l, A[X]_d -> A[X]_(d+1), sends <P>_d into <P>_(d+1) | `DegreeStep.Over.Form.hP` (`Shift.result`) |
| IX.5.2 for B_d, d >= delta + 1 | P regular in A[X]: B_d is MacRae of rank 0, R(B_d) = (Cayley determinant of K_(.,d)), a strong gcd of the maximal minors of S_d | `DegreeStep.Over.Reg.At.macrae` (`strong-sylvester`) |
| XI.1.1, one step (first proof) | P regular, Inj and XI13 in degree d: R(B_d) = R(B_(d+1)) | `DegreeStep.Over.Reg.Step.result` |
| XI.1.1 (ideals, P regular, d >= delta + 1) | given Inj and XI13 in every degree: R(B_d) = R(B_d') for all d, d' >= delta + 1 | `DegreeStep.Over.Reg.Independence.result` (from delta + 1: `from-first`) |
| XI.1.1 with X_1 | the same with l = X_i (book: i = 1) | `DegreeStep.Over.Reg.Variable.step`, `result` |

"R(E) = R(F)" is `StrongGcd.Associated` (equal up to a unit) of the
invariants; `DegreeStep.Over.Reg.RB a` = R(B_d), d = a + delta + 1.

## Hypotheses still standing (explicit, per degree d = a + delta + 1)

- `DegreeStep.Over.Form.Inj a` ([QT] VII.1.3 ii + II.4.1, m.txt 25956):
  multiplication by l is injective on B_d: for F in A[X]_d, l F in
  <P>_(d+1) gives F in <P>_d.  Stated degreewise in the strand's basis
  (<P>_d = im S_d, as `StrandExact.RegularMod`).  The book proves it for
  the generic system, l = X_1: VII.1.3 ii (generic: X_1 F in <P> gives F in
  <P>^sat) and II.4.1 ii (P regular: <P>^sat_d = <P, nabla>_d = <P>_d for
  d >= delta + 1; uses Wiebe and the bezoutian nabla).
- `DegreeStep.Over.Form.XI13 a` ([QT] XI.1.3): Gr F_0(G_(d+1)) >= 2 for
  G_(d+1) = A[X]_(d+1) / <l, P>_(d+1), i.e. `Lemma84.GrTwo` of the family
  of all maximal minors of its presentation (V, U) |-> V l + sum U_i P_i
  (`Form.W`).  The book proves it for P covering the system Q of XI.1.3
  (e.g. generic), l = X_1, from XI.1.4 iii (two triangular full minors
  form a regular sequence) and I.7.1 (dominant homogeneous components).
- P regular in A[X] (`Bridge.BookReg`): the book's hypothesis for the
  ideal statement; it makes B_d MacRae of rank 0.

## Gaps (not formalised)

- XI.1.3, XI.1.4 (the matrices W_(1,d), the system Q, I.7.1), VII.1.3 and
  II.4.1 (Wiebe, nabla): the two hypotheses above are not discharged,
  not even for the generic system.
- The case d = delta: omega_res(nabla) = R_(delta+1) and B'_delta =
  A[X]_delta / <P, nabla>_delta need the bezoutian nabla (Ch. V-VII).
- Equality of the privileged generators R_d = R_(d+1) (not only of the
  ideals): needs the normalisation and weights of X.1.1 in the generic
  ring.  Hence XI.2.1 (Res as the normalised generator, specialised to any
  P) and XI.2.2 are not formalised; what is checked is that the ideal
  R(B_d) does not depend on d >= delta + 1 under the two hypotheses.
- The second and third proofs of XI.1.1.
- `Inj` is not restated in A[X] (the comparison with the degreewise form
  is `Bridge.fwd`/`Bridge.back`, as in `Shift`).

Reformulations (deliberate, not corrections): any linear form l in place
of X_1; the localisation of the proof of XI.1.2 replaced by VIII.1.2 up to
a scalar in A (no ring of fractions); "Gr F_0(G) >= 2" as Gr >= 2 of the
family of all maximal minors of the presentation of G; the generators of
F_0(G) listed by cffr `Enumerate` for I.5.10 (`Exact.Lemma`).

## Notes on the text

none
