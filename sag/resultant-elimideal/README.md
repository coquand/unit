# sag/resultant-elimideal: the resultant and the elimination ideal ([QT] XII.1-XII.4)

Quitté–Tête, *Résultant multivarié* (arXiv:2308.12232), chapter XII: the
resultant lies in the elimination ideal ⟨P⟩^sat ∩ A, the two ideals have
the same radical, and in the generic case the resultant generates the
elimination ideal.

Check: `./segc sag/resultant-elimideal all` (from `unit/`).

## Statements

| [QT] | statement | declaration |
|---|---|---|
| XII.1.1 (m.txt 27561) | Res(P) ∈ ⟨P⟩^sat ∩ A for every P over every A, with Res(P) = ψ(R_(δ+1)) as resultant-spec defines it | `ResLink.Over.elim` |
| XII.1 / XI.2.1 (m.txt 27687) | the two library definitions agree: ψ(R_(δ+1)) = ψ(ω_res(∇_gen)), and Res(P) = ω_res,P(∇(P)) | `ResLink.Over.same`, `ResLink.Over.res-omega` |
| XII.2.4 (m.txt 27752) | ⟨Res(P)⟩ ⊂ ⟨P⟩^sat ∩ A ⊂ √⟨Res(P)⟩, any P, any A | `ElimRadical.Over.res-in`, `ElimRadical.Over.radical` |
| XII.3.2 iii, XII.4.1 i (m.txt 28188, 28226) | generic system over any ring k: ⟨P⟩^sat ∩ A = ⟨Res⟩, **under Gr(ω_res) ≥ 2** | `ElimGenerator.Main.Gen.elim-ideal` |
| XII.3.2 i, X.4.4 ii | generic: every linear form on A[X]_δ zero on Im S_δ is t·ω_res, **under Gr(ω_res) ≥ 2** | `ElimGenerator.Main.Gen.Basis.result` |

`ElimRadical.Rad.Main.result` is the linear algebra used for XII.2.4
(Ann(M) ⊂ √F_0(M) in the form: if e·e_t ∈ Im u for every t and g divides
every maximal minor of u, then g | e^q). `ElimRadical.SatMono` is the
pigeonhole step (X^α e ∈ ⟨P⟩ in degree a + δ + 1), with no hypothesis on P.

## Assumptions

No new axioms. Theory parameters: `fe` (function extensionality),
`propUA` (propositional univalence), `images`, `surjections`, as in the
other sag/resultant-* directories. No univalence.

## Hypothesis remaining

`ElimGenerator.Main.GrOmega` : Gr(ω_res(X^α), |α| = δ) ≥ 2 for the generic
system ([QT] X.4.4 i, also X.10.4). It is a module parameter of
`ElimGenerator.Main.Gen`; nothing else is assumed. It is not in the library.
The book's route: ω_res is injective on B_δ (X.4.2), the augmented complex
K_{•,δ} → A is exact, so Gr(D_{sδ}(S_δ)) ≥ 2 (Buchsbaum–Eisenbud, cffr
Thm 6.8 = `Thm68.theorem68`), and D_{sδ}(S_δ) ⊂ Im ω_res. Formalising it
means building the augmented layout (one more map than `Layout.Sylvester`),
the identification of the s_δ-minors of S_δ with h_c·ω_res(e_x) (signs),
and `StrongGcd.GradeMono`. Not done here.

Proof of XII.3.2 iii differs from the book: Res is regular (VIII.7.2 i,
`ResRegular.regular`), so e·w_x = b_x·Res for every x with Gr(w) ≥ 2 gives
Res | e directly by I.5.4 i (`StrongGcd.Neutral`); XII.3.1 and the Cramer
property of ω_res are not needed for this inclusion.

## Gaps

- X.4.4 i / X.10.4 (Gr(ω_res) ≥ 2, generic): the hypothesis above.
- XII.2.5 (D_{sδ}(S_δ) ⊂ Im ω_res, same radical) and XII.2.6: not done.
- XII.2.1-XII.2.3 and XII.3.1: not done.
- XII.3.2 ii, iv and XII.3.2 for a non-generic P with Gr(ω_res,P) ≥ 2: not stated.

## Files

Owned: `ResLink.seg`, `ElimRadical.seg`, `ElimGenerator.seg`, `All.seg`.
Every other `.seg` is a link to a committed file: resultant-elim's own
files and its library links, and resultant-delta's own files
(`DeltaCompare`, `DeltaExact`, `NablaHom`, `OmegaHom`, `PhiRes`,
`StdBezout`, `XI13Delta`, ...). `ResRegular.seg` links to
resultant-delta's (VIII.7.2 i), not resultant-spec's file of the same
name; resultant-elim's `All.seg` and `ResBase.seg` are not linked.

## Notes on the text

None.
