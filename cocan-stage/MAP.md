# From cocan1 §2–4 to unit/cocan

This file maps each step of the paper proof (cocan1.pdf §2–4, which is
written in the internal language of presheaves over telescopes) to the
files that carry it out externally in unit/cocan. Line counts are those
of the .seg files on 2026-12-12. The initiality side (syntax, term model,
interpretation, about 30 000 lines) is not counted.

Cost of each group, by its main source:

- **C**: content, meaning the step the paper states, written out.
- **A**: external presheaf bookkeeping, meaning things that are free
  in the internal language: the actions along weakenings and their laws,
  naturality, "lying over" propositions, transports between points, and
  matching propositions.
- **B**: stages, meaning that V[k] and V[t] are different inductive types,
  so a lift is needed between them, with its composition and
  injectivity, and with level parameters.
- **V**: the choice of iterative sets over U (Ty must be a set): V itself,
  and the coding of every quantified set in it.

## 1. The map

| cocan1 (internal) | unit/cocan (external) | lines | cost |
|---|---|---|---|
| §2.1 telescopes, maps Y →S X, the category C | Telescopes 121 (weakenings only; Hom a proposition) | 121 | C |
| §2.2 Term(X,A), ⟨k⟩, Norm, Neut, decidable equality | RawCode 105, Points 162 (points, order, Nf, NeF, variables) | 267 | C, with the order and OverT A |
| (the sets T′u are small sets) | IterativeSets 343, IterativeSetPaths 33, Replacement 40 | 416 | V |
| (Elem, Term, NeF, … are sets of the topos) | ElemCode 175, Coding 105, StructCode 69 | 349 | V |
| §2.3 \|Γ\|, mk, fst, snd; §3.2 contexts, Type\*, Elem\* | GluedSorts 301, GluedCwF1 266 | 567 | A |
| §3.2 "(Γ.A)′(ρ,u) = pairs ρ′,u′" and "we get a new model M\*" | GluedCwF2 343, GluedCwF3 214, GluedCwF4 90, GCtxSet 83 | 730 | A |
| Lemma 2.1: Π_S, λ_S, app_S | PiIface2 91 (Π_S, λ_S: quote), PiIface3 107 (app_S: reflect) | 198 | C |
| (w u, application, internally) | PiTerms 111 (casts along paths of types), PiSubs 163 (substitution laws of M) | 274 | A |
| §3.1 Type′_n(T) = (T′, K, q_T, r_T) | Structure 117 (plus act, act-id, act-o, natural reflect, Res) | 117 | C, about half A |
| §3.2 Π\*: R′, L, q_R, r_R (four bullets) | PiIface1 496, PiReflNat 196, PiIfaceEq 140, PiRNat 130, PiStruct 158, PiGlued 153, PiExt 161, PiNat 105, PiStrG 28 | 1567 | A, plus the C of R′ |
| (λ and app of M\* are the Π-iso of the topos: not written) | PiIso1 57, PiIso2 116, PiIso3 354, PiIso4 235, PiIso5 57, PiIso6 197, PiIsoNat 107 | 1123 | A |
| §3.1 q_U, r_U; §3.2 U\*_n = (U_n, Type′_n, q_U, r_U) | UTerms 57, UStruct 208, UnivAt 211, UnivEl 107 | 583 | C, with B (levels) and A (dm along EMatch) |
| pic\*, uc\*, lf\* with their laws (internally: Π′, inclusion, lift) | PiMember 221, PicG 177, UcG 79, LfN 162, LfG 114, USub 111, NatG 87, GenPt 157, PicNat 195, LfPic 207 | 1510 | B and A (LfN: C) |
| (the hierarchy is strictly cumulative, sumcoll §3.4) | IterativeSetLift 129, IterativeLift{Compose,Laws,Pi} 168, StageLift 93, StageCompose 43, StageDown 109, CodingLift 125 | 667 | B |
| (M\* is a model) | GModel 216, GModelInst 51 | 267 | A |
| §4: section, id′_Γ, reify, Thm 4.1, Cor 4.2, Lemma 4.3, Cor 4.4 | Section 120, Reify 228, Decide 78, PiInjective 162 | 588 | C |
| N2 (not in cocan1; one paragraph on paper) | N2Struct 145, N2Glued 60, IfBase 108, IfNe 166, IfCl 82, IfFun 97, IfNat 143, IfG 38, IfLaws 69, IfUp 117, IfNatS 122, IfNatG 148 | 1295 | A |
| | **total** | **10 639** | |

## 2. Totals by main source

| source | lines | share |
|---|---|---|
| C, content | ≈ 1 300 (Telescopes, RawCode, Points, PiIface2-3, Structure, §4) | 12 % |
| V, iterative sets and coding | ≈ 770 | 7 % |
| B, stages (stage files, codes pic/uc/lf, the U files) | ≈ 2 750 | 26 % |
| A, external bookkeeping (glued CwF, Π\*, Π-iso, record, N2) | ≈ 5 800 | 55 % |

Groups that mix two sources are counted under their main source. In the
B row, the U files are about half content and the code files contain A.
In the A row, the Π\* files contain the content of R′ (the Kripke predicate
itself).

## 3. Where the size comes from

- **The definition of M\* as a model (A, about 2 400 lines).** The paper
  takes this from one sentence: GluedCwF1-4, GCtxSet, GModel, GModelInst
  and the Π-iso files. Internally the equations of M\* are the equations of
  M together with equalities of functions of the topos. Externally, every
  glued component carries a matching proposition and a naturality, and every
  point of G.A carries a member that is moved by a transport.
- **Π\* (A, about 1 600 lines for four bullets).** The internal Π over
  Elem(|A|ρ) becomes an interface at a telescope (domain, codomain and
  five propositions), a singleton form of the predicate, and two
  naturality files for reflect (PiReflNat, PiRNat). Internally, reflect
  is natural for free.
- **Codes of the universe (B, about 2 200 lines).** In sumcoll §5.2 the
  predicate T′ of a code of U_n takes values in the metatheory's universe.
  With a strictly cumulative hierarchy, pic\* is Π′, uc\* is the inclusion
  and lf\* is the identity. Here V[k] is not V[t], so each code needs a
  stage-k structure, a lift to the stage of the type, and an equation
  between the two (lift-memT, liftT-o, liftT-inj). Experiment 1 showed
  that a smallness predicate does not remove this: the members of U_n
  must form a small type, so the lift stays a map.
- **N2 (A, about 1 300 lines for one paragraph).** The eliminator is a
  case split on the member, and the member of a restricted point is a
  transport. Most of the files restate the canonical form of a point
  (IfFun.ResPt, IfLaws.SecPt) or the naturality of the two cases (IfNat,
  IfNatS, IfNatG). Experiment 2 shared the point constructions: 9 lines.

The content of §2–4, written out externally, is about 1 300 lines. The
rest is A (about 55 %) and B (about 26 %). Of the two, only B could be
removed by a change to the checker (cumulative inductive types, so that
liftM is the identity). A is the cost of working outside the internal
language.
