# HANDOFF: simplify and clarify the normalisation proof in unit/cocan

Written 2026-12-12 at the end of the session that added N2 (PLAN-N2.md).
For a fresh session.  Read this file first, then PLAN-NBE.md (the design of
the formalisation) and PLAN-N2.md (the last addition).

## 1. Where things stand

unit/cocan formalises cocan1 §2-4 for T_E (Π, Tarski universes U_0 : U_1
with lf/el-lf, N = 1) plus N2 (Bool with dependent eliminator if2, a term
over G.N2).  Everything checks:

    cd unit/cocan ; timeout 58 ../segc . all     # 172 modules, 0 failed, ~14 s

  - the glued model M* (GModelInst.gModel), the section and the projection
    (Section), reify and Theorem 4.1 (Reify), Cor 4.2 decidability of
    judgemental equality (Decide), Cor 4.4 injectivity of Π (PiInjective);
  - no new axioms: the module parameters of All.seg (univalence `ua`,
    replacement `images`, `surjections`; `fe` is derived from `ua`).

Size: 263 .seg files, about 41 000 lines (including the copied
Ehrhard-side initiality development).  Nothing is committed (the user's
rule: no commits unless asked).

## 2. The user's diagnosis (2026-12-12)

"The translation in Unit is very complex since we cannot use internal
language.  But also there is a problem in V without cumulativity."  The
two are independent sources of size:

(A) External presheaf bookkeeping.  cocan1 and sumcoll.pdf §5.2 work in
    the internal language of presheaves over renamings (families over
    ρ : ψΓ, ρ').  Here: telescopes, weakenings (Hom, a proposition), points
    (Z, w) with Le, restriction of structures, neutral families NeF over
    lower points, points of G.A with gres/ExtAct.  The N2 eliminator alone
    took ~1000 lines (IfBase .. IfNatG) for what is a few lines on paper.
    Typical cost: the member of `gres` of a point of G.A is a transport,
    so a case split on it is stuck until the point is rewritten into a
    canonical form (IfFun.ResPt, IfUp.UpG, PiExt.MkExt/mkext-eta,
    GenPt.Key: four instances of one pattern).

(B) Stages.  Computability predicates take values in iterative sets V
    (user ruling: V, not U, because Ty of the glued model must be a set and
    U is not; Gylterud's V' is).  V[k] = W U_k T is a different inductive
    type at each level.  Unit is cumulative on universes (A : U k gives
    A : U l) but (i) inductive types are per level, so V[k] is not V[t],
    and (ii) there is no covariance under Π: a family `A -> U l` is not a
    `A -> U s+` (hence the recurring Prelude[l] vs Prelude[s+] split,
    e.g. PL.Sigma-path, PL.ap in the If* files).  Consequences: the
    re-coding liftM : V[k] -> V[t] (IterativeSetLift), the lift of
    structures (StageLift), its composition (StageCompose), its
    injectivity (StageDown.liftT-inj), CodingLift, and level parameters
    k j t s in 17 files (~1700 lines: UStruct, UnivAt, UnivEl, PicG, UcG,
    LfG, PicNat, LfPic, ...).

## 3. What sumcoll.pdf says that bears on this

https://www.cse.chalmers.se/~coquand/sumcoll.pdf (four lectures; text
extracted with pdftotext).

  - §3.2: cumulative universes in a model: T_i, lifting T_ij with STRICT
    coherence T_j(T_ij X) = T_i X, T_jk(T_ij X) = T_ik X, T_ii X = X and
    reflection T_i(Π_i X Y) = Π (T_i X)(T_i Y).  T_E has this form (lf,
    el-lf, lf-pic; lf-lf is vacuous for N = 1, NOT for N >= 2).
  - §3.4: in the set model T_ij X = T_i X = X: Grothendieck universes are
    nested, so all coherence is trivial.  This is what V[k] -> V[t] lacks.
  - §5.2: at a universe the normalisation structure is a quadruple with
    X' : Elem(T_n X) -> U_n, i.e. valued in the metatheory's universe.
    With a strictly coherent metatheory hierarchy, lifting a structure is
    composing with T_kt and el-lf*, lf-lf* are the metatheory's own
    equations: no stage files at all.
  - §5.5: V' (Gylterud) is a set, U is not: the reason for V here.

## 4. Experiment 1: one V with a stage predicate, for one stage pair

Question: can the stage apparatus be replaced by ONE V (the top one) and a
smallness predicate, so that lifting is the identity?

Analysis done so far (check it, do not trust it):

  - Naive version fails.  Put V_k := Σ x : V[t]. Small_k x (Small_k x:
    every index type of the tree is in U k).  The universe U_n needs, at
    each point, the SET of stage-k structures as a code of V[t]; its index
    type would be Σ (st : Struct at t). small st, which lives in U t+,
    one level too high to be the index type of a V[t] code.  So a small
    copy of the stage-k structures is unavoidable.
  - The small copy can come from REPLACEMENT, which is already a parameter
    (Replacement.seg: Images, Image.carrier : U l with an embedding into
    B, for B locally small).  liftM : V[k] -> V[t] is already shown to be
    an embedding (IterativeSetLift: lift-refl, lift-isIt).  So "the
    stage-k part of V[t]" = the image of liftM, which is small, and
    structures of stage k become structures of stage t whose predicate
    codes lie in that image (a proposition).
  - If that equivalence is available once, then: lift of structures = the
    identity (StageLift disappears), composition of lifts = refl
    (StageCompose disappears), injectivity = the image inclusion is an
    embedding (StageDown.liftT-inj becomes a projection), and UStruct,
    UnivAt, LfG, PicNat, LfPic lose their level juggling.

Test protocol (one pair (k, t) = (l, l+), in a SEPARATE directory, e.g.
unit/cocan-stage/, copying only what is needed; do not edit unit/cocan):
  1. define Small_k on V[t] as the fibre of liftM (a proposition: liftM is
     an embedding) and show Σ x. Small_k x ≃ V[k];
  2. define structures of stage t with small predicates, and the
     equivalence with structures of stage k (StageLift.liftSt one way);
  3. re-derive StageCompose.liftT-o and StageDown.liftT-inj from it and
     compare sizes and times with the present files (StageLift 93 lines,
     StageCompose 43, StageDown 109, CodingLift 125).
Kill criterion: if step 2 needs transports inside UStruct/UnivAt-style
code (instead of `ap` along paths of points: PLAN-NBE Choices 1-4), or
costs more than the files it replaces, stop and report with numbers.

Second option, a checker change (ASK THE USER FIRST, it is his checker
design): covariance of Π in its codomain for universes (A -> U l <= A -> U
s+).  It would remove the Prelude[l]/Prelude[s+] duplication but not the
per-level V.

## 5. Experiment 2: a toolkit for points of G.A (the (A) side)

The same argument is written four times: a point of G.A is determined by
its substitution, its point of G under p, and its element datum in the
total space ETot (ext-pt-eq2); hence a point produced by gres, by a lift or
by a transported substitution equals an explicit canonical point.
Instances: PiExt (MkExt, mkext-eta, mkext-res), GenPt (LiftMk, Key),
IfFun.ResPt, IfUp (UpG, UpEq via GluedCwF3.sub-tr), IfLaws.SecPt.
Task: one generic file stating
  - canonical points for a type whose structure does not depend on the
    point of G (like N2G = Nst X, and the universe structure Ust X), with
    the member unchanged under restriction up to act;
  - "a transported lift is the explicit lift" for such types (UpEq
    generalised: any A with an explicit substitution of points);
then rewrite the N2 files (IfFun, IfUp, IfNatS) on it and measure.  The
N2 part is the best test bed: it is recent, self-contained and its proof
plan is in PLAN-N2.md.

## 6. Experiment 3: clarify (a map, not code)

Write, for the user, a two-column map from the paper proof (cocan1 §3-4 /
sumcoll §5.2, internal language) to the files: each internal line ->
the external lemmas that implement it, with line counts.  This makes
visible which costs are (A), which are (B), and which are genuine
content.  Follow the user's paper style: concise, no failed attempts.

## 7. Rules of the house (all binding)

  - No commits unless the user asks.
  - Every single file checks in under 10 s (`../segc . check F` after a
    `../segc . stop` gives honest times; `all` and `changed` answers may be
    cached).  An overrun is a defect: split the file or the declaration
    (explicit `ap` instead of `apH`; halves of a conversion are often fast).
  - Every shell command under 60 s: `timeout 58 ../segc . changed`.
  - New .seg files follow seg/WRITING.md (read it); header comment saying
    what the file proves, then the declarations.
  - No type classes; no ring solver; equations proved as a mathematician
    writes them.
  - Say "no new axioms" and name the Theory parameters, never "no axioms".
  - Report whether a target theorem checks, not counts of lemmas.
  - ../russell-initiality is published: never edit it.  cocan has copies
    of the files it changed; a symlink is replaced by a real copy before
    editing (cp F x.tmp && mv x.tmp F).

## 8. Seg pitfalls met in this development

  - `split` has no default case; splits and data only as the body of a
    top-level or module-level definition, never in `let`/`where`.
  - No shadowing ("name already declared"); `l` is often a level name.
  - `U` is a keyword: not a variable name.
  - A file module and an inner module with the same name clash
    (IfCl.IfCl was renamed ClAt).
  - Opening a file brings its module aliases; the EARLIER open wins
    (PiReflNat's BS shadowed N2Struct's BS: use `module PR = PiReflNat[s]`).
  - No module aliases in `where`; a record value is not a module.
  - apH/transH infer hidden arguments by same-head matching; when it fails
    give trans/ap explicit types (PL = Prelude[l] for families into U l).
  - Struct is right-nested: L = c.2.1, act = c.2.2.1, RNat = c.2.2.2.1.2.2,
    KFam = c.2.2.2.2.
  - A missing record field is a global SCOPE ERROR that stops the check.

## 9. Files to read first

  PLAN-NBE.md (Choices 1-4 and the universe design), PLAN-N2.md,
  Structure.seg, GluedSorts.seg, GluedCwF2.seg (extG, ExtAct, ext-pt-eq2,
  SecG, LiftG), PiExt.seg, GenPt.seg, IterativeSetLift.seg, StageLift.seg,
  StageDown.seg, UStruct.seg, UnivAt.seg, Replacement.seg, then the N2
  files IfBase .. IfNatG.
