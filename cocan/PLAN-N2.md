# PLAN-N2: the type N2 (Bool) with dependent elimination in T_E

Decided 2026-12-12 (user): T_E only, in a fork inside cocan (the Ehrhard
side files that split on the syntax stop being symlinks to
../russell-initiality, which stays as published); cocan no longer imports
the Russell bridge (erasure, T*, L18/L19, A/F/C, Thm 20, RGAT, RSem).
The eliminator is a term over G.N2 (as q is), applied by substitution.

## Syntax (GAT.seg)

  gbool                       type
  gtt, gff                    terms
  gif (C c0 c1)               term over G.N2

  gt-bool     G wf                         |- G   bool
  gm-tt/ff    G wf                         |- G   tt, ff : bool
  gm-if       G.bool |- C,  G |- c0 : C[sec tt],  G |- c1 : C[sec ff]
                                           |- G.bool   if C c0 c1 : C
  ge-bool-sb  D |- s : G                   |- D   bool[s] = bool
  gm-tt-sb, gm-ff-sb                       |- D   tt[s] = tt : bool
  gm-if-sb    D |- s : G   (if C c0 c1)[lift_bool s]
                             = if C[lift s] c0[s] c1[s] : C[lift s]
              (over D.bool[s]; the right side typed by context conversion)
  gm-if-tt/ff (if C c0 c1)[sec tt] = c0 : C[sec tt]   (ff likewise)
  gm-eif      congruence in C, c0, c1
  no eta for bool

Russell erasure is dropped from the fork (it was used by the bridge only).

## Order

1. Syntax fork: GATCheck (BoundedSyntax = TSyntax, TTyping, GAT, GPresup,
   GCxEq: cx-sym/cx-trans moved out of RGAT), GAT, GPresup, RawCode
   (gen-code.py), ElemCode.
2. Models: EhrhardTEModel (fields bool, bool-nat, tt, ff, tt-nat, ff-nat,
   elim, elim-nat, elim-tt, elim-ff), the set model EhrhardV* (bool = the
   two-element iterative set), TEInterp* (denotation, soundness).
3. Initiality: InitSorts/InitOps*/InitModel* (term model operations),
   InitUniq*, InitExist*, InitHom* (morphism fields and their laws).
4. Glued model: a structure for N2 at every stage (predicate: tt, ff, or a
   neutral family; quote tt/ff/neutral; reflect = neutral), tt*, ff*,
   elim* by cases with its naturality and the two beta laws; GModel,
   Section, Reify, Decide (Cor 4.2 then covers N2), PiInjective.

## Status (2026-12-12, night): COMPLETE

DONE and checking (../segc . changed):
- 1. syntax: GAT (gbool gtt gff gif + 11 rules), GPresup (br-sb, all
  presuppositions), GCxEq, RawCode.
- 2. models: EhrhardTEModel has `bools : N2Str[cwf]`.  N2Str: N2, N2-nat,
  tt2, ff2, tt2-nat, ff2-nat, if2, if2-tt, if2-ff, if2-nat; its derived
  members (n2sub, n2up, BrT, CmS, brS, brMv) come from module N2Paths so
  that a model built elsewhere can state them.  Set model: vBools
  (EhrhardVModel, boolV, if by cases, all laws refl/funext).
  TEDenote (gbool/gtt/gff; gif defined over g.X by a guard X = N2),
  TEInterpBool (if-down + the 11 soundness cases), TEInterpSound.
- 3 (part): term model.  InitOpsN2 (N2, tt2/ff2 = OpConst, if2 = OpIf by
  choice over representatives), InitModelN2 (N2-n, const-n, if2-n, the
  laws N2-nat, const-nat-gen, if2-tt/ff, if2-nat-gen by GAT rules on
  normalised representatives), InitModelAt.mkN2At.

- 3 (rest): initiality.  Hom has one more field n2-laws : LN2 ctx ty tm
  (InitHomN2: ty-N2, tm-tt, tm-ff as Term' paths, tm-if RELATIONAL: for
  any u over ext' (ctx G) N2' related to the image of the motive and
  v0, v1 related to the images of the branches, the image of if2 is
  related to if2' u v0 v1).  InitHomRelN2: if-cong, rel-N2/tt/ff, rel-Br,
  rel-if (at any related context), Canon (the canonical related data).
  InitHomStepN2: ag-N2/tt/ff/if.  Sig/Ext (tail T18 = LtmLf * LN2,
  prop-LN2), Id (if-cong), Comp (IfComp: move F's motive to the
  canonical context, lift the branches, F's law mapped by G, G's law).
  Existence: InitExistN2 (ex-ty-N2, ex-tm-tt/ff, ExIf via tm-tot of the
  raw eliminator at tel (ext c N2) = gN (tel c)), InitExistHom.ex-n2.
  Uniqueness: InitUniqClsN2 (cl-bool, cl-const, ClIf), InitUniqCaseN2
  (case-gt-bool, case-gm-tt/ff, IfCase), InitUniqInd (11 branches).
  Slowest: InitUniqCaseN2 2.3 s (IfCase.ag), InitExistHom 2.3 s (ex-n2).

- LfN: the four new raw forms go to glf (not codes of products).
- 4 (part): glued model.  N2Struct (members: tag true with a closed
  boolean c and the proposition term = c; tag false with a neutral family;
  quote gtt/gff/family at a; reflect = tag false; K = gbool; Nst X,
  nst-nat), N2G (N2G, N2G-nat, bE, bE-eq, bG; ttG, ffG).

- 4 (rest): if* and its laws, in the glued model (all level s).
  IfBase   M-level laws: prj-up, q-up, up-sec, n2-eta (a substitution
           into G.N2 is n2up o sec b), ext-sub-eq, fibre.
  IfNe     neutral case: NeCore (G, Cm, c0, c1, Z, qZ): the raw term
           (gif K n0 n1)[gsec gbool nb] (K the normal type of Cm at the
           point ptK over Z.N2, n0/n1 the quotes of the branch data) and
           its denotation (if-down, sec-down, tm-sub-down); NeAt: the
           family at a' <= own point (if2-nat, n2-eta), the element datum.
  IfCl     closed case: ClAt: w is the point of the section by bG c
           (ext-sub-eq, ext-pt-eq2), the branch datum moved over Cm at w
           and acted on to the term of if2 (etot-eq); Pd: in the total
           space it is the branch datum.
  IfFun    ifE/ifF by the tag of the member, ifMatch; n2-etot-act; ResPt:
           a restricted point is the canonical point with the acted-on
           member (the member of gres is a transport, so the split needs
           this form).
  IfNat    naturality: ClNat (branch naturality, q-res), NeNat (RNat of
           the structure of Cm, refl-tot-eq over PiReflNat.ob-eq, raw
           terms equal by gres-o and nef-raw).
  IfG      ifG = (if2, (ifF, (ifMatch, ifNat))).
  IfLaws   bnatG (tt2-nat*, ff2-nat* by el-tr), ifBeta (if2-tt*, if2-ff*
           by el-eq: SecPt, ClAt.Pd).
  IfUp     UpG: the explicit glued n2up (base n2up of M, keeps the
           member); UpEq.up-eq: the transported lift is UpG (sub-tr).
  IfNatS   the statement of if2-nat* over any U and any branch-type
           paths; RawNat: NeCore.raw at sg q equals the one at q over D.
  IfNatG   if2-nat*: at UpG by el-eq (base: if2-nat of M; data: split on
           the tag), then path induction along up-eq.
  GModel.gBools is the glued N2Str; Section.projN2 (refl, refl, refl,
  if-cong).  Reify, Decide, PiInjective unchanged and checking.

Full check from a fresh server (../segc . all): 172 modules, 0 failed,
13.9 s; slowest files Section 4.15 s (projN2 3.7 s), InitUniqCaseN2
2.4 s, InitExistHom 2.3 s; every If* file under 0.1 s.
