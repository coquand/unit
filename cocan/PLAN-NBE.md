# PLAN-NBE: the normalisation model for T_E (cocan1 §2–4, externally)

Goal: for the term model TM of T_E (Π, Tarski universes U_0, U_1; N = 1),

  reify : El Γ A → GE   with   reify a denoting a   (Theorem 4.1 of cocan1),

hence judgemental equality of TM is decidable (Cor 4.2: a = b iff
reify a = reify b, and GE has decidable equality), and Π is injective
(Cor 4.4: reify (Π A B) = gpi (reify A) (reify B)).  No new axioms:
univalence and replacement, the parameters of All.seg.

cocan1 works in the internal language of the presheaf topos over
telescopes.  Here everything is external, and arranged so that every
equation of the glued model M* is an `ap` along a path of points, never a
dependent transport.  Four choices do this.

## Choice 1: a thin base category (Telescopes.seg, done)

Objects: the telescopes X of TM (TEInterpBase.Tel).  Y → X: Y is X followed
by n types (a weakening).  Hom Y X is a proposition (hom-prop), so the
category laws are free; sub h = p^n is a functor (sub-id, sub-p, sub-o).
Weakenings suffice for Kripke quantification: the variables are the only
neutral terms created, gsb gq (gwk n), whose denotation is computed from
sub h (no syntactic renaming, no renaming lemmas).

## Choice 2: points carry their term, the order is a proposition

A point over (X, T) is (Z, w, o) with Z a telescope, w ∈ Term Z = Σ S. El S,
and o : Over — some h : Hom Z X with w.1 = T⟨h⟩, a proposition.  Points are
ordered by (Z', w') ≤ (Z, w) iff some g : Hom Z' Z with w' = w⟨g⟩ (a
proposition).  Restricting a structure along g : Y → X maps points over
(Y, T⟨g⟩) to points over (X, T) by changing only o: the term w is untouched,
so normal forms at a point (which depend on Z and w only) do not move.

## Choice 3: neutrals are families, quotes are single terms

  Nf Z w      = Σ t : GE. TmDown t Z w.1 w.2       (a raw term denoting w)
  NfTy Z S    = Σ K : GE. TyDown K Z S
  NeF p       = for each point p' ≤ p, an element of Nf p'.Z p'.w
               (no coherence between the members)

Restriction of NeF is precomposition, so its laws are those of ≤ (free).
quote gives one raw term at each point; reflect takes a family.  No
naturality is asked of quote or of the normal types K; reflect is natural
(a proposition).  Kripke function spaces carry no naturality condition
either: η in M* comes from the naturality of the ELEMENTS of M*.

## Choice 4: glued components are non-dependent, matching is a proposition

A structure at stage s over (X, T)  (cocan1 §3.1, slice-indexed):
  pred : points over (X,T) → V_s,  act along ≤, act-id, act-o
  K    : type-points over (X,T) → NfTy
  q    : (p) → Ix (pred p) → Nf p
  r    : (p) → NeF p → Ix (pred p),  natural
Restriction Res(c, ψ) = precomposition with a point map ψ; then
Res(Res(c, φ), φ') = Res(c, φ ∘ φ') is `ap Res` on a path of point maps
(funext of proposition paths).
M*: a type over (Γ, Γ') is (A, s) with s : points of Γ* → Σ T0. Struct(X,T0)
(non-dependent), a matching proposition (s π).1 = A ρ, and naturality
s (π·g) = Res (s π) g.  Elements likewise.  Each equation of TEModel in M*:
the TM part is TM's equation, the glued part an `ap` on points, the rest
propositions.

## Contexts of M* (GluedSorts, GluedCwF1-4, done)

A context of M* is (G, family): at each (X, r : ctx X -> G) an iterative
set of level s (the stage of the predicates), with an action along
weakenings taking the equation r o <h> = r1 as an argument.  Points
GPt G X = (r, x) are then small (U s), so predicates may quantify over
them.  The fibre of G.A at (X, r) is dependent: (x, z, proof) with z an
element of the type of A at (p o r, x) and a member of its predicate; the
action moves the restricted element datum (eres) to the structure of A at
the restricted point along the naturality path of A (tr-pair: a transport
in the family EF over the set STot).  Every equation of the CwF is the
equation of M plus a pointwise equality of point maps (sub-eq, ty-eq,
el-eq), proved by short chains of ptS and tr-pair paths.  gCwF : CwF[s+].

## The Π-structure (done: gProducts : PiStr[s+, gCwF], PiStrG.seg)

For A : TyG G, B : TyG (G.A) and a point p of G at X, the structure of
Π A B at p lies over (X, Pi TA0 B0) with TA0 = A[p], B0 = B[lift p].  Its
predicate at a point a over it (proof oa) is the Kripke space

  (c : TPt) (g : Hom c.1 a.1) (o : OverT c X TA) (y : pred of A at c)
     -> (u' : El (B-type)) * (pred of B at u') * (u', B-type) = app a g c

where TA = type of A at p, the A-structure is that of A at the
restriction of p to c.1 (along o), and the B-structure is that of B at
the point of G.A built from (c, o, y).  The arguments depend on X and p
only, not on a: the action along b <= a is  phi |-> phi(c, g0 o g, o, y)
with the proposition rewritten -- no transport.  Naturality in p (TNat)
and Pi-nat are ap on paths of G-points; the only change of domain is the
proposition o, handled by one lemma (PiV over equivalent propositions).

As built, the structure is G-free: a function of an INTERFACE at a
telescope Z (alpha, delta, beta at every hom into Z, with six propositions),
so every hom is an argument and interfaces are never restricted.  The
predicate at a point is a Kripke family that is NATURAL (Krip = Krip0 *
KNat; cocan1's R'(w) is the internal presheaf Π), in the singleton form KS
(quantify the structure with a path from alpha, the result with a path from
beta), so the action is transport-free.  Files: PiIface1-3, PiReflNat,
PiRNat, PiIfaceEq, PiStruct (structure of data, Res = precomposition by
refl), PiExt, PiGlued (Pi*), PiNat (Pi-nat*), PiIso1-6 (application funG,
abstraction lamG, the two laws, pi-iso-G), PiIsoNat (Pi-iso-nat*), PiStrG.
Key lemmas: KT.canon (a value is the canonical value at its element datum),
appD-nat2 (application commutes with restriction, from KNat and PVI),
elt-eq (elements over PS D are equal iff data, terms and canonical values
are).  Lemmas whose type states sres of a product structure = PS of the
restricted data are proved over abstract data and instantiated: at concrete
data the conversion costs seconds.

## Universes and the V-stages

N = 1 is fixed in All.seg (N : Nat = suc zero): the stages are concrete
levels.  Members of U_0 are structures of stage l, members of U_1 of
stage l+; the structure of U_0 itself is of stage l+ (so that it is a
member of U_1), every type of M* has a structure of stage s >= l++.

reIx P (StageLift): a member of V[k] re-coded in V[t], indexed by Ix P
itself, so Ix (reIx P) is Ix P BY DEFINITION.  The lift liftSt of a
structure re-codes its predicates and keeps every other component;
restriction commutes with it by definition.  Two structures differing
only in the coding of the predicates (repred) are equal when the codings
agree member by member (repred-eq); lifting in two steps is lifting in
one (StageCompose, by liftV-compose).

U_n (UStruct[k,t].UStr[n]): over any (X, T) with UT (every type point
over (X, T) has type U_n).  Member at a point a: UMem a = (sb : STot of
stage k) * (nf : NeF a) * ok, ok the proposition that sb.1 is the
decoding of the term of a.  act = sres and precomposition; quote = nf at
a; reflect = the neutral structure on the decoding (normal types gel of
the codes); K = guu.  Coded in V[t] (umemV) with index UMem a by
definition.  Restriction precomposes UT by definition (res-ustr).

UnivAt[k,t,s].UA[n]: Ust X = U_n with the lifted universe structure;
univG (U*_n), univ-natG; dm (the stage-k structure of an element datum
over Ust, moved along its EMatch path; dm-irr, dm-char, sb-tr);
decodeG (El* a: lift of dm at every point); codeSubG (as the TEModel
record forms code-sub); decode-natG.

CodingLift[k,s]: LE x y (lift of x is y as a multiset) for empty set,
singletons, pairs, numerals, telescopes, terms, points, the leaves
(liftM-compose), propositions, re-coded members, and Sigma/Pi codes
stated on members (module SP: generic statements cannot assume the index
types equal, the concrete uses check by conversion).
PiIface1: KripV is now mkV Krip kripEnc kripInj (named coding, the
injectivity being that of the Sigma code), so that PS is BY DEFINITION
a repred of itself.
PiMember[k,s].PM (over A, B with lifted structures, tyOf): KK.Pk, the
stage-k Kripke code with Ix Pk = Krip by definition; memD (PS over data
whose interfaces are ifaceG of points, predicates Pk), memD-eq, resW,
res-memD (refl, stated for ABSTRACT data: at concrete data the same
conversion takes 5-10 s), memT, memT-nat, lift-memT (lift = piSt, by
repred-eq + encEq).

UnivEl[k,t,s].UE[n]: elU-eq (element data over universe structures are
equal when terms, member structures and normal codes are), MkU (an
element of U*_n from a code and natural members; dec-mkU: its decoding
is by definition the lift of the members' structures).
PicG[k,t,s].PC[n].Pic[G,a,b]: picG (pic*), el-picG (el-pic*).  Normal
code at q: gpic ta tb (ta from a's member at q, tb from b's member at
the MkExt point over Z.(A at q), liftPath: its substitution is lift q;
tbm moves along decode-nat to up-code; pic-nat moves the code).

UcG[k,j,t,s].UC[m,n,lt].Uc[G]: ucG (uc*), el-ucG (pointwise refl: the
member is the stage-j structure of U_m, whose lift IS Ust_m).
StageDown[k,t]: liftT-inj (the lift of stage-k structures is injective:
reIx injective, fibres propositions, down o up = id by definition).  Use
it for every equation between members: compare the lifts at stage s.

DONE 2026-12-11 night (session "Unit representation in cocan formalisation"):
  LfN.seg    lfN (lift pushed through gpic of level m, decided by eqN),
             lfN-down (inversion of the denotation of gpic: the dom of a
             bind is a Sigma; level proof moved by idJ on le-prop).
  LfG.seg    lf*, el-lf* (member = liftT_{k,j} of a's structure; nf =
             lfN of a's code read at its own point, as in PicG).
  USub.seg   sub-mkU: code-sub of a MkU element is a MkU element given
             Pc (codes of M), Psb (member structures), Pnf (normal codes);
             zOf/z-irr/taOf (a datum over Ust and its normal code).
  NatG.seg   uc-nat*, lf-nat* (by sub-mkU).
  GCtxSet    gctx-set (isSetCtx).
  GModel.seg the TEModel[1] record gModel over gCwF at level l+++, all
             fields by splits on the indices (byLv, Two, abs3), MODULO two
             arguments of module GM: picNat : PicNat, lfPic : LfPic.
             Checked: 220 modules, 0 failed, ~9 s.

DONE 2026-12-11 (later): PicNat and LfPic discharged, M* complete.
  GenPt       the generic point of G.A over Z.B (GenP.mk1), its
              independence of the point (mk1-irr) and of the type (sing);
              LiftMk.lift-mkext; Key.key: the up-code sends the generic
              point of D.A2 to that of G.A, in the total space of points
  PicNat      pic-nat* by USub.SubMkU (Pc: pic-nat of M and PcGen; Psb:
              lift-memT, pi-nat-G, liftT-inj; Pnf: z-irr and Key.key)
  LfPic       lf-pic* by el-eq/elU-eq (Psb via liftT-o; Pnf via
              lfN-pic-eq and keyE, a path induction on el-lf*)
  GModelInst  gModel : TEModel[1] = GM[picNatG,lfPicG].gModel, every field
              proved (lfPicG's conversion is split in two, L01: the whole
              conversion overran 10 s, each half is fast)

## After the record: the section and reify (cocan1 §4)

DONE 2026-12-11 (night), in module Norm (l) of All.seg, which instantiates
Nbe at M := TMAt[l,l] with the codes of ElemCode (elemV, and typeV, added:
a type is coded by the raw types of its representatives, typeV-inj):
  Section  (a) proj : Hom gM TMAt[l,l+++], first components, every law
           refl (the universe fields split on the index: down computes on
           (zero,h) and (suc zero,h)); (b) sec = existence, ps = pi o sec,
           ag = uniqueness2 ps id; sec-ctx/sec-ty/sec-tm: the first
           components of the section are the identity
  Reify    (c) genPt X : a point of sec(ctx X) over X whose substitution
           is the identity (in the total space), by induction on X: empty
           telescope from nilG along ctx-nil; X.A by Step (the generic
           point MkExt of sec(X).sec(A), moved along ctx-ext; identity by
           ExtId.gen: ext-eta + extS-irr after path induction on sec-ty);
           (d) reifyTy X T = K of sec T at genPt X, reifyTm X T t = quote
           of the member of sec t there; thm41-ty, thm41-tm: they denote
           T and t (TyDown, TmDown)
  Decide   (e) eqT/eqGE: Boolean equality of raw expressions (trees of
           RawCode.enc), sound and reflexive; Cor 4.2: decEl/decTy with
           -sound and -complete (via tm-functional, ty-functional)
Theorem 4.1 and Cor 4.2 are stated for the contexts ctx X of telescopes X
of the term model (every context is one, InitExistMaps.tel).

DONE 2026-12-12: (f) Cor 4.4, PiInjective.seg (after Decide in Norm):
  reify-pi   reifyTy X (Pi A B) = gpi (reifyTy X A) (reifyTy X.A B): ap of
             KT (the K of a glued type at a point) along sec.ty-Pi; then
             gpi Anf Bnf by definition (PiK); Anf by gres-id twice; Bnf by
             GenP.mk1-irr + GenP.sing (A1 = A by RT.PTy) in the total space
             of points, reaching Step's ptE, and kt-mv (B* moved along
             ctx-ext reads at the moved-back point, i.e. id'_{X.A})
  cor44      Pi A B = Pi A' B' -> (A,B) = (A',B') in (T : Ty) * Ty (X.T),
             by piDom/piCod on GE, ty-eq (thm41-ty + ty-functional) and
             cod-eq (path induction on A = A').
  Whole check 238 modules, 0 failed; PiInjective 0.5 s.

DONE 2026-12-12: speed.  The four slow declarations (Section.proj 5 s,
GModelInst.picNatG 2.8 s, PiMember.PM.res-memD 2.1 s, LfPic NF.Ptb 1.2 s)
had one cause, in the checker: two term models, TMAt[l,l] (under M*) and
TMAt[l,l+++] (TMk), have the same operations at levels down[l] n0 and
down[l+++] (zero,h); the chains of definitions met at InitOpsU.decode etc.
with these arguments, and after a head step the checker tried only strict
equality, so it opened decode (the quotient construction) and compared the
unfoldings (110 000 comparisons of the two downs in proj).  Fix in
src/Seg.hs compareBy: after each head step try convNames (strict, or the
same definition at convertible arguments).  cocan 19.5 s -> 5.6 s, nothing
above 1 s (proj 0.48 s); run-tests.sh unchanged; pv/eval 18.5 -> 2.6 s.

## Files and order

1. Telescopes      thin base category                          DONE
2. Points          points, order, Over, point maps, Nf, NfTy, NeF, variables
3. Coding          V-codes of Tel, Ty, El, Term, Sub, GE, points, props
4. Structure       Struct_s, Res, the structures of U_n (q, r), neutral types
5. PiStruct        the Π-structure (cocan1 §3.2)               DONE (PiStrG)
6. Glued*          M* : TEModel[1], the projection π : M* → TM a morphism
7. Normalisation   section s : TM → M* (initiality at the level of M*),
                   id'_Γ, reify, Theorem 4.1, Cor 4.2, Cor 4.4
