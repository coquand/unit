# Handoff: step (b) of hcat-cat-coherence.tex (2026-11-26)

Formal step (b): slices, coherent restriction (fact 3), cocartesian maps.
No new axioms. Four new files, all imported in segment **Structure**
(All.seg, line after `import SquareGeom ; import ProdHomSet ;`).
**Nothing is in Coh2 or Coh3.**

Check: `./segc sag/hcat check PullbackUnique Restriction Cocartesian CocartesianPullback`
gives 4 modules, 143 declarations, 0 failed, 0.12 s. `./segc sag/hcat changed`
gives 173 modules, 0 failed. A fresh `seg All.seg --opened` gives 4136 declarations,
0 failed, 17.9 s. Every new declaration opens at most 10 definitions.

## What is proved (Structure, level 1)

`PullbackUnique.seg`
- `cone-post f g c u`; `pb-comparison-post` (the axiom's comparison is cone-post of
  `canonical-cone`, by refl); `has-up` (universal property), `has-up-prop`;
  `Pullback f g = (P : Cat) * (c : Cone f g P) * has-up f g P c`; `pb-pullback`.
- `set-base A = (X : Cat) -> isSet (Map X A)`; `cone-eq-legs`; for a set base:
  `cone-post-comp`, `cone-post-id` (functoriality of the cone presheaf).
- `iso-id`, `Iso-to`, `IsoFrom`, `iso-path`, `path-iso`, `iso-path-retract`,
  `retract-contr`, `Iso-to-contr` (from cat-univalence only).
- `Gap` (gap map, `gap-iso`, `iso-up`, `to`, `from`, `from-to`), and
  **`pullback-contr f g sA : isContr (Pullback f g)`** for a set base;
  `pullback-path`, `pullback-paths-contr` (paths between pullbacks form a contractible type).

`Restriction.seg`
- `Over P`, `restrict v X = (pb X.2 v, pb-pr2 X.2 v)`, `over-of`, `restrict-over` (refl),
  `posetal-set-base` (is-posetal A gives set-base A, via posetal-hom-is-set).
- `Paste` (pasting of two pullback squares, set bases P and Q): `pasted`, `Phi`, `Psi`,
  `Phi-equiv`, `post-factor`, **`paste-up`** (the pasted cone has the universal property),
  `pasted-pullback`.
- `Iterated`: `two-step`, `coherence`, `coherence-unique` (contractible path type),
  `restrict-restrict`; top-level
  **`restrict-restrict pP pQ v u X : restrict u (restrict v X) = restrict (v o u) X`**
  for P, Q posetal.
- `restrict-along` (equal maps give identified restrictions), `restrict-along-unique`
  (target posetal: the identification is unique), `restrict-square` (two factorisations
  v o u = v1 o u1, the schema for d_i d_j = d_(j-1) d_i).

`Cocartesian.seg`
- `Ext f` (2-simplices with first edge f), `horn-vertex`, `Problem p f`, `solve p f`,
  `is-cocart p f` (solve is an equivalence), `is-cocart-prop`, `CoLift`,
  `isCoCart p` (merely, by truncation), `isCoCart-prop`, `CoCart P`, `CoCart-over`.

`CocartesianPullback.seg`
- `pb-map-eq` (set base), `PullbackLift`: `base-dom`, `Lift.lift-mor`, `Lift.lift-over`,
  `Lift.lift-dom` (the lift in pb p u of a lift in E, without the cocartesian property).
- Statements only (types, not proved): `HornNatural F s`, `CoCartStable`.

## Findings for the proposal

1. **Fact 3 needs posetal bases at level 1.** The proof that pullbacks are unique, and
   pasting, use functoriality of the cone presheaf: cone-post c (u w) = cone-post
   (cone-post c u) w and cone-post c 1 = c. On the legs this is associativity / unit
   (level 1). On the squares, for an arbitrary base A, it compares composites of
   reassociators of four maps, presumably the pentagon and triangle (as for
   `sq-comparison-natural`, `sq-cone-pre-id` in Coh2). When Map X A is a set for all X
   (A posetal: every Delta n), the squares lie in a set and the laws are free. Every
   restriction in the proposal is along maps between posets, so fact 3 holds in the
   generality used, at level 1. The general case was not attempted.
2. **Cocartesian, definition.** Defined from 2-simplices, without composition or
   Hom-map (Hom-map-of-comp is Coh2). `Problem` compares images in P on morphisms only.
   This is the right notion when Ob P is a set (posetal P). The general notion would
   compare vertex paths of p o s with images of those of s (4-fold reassociators); not
   stated.
3. **Stuck: stability of cocartesian fibrations under pullback (`CoCartStable`).**
   What is proved: the lift exists in pb p u, has the right domain and lies over m
   (`PullbackLift`). What is open: that it is cocartesian. The intended proof is base
   change of `solve p` over the set Map Delta2 P. That needs `HornNatural a s` for the
   projection a : pb p u -> E. This is an equation between paths in Ob E (not a set),
   built from reassociators of (a, s, d0i, I0), so presumably a pentagon instance. So
   this step appears to need Coh2. It is not done, either in Coh2 or by a level-1
   argument. A level-1 route would need a definition of cocartesian with no vertex
   paths in E (e.g. horns as maps from a category Lambda^2_0, which needs pushouts or
   full subcategories, SW14/SW10).
4. **Not done.**
   - Uniqueness of cocartesian lifts (Rezk). isCoCart is a proposition here only by
     truncation.
   - Step 4: general face maps d_i : Delta n -> Delta (n+1). Only `FaceMap.face` exists.
     CoCart-level restriction is blocked by item 3. The Over-level identities are
     available through `restrict-square` once the d_i and the paths d_i d_j =
     d_(j-1) d_i are constructed (posetality of Delta makes those paths unique).

Not committed (as instructed). Only All.seg was modified among existing files.

## 2026-11-26 (second worker): stability under pullback WITHOUT Coh2

**Answer: (i).** With cocartesianness stated by maps over the base (no path
between objects of E in the notion), stability of cocartesian fibrations under
pullback along maps of posets is proved in segment **Structure** (generic
horn) and **Structure.Pushouts** (the horn Lambda^2_0). Nothing in Coh2.

New files (no existing file modified except All.seg):
- `CocartesianFibre.seg`, imported in Structure after `CocartesianPullback`
  (67 declarations). Uses only the parameters of PullbackUnique and univalence
  (for `fib-square-contr`).
- `HornLambda.seg`, in a NEW nested segment `Structure.Pushouts` (sibling of
  Coh2, after it), whose parameters are SW14 in general form:
  `po t l`, `po-r`, `po-b`, `po-comm`, `po-is-pushout : Squares.is-pushout-square
  (new Square[A, B, C, po t l, t, l, po-r t l, po-b t l, po-comm t l])` (18 declarations).

Check: `./segc sag/hcat check CocartesianFibre HornLambda`: ok, 0 failed.
`./segc sag/hcat changed`: 175 modules, 0 failed, 14.88 s. Fresh
`seg All.seg --opened`: 4226 declarations, 0 failed, 18.36 s. Every new
declaration opens at most 11 definitions (BC-ret 11, BC-sec 10).

Definitions (`CocartesianFibre`):
- `MapOver p X s = (t : Map X E) * Id (Map X P) (comp p t) s` (Map_{/P}(X,E) over s);
  `res p i s : MapOver p K s -> MapOver p L (comp s i)` (restriction along i).
- `Horn (L K : Cat) (i : Map L K) (j : Mor L)`: a horn datum, arbitrary.
  `is-cocart p f = (s : Map K P) (y : MapOver p L (comp s i)) -> Id (Mor E) (comp y.1 j) f
   -> isContr (fib (res p i s) y)`; `CoLift`, `isCoCart` (merely), `isCoCart-prop`,
  `CoCart P = (X : Over P) * isCoCart X.2` (a subtype of Over P).
  The only path in Map I E is the hypothesis `y j = f`; no equation about it is used.
- `HornLambda`: `Lam = po I0 I0` (I +_One I), `lam01`, `lam02`, `horn-maps`
  (Map Lam X ~ cocones), `horn-incl : Map Lam Delta2` (cocone (d01, d02),
  `H.symH d02-start`), `horn-incl-01/02`; `is-cocart`, `isCoCart`, `CoCart` =
  `Horn[Lam, Delta2, horn-incl, lam01]`.

Proved:
- `fib-square-contr`: fibres along a square with two vertical equivalences and
  a homotopy (any homotopy) transfer contractibility (eqind twice + `fib-homotopy-contr`).
- `BaseChange[E,P,Q,p,u,sP,sQ]`: `BC X t s e : MapOver q X t -> MapOver p X s`
  (q = pb-pr2, a = pb-pr1, e : u t = s), `BC-equiv` (inverse by the gap map;
  both round trips: legs + second components in the sets Map X P, Map X Q),
  `res-BC` (naturality in the shape: the reassociator on first components, set on second).
- `Horn.Stable.edge`: a f' p-cocartesian => f' q-cocartesian (set bases P, Q).
- `Horn.Stable.Lift.colift`, `Horn.Stable.isCoCart-stable`, and
  **`Horn.cocart-stable E P Q p u pP pQ : isCoCart p -> isCoCart (pb-pr2 p u)`** (P, Q posetal);
  at the horn: **`HornLambda.cocart-stable`**.
- `Horn.restrict-cocart` (CoCart P -> CoCart Q along v : Q -> P, posets),
  `restrict-cocart-over` (refl: underlying object is `Restriction.restrict`),
  `cocart-path`, **`Horn.restrict-cocart-square`** (v u = v1 u1 => the two iterated
  restrictions of a cocartesian fibration are equal, from `restrict-square`);
  `HornLambda.restrict-cocart`.

Why no pentagon: the old obstruction (`HornNatural`) compared vertex paths in
Ob E. Here the base change is an equivalence of fibres `MapOver`, whose path
components live in Map X P or Map X Q (sets, P and Q posetal); the only
non-set data, maps into E or E', are moved by maps (a o -, - o i) and one
homotopy (`res-BC`, the reassociator), and contractibility is transported
along the square. No equation between homotopies is ever needed.

Open / not done:
- Comparison of the new `is-cocart` (at Lam) with `Cocartesian.is-cocart`
  (edges of 2-simplices) or with the Hom-form (Map(e',x) ~ Map(e,x) x_{Map(pe,px)}
  Map(pe',px)): not stated. That the Lam-definition is the intended notion is
  justified informally only (horn-maps gives Map Lam X ~ pairs of arrows with a
  common source; Segal for Delta 2).
- `is-cocart` is not shown to be a proposition (it is a Pi of isContr; easy).
- General face maps d_i : Delta n -> Delta (n+1) and paths d_i d_j = d_(j-1) d_i:
  not constructed; `restrict-cocart-square` is the schema they plug into
  (posetality of Delta makes the input path unique).
- Uniqueness of cocartesian lifts; Axioms Collage/Descent; (C2), (C3).

## 2026-11-26 (third worker): Face maps

Step 1 of the plan: face maps and the face identities, on maps and on diagrams.
Four new files; no existing file modified except All.seg (four `import`s added
to existing lines). Nothing in Coh2.

- `OrdFace.seg`, segment **Structure**, after `import OrdMonotone` (it needs only
  `ord-sucI`, `any-leqOrd-top`; no Cat parameter). 19 declarations.
- `SimplexFaces.seg`, segment **Structure**, after `SimplexRetractValues`
  (uses `vob`, `vob-ext`, `vob-pre`, `Delta-posetal`, `ord-to-mor-fn`). 29 declarations.
- `RestrictId.seg`, segment **Structure**, after `CocartesianFibre`
  (parameters of PullbackUnique only). 14 declarations.
- `FaceRestrict.seg`, segment **Structure.Pushouts**, after `HornLambda`. 20 declarations.

Check: `./segc sag/hcat check OrdFace SimplexFaces RestrictId FaceRestrict`: ok,
0 failed. `./segc sag/hcat changed`: 179 modules, 0 failed, 14.78 s. Fresh
`seg All.seg --opened`: 4308 declarations, 0 failed, 18.90 s. Each new declaration
takes 0.00 s and opens at most 9 definitions (`edge-tgt`).

Conventions. Ord (n+1) = Ord n + 1 with the top `inr tt`. `inl : Ord n -> Ord (n+1)`
keeps the value. `ord-sucI n : Ord n -> Ord (n+1)` is x |-> x+1. The identity
d_j d_i = d_i d_(j-1) (i < j) is written with j = j'+1, i <= j', i, j' : Ord (n+1).

Proved:
- `OrdFace`: `is-ord-mono`, `OrdMap n m` (monotone maps of ordinals), `id-ordmap`,
  `const-ordmap`, `ord-le-refl`. `ord-face n i : Ord n -> Ord (n+1)` (i : Ord (n+1),
  misses i), `ord-face-mono`, `ord-face-map`, `ord-face-top`. **`ord-face-face n i j le x`**:
  ord-face (n+1) (j+1) (ord-face n i x) = ord-face (n+1) (inl i) (ord-face n j x).
  `ord-degen n i : Ord (n+1) -> Ord n` (i : Ord n), `ord-degen-mono`, `ord-degen-map`,
  `ord-degen-face` (s_i d_i = 1), `ord-degen-face-suc` (s_i d_(i+1) = 1),
  `ord-edge-le` (inl i <= i+1).
- `SimplexFaces`: `simp n m phi : Map (Delta n) (Delta m)` for phi : OrdMap n m (clause 2
  of `Delta-posetal m` applied to x |-> c20^-1 (phi (c20 x))), `simp-vob` (its vertex action
  is phi), `hom-to-ord-le`, `simplex-maps-set` (Map (Delta n) (Delta m) is a set),
  `simp-ext`, `simp-comp-vob`, `simp-comp-eq`, `simp-square`, `id-vob`, `simp-id`.
  **`coface n i : Map (Delta n) (Delta (suc n))`**, **`codegen n i : Map (Delta (suc n)) (Delta n)`**.
  **`coface-coface n i j le`**:
  comp (coface (n+1) (ord-sucI (n+1) j)) (coface n i) = comp (coface (n+1) (inl i)) (coface n j).
  `codegen-coface` (s_i d_i = 1), `codegen-coface-suc` (s_i d_(i+1) = 1),
  `face-is-coface-top` (FaceMap.face n = coface n (inr tt)).
  **`vertex-incl n k : Map (Delta 0) (Delta n)`** (k : Ord n).
  **`edge-incl n i : Map (Delta 1) (Delta (suc n))`** for the edge {i, i+1}, i : Ord n.
  Note the index: the edges of Delta (n+1) are indexed by Ord n, and Delta 0 has no edge.
  `edge-ord`, `edge-ord-mono`; `edge-src`, `edge-tgt`: the edge composed with the vertex
  0 or 1 of Delta 1 is the vertex `inl i` or `ord-sucI n i`.
- `RestrictId`: `IdPullback[E,P,p,sP]` (`id-cone` has the universal property, `id-up`,
  `id-pullback`); `restrict-id pP X : X = restrict (idMap P) X` (P posetal).
- `FaceRestrict`: `restrict-simplex n m v : CoCart (Delta m) -> CoCart (Delta n)`
  (HornLambda.restrict-cocart with Delta-posetal), `restrict-simplex-over` (refl),
  `restrict-simplex-comp` (u^* v^* = (v u)^*), `restrict-simplex-along`,
  `restrict-simplex-id` (1^* D = D), `restrict-simplex-retract`.
  **`dface n i : CoCart (Delta (suc n)) -> CoCart (Delta n)`**, **`sdegen n i`**.
  **`dface-dface n i j le D`**:
  dface n i (dface (n+1) (ord-sucI (n+1) j) D) = dface n j (dface (n+1) (inl i) D)
  (from `restrict-cocart-square` and `coface-coface`). `dface-sdegen`, `dface-suc-sdegen`
  (d_i^* s_i^* = 1 = d_(i+1)^* s_i^*).
  Spine: **`vertex-restrict n k`**, **`edge-restrict n i : CoCart (Delta (suc n)) -> CoCart (Delta 1)`**,
  `edge-src-restrict`, `edge-tgt-restrict`: the edge i restricted to its source or target
  is D restricted to the vertex `inl i` or `ord-sucI n i`.

Name clash to note: `OrdMonotone.restrict` (monotone maps) and `Restriction.restrict`
cannot both be opened. `FaceRestrict` uses `OM.ord-sucI` qualified.

Not done or open:
- s_i s_j and d_i s_j for i != j, j+1 (the other degeneracy identities). They follow by
  the same pattern (ordinal identity by recursion, then `simp-square`), but they are not
  written.
- Uniqueness and coherence of the identifications on diagrams: the map-level paths lie in
  a set (`simplex-maps-set`) and the paths of pullbacks are unique
  (`Iterated.coherence-unique`). No statement about higher coherence of `dface-dface`
  between different factorisations is made.
- The equivalence CoCart(Delta n) ~ Chains n (other worker). Only the restrictions it
  needs are exported: `edge-restrict`, `vertex-restrict` and their endpoint compatibilities.

## 2026-11-26: Collage, Descent, Segal for Cat

Step 2 of the plan in hcat-cat-coherence.tex. New files (no existing file modified
except All.seg): `Collage.seg` (segment **Structure.Pushouts**, after `FaceRestrict`),
and a NEW nested segment **Structure.Pushouts.Straighten** whose parameters are the
axioms, containing `CollageCoCart.seg` and `SegalCat.seg`. Nothing in Coh2.
FaceRestrict (`dface`, `edge-restrict`, ...) is not used: the legs of the Lemma-26
square are used directly.

Check: `./segc sag/hcat check Collage CollageCoCart SegalCat`: 3 modules, 88
declarations (24 + 2 + 62), 0 failed, 0.04 s. `./segc sag/hcat changed`: 182 modules,
0 failed, 17.69 s. Fresh `seg All.seg --opened`: 4402 declarations, 0 failed, 18.84 s.
Every new declaration opens at most 14 definitions (E21 14, E01 13, end-glue 12,
E56 12; mostly type names Cn, T2, EqOver, Arrows).

### Constructions (proved, `Collage`, level 1)
- `Arrows = (A B : Cat) * Map A B`; `D1 = Delta 1`; `v1-Delta1 = top 1`.
- Collage: `coll-incl f = pair (idMap A) (v1 o !) : A -> A x Delta 1`;
  `Coll-cat f = po (coll-incl f) f`; `coll-cone`, **`coll-proj f : Coll-cat f -> Delta 1`**
  (pushout map of the cocone (v1 o ! on B, pi2 on A x Delta 1)); `CollOver x : Over D1`.
  Formulation: A x {1} of the note is replaced by A (A x One ~ A), so no comparison map
  is needed; the pushout is the note's pushout up to that equivalence.
- `F0 D = D.1.1` (total space over One); `rc-top n`, `rc0`, `rc1`, `rc-face n`,
  `rc-last n` (HornLambda/Horn `restrict-cocart` along top n, v0, v1, face (n+1),
  lastedge (n+1)).
- `Glue n = (D : CoCart (Delta (n+1))) * (E1 : CoCart D1) * (D|top = E1|v0)`;
  `glue-path` (from `restrict-cocart-square` and `square-commutes (n+1)`),
  **`glue-res n : CoCart (Delta (n+2)) -> Glue n`**; `Descent n` (its statement).
- `tgt-path m : lastedge m o v1 = top (m+1)`; `end-glue n D : F0 (rc1 (rc-last n D)) =
  F0 (rc-top (n+2) D)`.

### Axioms (parameters of Straighten) -- NOT proved
- `coll-cocart x : HornLambda.isCoCart (coll-proj x.2.2)`: the collage is cocartesian.
  NOT proved (the cocartesian property of a pushout needs maps out of Delta 2 into a
  pushout; nothing available). Then `CollageCoCart.Coll x : CoCart D1`.
- `coll-equiv : isEquiv Arrows (CoCart D1) Coll` (Axiom 1).
- `coll-src x : F0 (rc0 (Coll x)) = x.1`, `coll-tgt x : F0 (rc1 (Coll x)) = x.2.1`:
  the fibres of the collage at 0 and 1. Axioms: they are pullbacks of a pushout along a
  vertex (universality of colimits in Cat), not derivable from SW1-SW14 as available here.
- `cocart-one E : isCoCart (bang E)`: every category is cocartesian over the point.
  Axiom here; a proof needs that identity edges are cocartesian (Lambda^2_0 horns with
  a degenerate first edge fill uniquely), which uses unit laws of composition (CompLaws,
  Coh2).
- `descent n : Descent n` (Axiom 2), only at the squares Sq (n+1) of Lemma 26. Note:
  the axiom names the squares directly; that they are pushouts (`lemma26-square`) is in
  Coh2 and is not used, so the theorem below has no Coh2 dependency.

### Theorems (proved from the axioms, `SegalCat`)
- `CatChain n B` (chains ending at B, CatChain 0 B = Top, CatChain (n+1) B =
  (X : Cat) * CatChain n X * Map X B), **`CatChains n = (B : Cat) * CatChain n B`**,
  `end n c = c.1`. Name: `Chains` clashes with the module `Chains` (M6), hence
  `CatChains`; the recursion (c : Chains n) * (B : Cat) * Map (end c) B holds up to
  reassociation (M6 style, as HChain/TC).
- Generic (level l+): `sig-fib`, `sig-base`; `EqOver A B ea eb` (equivalence with
  ends commuting), `eo-then`, `eo-inv`.
- `F0e : CoCart One ~ Cat` (from cocart-one and `cocart-path`).
- **`segal-suc n : EqOver (CoCart (Delta (n+1))) (CatChains (n+1)) (F0 o rc-top (n+1)) end`**
  by induction (`segal-one`; `Step[n, ih].step` = composite E01 (descent), E21^-1
  (collage), E23 (ap F0), E34 (coll-src), E45 (ih over Cat), E55 (change of base along
  ih), E56 (contraction of the gluing vertex)).
- **`segal-cat n : Equiv (CoCart (Delta n)) (CatChains n)`** for all n; `segal-end`.
- (C2), statement only: `long-edge = d02 o eval-pt`, `rc-long`, `spine2 f g`,
  `centre2 f g = (segal-cat 2)^-1 (spine2 f g)`, `comp' f g = coll-equiv.sec (rc-long
  (centre2 f g))`, **`C2 f g : U = Id Arrows (comp' f g) (A, C, g o f)`**. Not proved.

### Open
- (C2): stuck on the restriction of `centre2` to the long edge 02. Descent only
  determines the restrictions of the centre to face 2 (= {0,1}) and to the last edge
  {1,2}; nothing in the axioms computes its restriction to {0,2}. The note's argument
  (a map Coll(g o f) -> E|02 over Delta 1, an equivalence since both are cocartesian
  with the same fibres and transport) needs a recognition principle "a map over Delta 1
  between cocartesian fibrations that is an equivalence on fibres (and commutes with
  transport) is an equivalence", which is not available; with coll-equiv one would also
  need the transport functor of a cocartesian fibration over Delta 1 to be the third
  component of chi. So (C2) does not look provable from the present package alone.
- Proving coll-cocart, coll-src, coll-tgt, cocart-one from SW axioms; the general form
  of Descent (all pushouts), and its compatibility with the Lemma-26 instance.
- `segal-cat` is not compared with the restrictions of FaceRestrict (`edge-restrict`,
  `vertex-restrict`): compatibility with all spine edges (not only the last) is not
  stated.

Not committed.

## 2026-11-26: Axiom package

Task: shrink the parameters of `Structure.Pushouts.Straighten` without Coh2.
Straighten itself is NOT modified (its parameters are unchanged). New files only;
All.seg: four new `import` lines and one new segment, each on its own lines.
Nothing in Coh2.

New files:
- `DegenerateEdge.seg`, segment **Structure** (after `RestrictId`), 45 declarations.
- `CocartOne.seg`, segment **Structure.Pushouts** (after `HornLambda ; FaceRestrict`), 43.
- `CollageFibres.seg`, segment **Structure.Pushouts** (after `Collage`), 14.
- `SegalCatIso.seg`, in a NEW segment **Structure.Pushouts.StraightenIso**
  (sibling of Straighten, after it), 7.

Check: `./segc sag/hcat check DegenerateEdge CocartOne CollageFibres SegalCatIso`: ok,
0 failed. `./segc sag/hcat changed`: 186 modules, 0 failed, 15.6 s. Fresh
`seg All.seg --opened`: 4516 declarations, 0 failed, 21.2 s. Every new declaration takes
at most 0.01 s and opens at most 17 definitions (`pi02-eq`, `pi12-eq`: the refl lemmas
"by definition" of the composite equivalences; the rest at most 13).

### 1. cocart-one is a theorem
**`CocartOne.cocart-one (E : Cat) : HornLambda.isCoCart (bang E)`**, the same type as
the parameter. The lift of any m : Mor One at e is `id-mor e`, and
`OverPoint[E].is-cocart-id e : HornLambda.is-cocart (bang E) (id-mor e)`.
No unit law of composition is used. The proof:
- `DegenerateEdge` (level 1, Structure): `sigma0 = codegen 1 0 : Delta 2 -> Delta 1`;
  in the set Mor (Delta 1), by `mor-eq-by-ends`: `sigma-d01` (s_0 d01 = id v0),
  `sigma-d02-d12`, `sigma-d12` (= last-edge 0). `DegPairs[E, phi, h]`: pairs
  (f, g, phi f = dom g) with f = id e are equivalent to Mor E by g (`equiv`; the
  round trip by `idJR` and contractibility of `Vert x`, no path equation).
  `Degenerate[E]`: `W` = 2-simplices with first edge an identity; `second12 : W ~ Mor E`
  (t |-> t d12, from Segal SW6 and `DegPairs` at phi = cod); `Psi g` = the degenerate
  simplex (g eval-pt) s_0; `Psi-second` (Psi inverts second12, by injectivity);
  **`degenerate-long-edge w : t d02 = t d12`** (a 2-simplex with degenerate first edge
  has long edge = second edge: the left unit law in simplex form, at level 1).
- `CocartOne`: over One, `forget-equiv : MapOver (bang E) X s ~ Map X E`;
  `toW`, `pi12` (Sigma_e PW e ~ W ~ Mor E), `lam-pairs`, `toB`, `pi02` (via `horn-maps`:
  Sigma_e QB e ~ DegPairs[phi = dom].T ~ Mor E, z |-> z lam02); `long-second`
  (pi12 ~ pi02 o Rtot, by degenerate-long-edge); `Rtot-equiv` (cancel-equiv),
  `Rf-equiv` (fibrewise-from-total); `SigmaFibre` (fib F b is a retract of the fibre of
  (a, q) |-> (F a, q)); `ext-contr`; `is-cocart-id` (fib-square-contr).
- The previous worker's claim that this needs unit laws (CompLaws, Coh2) is therefore
  wrong for this notion of cocartesian: the needed fact is a statement about 2-simplices,
  proved from the codegeneracy and Segal, never comparing paths in Ob E.

### 2. coll-src / coll-tgt as properties
`CollageFibres`: `proj-b`, `proj-r` (the legs of coll-proj, by sec-eq of the pushout);
`Fib0 x = pb (coll-proj f) v0`, `Fib1 x = pb (coll-proj f) v1` (by definition the
fibres `F0 (rc0 (Coll x))`, `F0 (rc1 (Coll x))`); the canonical gap maps
**`src-gap x : A -> Fib0 x`** (a |-> po-r (a, 0)) and **`tgt-gap x : B -> Fib1 x`**
(po-b); `fibre-path` (iso => path, by `iso-path`).
Not provable here: that these maps are isomorphisms needs maps INTO a pushout
(universality of pushouts under pullback along {0}, {1} -> Delta 1, true classically
because these inclusions are exponentiable); no SW axiom available gives it.
Recommended formulation (checked to suffice): parameters
`coll-src-iso x : isIso (CollageFibres.src-gap x)`,
`coll-tgt-iso x : isIso (CollageFibres.tgt-gap x)`. They are propositions about
canonical maps (isIso-is-prop), whereas `coll-src`/`coll-tgt` are arbitrary
identifications whose underlying functor is unspecified; for (C2) one needs to know the
maps on fibres, so the iso form is the one to use. A single "equivalence over Cat x Cat"
statement is the same content as (coll-equiv, coll-src, coll-tgt) and gains nothing.

Segment **StraightenIso** (parameters, in order): `coll-cocart`, `coll-equiv` (with
`\ x -> (CollOver x, coll-cocart x)` for Coll), `coll-src-iso`, `coll-tgt-iso`,
`descent`. `SegalCatIso` derives `coll-src`, `coll-tgt`, instantiates
`module Sg = Straighten[coll-cocart, coll-equiv, coll-src, coll-tgt, CocartOne.cocart-one, descent]`
and exports **`SegalCatIso.segal-cat n : CoCart (Delta n) ~ CatChains n`** and `segal-end`.
So Segal for Cat holds from {coll-cocart, coll-equiv, coll-src-iso, coll-tgt-iso, descent}.
For Straighten itself (owned by another worker) the parameter `cocart-one` can simply be
deleted and replaced by `CocartOne.cocart-one` (same type; CocartOne is imported before
Straighten).

### 3. coll-cocart: NOT proved
Cocartesianness of the collage needs maps Delta 2 -> Coll-cat f (into a pushout);
nothing available constructs them. Proposed cleaner (unchecked) reduction, using
`coll-src-iso`: for e : Ob Coll and m : Mor D1 from coll-proj e, m is one of the three
arrows of Delta 1 (posetal); if m is an identity, the lift is id e and one needs
"identity edges are cocartesian over a posetal base" (a generalisation of
`is-cocart-id`: same proof plus the path component in the set Map Delta2 P, which is
determined on vertices; not written); if m = 0 -> 1, e lies in Fib0 ~ A, so
e = po-r (a, 0) and the lift is the canonical edge po-r (a, 0 -> 1). So coll-cocart
would reduce to the specific axiom "the canonical edges po-r o (a, 1_{Delta 1}) are
cocartesian" (`coll-edge-cocart`, not stated). Not done.

### 4. (C2) and the recognition principle (assessment, nothing checked)
With the Coll formulation, (C2) is Coll (g o f) = E|02 in CoCart D1 (then apply
coll-equiv). A comparison map Coll (g o f) -> E|02 over Delta 1 can be built out of the
pushout (universal property), from composition in Fun (A, E) (Segal SW6 for Fun (A, E));
then the recognition principle (R) "a map over Delta 1 between cocartesian fibrations,
an isomorphism on both fibres and preserving cocartesian edges, is an isomorphism" plus
univalence of Over D1 gives (C2); the separate statement "transport = third component of
chi" is then not needed. (R) does NOT follow from the present axioms by a short argument.
A proof by I-detects-equiv (Mor E ~ Sigma over the three arrows of Delta 1; over the
identities, Mor of the fibres; over 0 -> 1, factorisation through a cocartesian lift)
needs: uniqueness of cocartesian lifts (open), the factorisation (Delta 2 horn, level 1
like `degenerate-long-edge`), and, for "the comparison preserves cocartesian edges",
that a composite of cocartesian edges is cocartesian, which uses 3-simplices of E:
Segal at n = 3 for an arbitrary category is at present only `SegalAll` (Coh2). That is
the one place where Coh2 may re-enter. Recommendation: do not add (R) to Axiom 1; first
try to prove it at level 1, and add `coll-edge-cocart` (3.) since it gives the
cocartesian edges of Coll (g o f) explicitly.

### Summary of the package
- Now theorems: `cocart-one` (CocartOne.cocart-one); `coll-src`, `coll-tgt` (from the
  iso forms, SegalCatIso).
- Remaining (StraightenIso): `coll-cocart`, `coll-equiv` (Axiom 1), `coll-src-iso`,
  `coll-tgt-iso` (canonical maps to the fibres are isomorphisms), `descent` (Axiom 2 at
  the Lemma-26 squares).
- Coherence: none of the remaining statements mentions comp-assoc, comp-id-l/r or a
  composite of reassociators; coll-src-iso/coll-tgt-iso are about pullbacks of a pushout,
  coll-cocart and coll-equiv about the collage, descent about restriction. The one
  axiom suspected of hiding a unit law (cocart-one) is gone. Whether descent + Axiom 1
  imply the pentagon/triangle for the GIVEN comp is exactly (C2) + (C3), open; they do
  carry all coherence for the internal comp' (by design).

Not committed.

## 2026-11-26: hcat-segal instance

Step 3 of hcat-cat-coherence.tex: the hcat-segal interface instantiated with data read
off diagrams. **Proved: spine compatibility of `segal-cat` for n = 2, 3, 4; the degree-2
and degree-3 data, so composition, unit laws and the associator of hcat-segal, read off
diagrams. OPEN: degree 4 (cell4/horn4), hence the pentagon.** Nothing in Coh2. No
existing file modified except All.seg (new import lines only). Nothing in sag/hcat-segal
modified.

### How hcat-segal is made available (option (a), with renamed links)
A file is inserted once per program under its file name (app/Main.hs `expand`), and no
name may be shadowed; hcat already has HigherCat, Constructions, Composition,
Associativity, CompLaws with other contents, and `Cat` is the Wild parameter. So:
- relative links in sag/hcat: `SemiSegalBoundary3/4`, `SemiSegalTetrahedra`,
  `SemiSegalNormalize`, `SemiSegalPentagon` -> ../hcat-segal (same names);
  `SSHigherCat`, `SSConstructions`, `SSComposition`, `SSAssociativity`, `SSCompLaws`
  -> ../hcat-segal; `SSFibreLemmas`, `SSSigmaEquiv`, `SSHcompPentagon` -> the hcat files.
- `SemiSegalIface.seg`, imported in segment **Theory before Wild** (All.seg line after
  `import PullbackExact`): segment `SemiSegal` with exactly the parameters (same types) of
  hcat-segal's SemiSegal, each SS file followed by an alias `module HigherCat =
  SSHigherCat ;` etc. Nested in three segments (degree 2 + identities + unit triangles;
  `Three`: cell3/horn3; `Four`: cell4/horn4) so the degrees can be instantiated in
  turn. unit-left/right are moved before cell3 (they only use cell2); no type changes.
- The hcat-segal `Hom` is opaque; instances are written between
  `transparent SemiSegalIface.SemiSegal.SSConstructions.Hom ;` and `opaque ..` (locks are
  global and positional).

### New files (Straighten unless said)
- `DiagramPoints` (segment **Structure**, after DegenerateEdge), 20 decl: restriction points
  `TP P X k = (w : Delta k -> P) * Pullback X.2 w`, `Th`, `Vt`, `cp`; **`TP-set`** (a set:
  the coherence of restriction is reduced to paths in a set), `tpath`, `tcell`; pasting
  `Hl`, `G` (Th (G u t) = restrict u (Th t) by refl); `mk-d`, **`assocH`** (pasting is
  associative by a path whose image by Th is refl).
- `DiagramEdges`, 29: `chi = Coll^-1`, `cs`, `ct`, `mv`, **`arr`** (the functor of an edge
  diagram, moved along given vertex identifications), `arr-cc`, `cc-pt`, `Zc`, `Ed` (edge
  functor of a point), **`EdgeNat`** (naturality along paths of points), `Face[..].vt-bc`,
  **`Face[..].BC`** (base change to a face).
- `DiagramSimplices`, 41: `vk`, `vtx-eq`, `edg` (edge i -> j), `mv-trans`; `Simp[n, X]`
  (vertices `x k`, edge functors `e i j`); **`FaceOf[n, k, X, tau, phi, hv, c]`**: `fv`
  (vertex k of a face is vertex phi k of X), **`fedge`** (its edge functors are those of X).
- `DiagramCells2`, 70: `Sp2`, `Bd2`, `sp2`, `bd2`, **`cell2 f g h`** (diagrams over Delta 2
  with boundary path), `bd2-path`, `sig-contr`, `Level2[sp2-eq].horn2`; `arr-move`,
  **`arr-Coll`** (the edge of Coll x is x.2.2, via the contractible fibre of Coll); `Vx`,
  `deg`, `kap`, **`ident a`** (identity edge: functor of the degenerate edge of the
  constant diagram); **`Units[a, b, f].unit-left`, `.unit-right`** (s_0^*, s_1^* of Coll f;
  the degenerate edge is moved to `ident` along a path of 0-diagrams chosen through the
  equivalence Vx, so no equation between non-image paths is needed).
- `SegalSpine`, 200 (task 1): `Unfold` (refl lemmas: `segal-cat (m+2)` and `segal-end` read
  off Step), `SegalStep.Phi`, `segal-step` (the last map of the chain is `arr (rc-last X)`
  along glue-path/end-glue: J in the fibre of sig-base and of Coll), `Step`, `Imgs[m, X]`
  (`Img`: images of paths of points; `img-eq` = TP-set; images of restrict-restrict,
  restrict-along, restrict-square), `img-lift`, `maps-D1`, `L1`, `SpineStep`; `ch2`, `ch3`,
  `ch4` (chains of the Simp vertices and spine edges);
  **`Thm2[X].path : segal-cat 2 X = ch2 X`, `Thm3[X].path : segal-cat 3 X = ch3 X`,
  `Thm4[X].path : segal-cat 4 X = ch4 X`** (with the end compatibilities used by the
  induction), `ch2-equiv`, `ch3-equiv`, `ch4-equiv`, `sp2-equiv`. So the i-th map of the
  chain of D is, for every edge i, the edge functor of D (chi of the edge restriction, moved
  along vertex identifications) for n <= 4; `L1` is the case n = 1 for any edge.
- `SegalInstance`, 5: **`module W2 = SemiSegalIface.SemiSegal[l+, Top, \ C -> Cat,
  \ C a b -> Map a b, \ C a -> ident a, cell2, Level2[sp2-equiv].horn2, unit-left,
  unit-right]`**; **`dcomp`** (= W2.Composition.hcomp, the long edge of the centre of the
  2-horn), **`dcomp-unit-l`, `dcomp-unit-r`** (hcat-segal CompLaws).
- `DiagramCells3`, 56: `tri-map`, `Tri[n, Y, i, j, k, ..].cell, .q` (2-cell of a face,
  triangle-path), `Bd3`, `bd3`, `hp3`, **`cell3`**, `prS`, `canS`, `canS-prS` (J on the three
  q's), `hp3-equiv`, **`horn3`**, `cell3g`, `horn3g`, **`module W3 = W2.Three[cell3g, horn3g]`**,
  **`dassoc f g h : dcomp (dcomp f g) h = dcomp f (dcomp g h)`** (= W3.Associativity.hcomp-assoc).

### Check
`./segc sag/hcat check SemiSegalIface DiagramPoints DiagramEdges DiagramSimplices DiagramCells2
SegalSpine SegalInstance DiagramCells3`: 8 modules, 0 failed (fresh server: SegalSpine 200
declarations 1.31 s). Fresh `seg All.seg`: 5158 declarations, 0 failed, 20.90 s (none of the new
declarations among the slow ones listed). One `./segc sag/hcat changed` run (machine shared
with another worker) reported OVERRUN (10 s) at `SegalSpine.SpineStep.eR1`; it checks in a
fresh server and in the fresh full check, but eR1/eR0 (conversion of `\ W -> F0 (rc1 W)`
with `restrict (top 1)` through `ap-comp`) are the declarations to watch.

### Open: degree 4 (cell4, horn4), hence `SemiSegalPentagon.pentagon`
Not an interface mismatch: every component can be stated (W3.Four[cell4, horn4] would give
`pentagon`). cell4 h q would be the fibre of bd4 : CoCart (Delta 4) -> Horn4 x Missing4, and
horn4 follows exactly as horn3 from `ch4-equiv` (`Thm4` is done) once bd4 exists. **Stuck on
the tetrahedron components t0123, t1234, t0124, t0134 of bd4 X.** Each is
`SemiSegalNormalize.Compare.to` of a 3-cell (sigma^* X, Pi_sigma), where Pi_sigma : bd3
(sigma^* X) = (X's data on sigma) must be a path in (h : Horn3) * Missing h, including its
q-components. Those compare the triangle-path of a 2-face reached through sigma
(FaceOf of FaceOf) with the triangle-path of the same 2-face of X: an equality of two
elements of cell2 over the same boundary, i.e. a 2-cell between two boundary paths
`bd2-path(fv, fedge)`. Vertex components are images of paths of points (free by TP-set),
but the edge components are the `fedge` proofs (BC then EdgeNat, built by J), and one needs
their coherence (fedge along a composite face = composite of fedges), a 3-dimensional
statement. It should follow from TP-set as well (all ingredients are images of paths in
sets, plus the proposition isCoCart), e.g. by re-expressing Ed as a function of a set of
configurations (points and paths of points) so that fedge is ap of a path in a set; not
done. The degree-2/3 data do not need it (only existence of boundary paths).

Also open: (C2)/(C3) (comparison of dcomp, dassoc with the given comp, comp-assoc).

Not committed.
