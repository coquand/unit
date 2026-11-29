# Handoff: formalise the homotopy lemma (gabber-recollement.tex, Lemma 3.5)

Source: `unit/doc/gabber-recollement.tex`, Lemma 3.5 (checked carefully on
paper, 2026-11-02). Read `../seg/WRITING.md` before writing any `.seg` file.
Proposed home: a new directory `sag/gluing-homotopy/`.

## Statement

Let `A` be a commutative ring and `a, b : A` comaximal. Let
`g ∈ GL_M(A_ab)` and `ε(T) ∈ GL_M(A_ab[T])` with `ε(0) = I`. Then there are
`β ∈ GL_M(A_b)` and `α ∈ GL_M(A_a)` with

    g · ε(1) = β · g · α        (images in A_ab).

(Consequence, not part of this task: `P_{g ε(1)} ≅ P_g` for the glued module.)
Represent `GL` as pairs `(C, D)` with `C D = I = D C`.

## Proof (LQ XVI.3.1–3.4, then assembly)

1. **LQ 3.1.** If `P ∈ B[X]`, `P = 0` in `B_S[X]` and `P(0) = 0`, then
   `P(sX) = 0` for some `s ∈ S`. This is mostly in
   `horrocks/PolynomialClearing.seg` (the kernel part).
2. **LQ 3.2.** If `P ∈ B_S[X]` and `P(0) = 0`, then `P(sX)` comes from
   `B[X]`. This is the clearing part of `PolynomialClearing`.
3. **LQ 3.3.** The matrix version of 3.1, applied entrywise.
4. **LQ 3.4.** For `C(X) ∈ GL_p(B_S[X])` there are `s ∈ S` and
   `U(X,Y) ∈ GL_p(B[X,Y])` with `U(X,0) = I` and `U = C(X+sY) C(X)^{-1}`
   over `B_S`. The proof writes `E(X,Y) = C(X+Y)C(X)^{-1} = I + Σ E_j(X) Y^j`,
   clears denominators with `Y ↦ s₁Y`, does the same for the inverse, and
   uses 3.3 (base ring `B[X]`, variable `Y`) to make the lifts inverse over
   `B`.
   - Two variables are needed: the uniformity in `X` is what lets the
     assembly choose `x, y` after `N`. A one-variable version runs into a
     circular dependency, because `N` would depend on `y` and `y` on `N`.
   - Take `B[X,Y]` to be `(B[X])[Y]` (`Poly` over the ring `B[X]`).
   - If `U` works for `s`, then `U(X, s'Y)` works for `ss'`.
5. **Assembly.**
   - Apply 3.4 with `B = A_a`, `S` the powers of `b`, `C = ε`. This gives
     `U₁`.
   - Apply 3.4 with `B = A_b`, `S` the powers of `a`, `C = φ := g ε g^{-1}`.
     This gives `U₂`.
   - Use a common exponent `N` and write `1 = a^N x + b^N y`.
   - Set `β := U₂(b^N y, x)` and `α := U₁(0, y)`. Using `ε(0) = I`, the image
     of `α` is `ε(b^N y)`. Then
     `g ε(1) = φ(1) g = [φ(1) φ(b^N y)^{-1}] g ε(b^N y) = β g α`.
   - Whitehead's identity (gabber-recollement Lemma 3.6(1)) is a separate,
     later step.

## Existing pieces to reuse (check them before writing)

- `horrocks/MonoidLocalization.seg`, `MonoidFractions.seg`,
  `MonoidLocalizationMap.seg`: `A_S` for any monoid `S`, and its map from `A`.
- `horrocks/PolynomialClearing.seg`: LQ 3.1/3.2 for single polynomials, with
  common denominators for finite families.
- `polynomial/Substitution.seg` (`X ↦ p`), `polynomial/Universal.seg`,
  `PolynomialMap`: evaluation, `T ↦ T+sY`, and base change along `B → B_S`.
- Matrices: `exterior/Determinant.seg` (`Mat n = Fin n -> Vec n`, `mmul`,
  `idm`) and `exterior/MnAlgebra.seg`. Pick one representation and keep it.
- The identification `(A_a)_b ≅ A_ab ≅ (A_b)_a` may be the main bookkeeping
  cost. Either define `A_ab` as `(A_a)_b` and transport only once, or
  state the lemma with abstract maps `A_a → C`, `A_b → C` satisfying the
  needed localisation properties.

## Rules

- Every single checker run must take under 60 s (memory
  `shell-timeout-one-minute`). Use `./segc DIR changed` (memory
  `seg-load-cost`).
- Lock each construction right after its characterising lemmas
  (`seg-opacity-principle`).
- No ring solver: write ring identities by hand (`no-ring-solver`).
- Report the theory parameters used; never say "no axioms".

## Status (2026-11-02): DONE, checked

`sag/gluing-homotopy/` (`../segc sag/gluing-homotopy all`: 45 modules, 0.34 s).
The main statement is `Homotopy.Over.Lemma.theorem`. Theory parameters: `univ` (through `fe`,
`propUA`), `images`, `surjections`, the same as `horrocks`; no new axioms.

The statement is more general than the one above. It holds for any commutative square
`A -> A_a -> C`, `A -> A_b -> C`, where `A_a -> C` is *localising at b* and
`A_b -> C` is *localising at a* (`Localising.seg`: clearing denominators plus killing the
kernel by powers). So the identification `(A_a)_b = (A_b)_a` is never needed. A concrete
instance with `MonoidLocalization` has not been written.

Files, in the order of the proof:
- `ExponentBounds`: monotone exponent bounds, with a common bound for finite or matrix families.
- `Localising`: definition of a localising map.
- `PolynomialLocalising`: `R -> C` localising at s implies `R[X] -> C[X]` localising at s
  (LQ 3.1/3.2, without rescaling the variable).
- `ConstantTerm`: `value0`, `tail`, `p = p(0) + X tail p`, and X is regular.
- `Rescaling`: `X |-> cX`, evaluation, and base change, compared by the universal property.
- `MatrixMap`, `Unipotent`, `Conjugation`: matrix algebra.
- `PatchLift`: LQ 3.4 in the form used: inverse F, F' over C[X] with F(0) = 1 lift to inverse
  G, G' over R[X] with `G |-> F(s^k X)`.
- `Comaximal`: powers of comaximal elements are comaximal.
- `Homotopy`: the assembly.

A simplification over the paper proof: the two lifts need not share one exponent N. Lifting
gives b^k1 and a^k2, and comaximality of a^k2 and b^k1 directly gives x and y. So the step
"U(T,s'Y) works for ss'" is not needed.

## Status (2026-11-02, later): Lemma 3.6(1) at the matrix level DONE, checked

`DiagonalProduct.Over.Lemma.theorem` (`../segc sag/gluing-homotopy all`: 48 modules, under
0.5 s; same theory parameters). Same hypotheses as `Homotopy`, plus inverse M x M pairs
(g, g') and (h, h') over C; it gives inverse 2M x 2M pairs beta over A_b and alpha over A_a with
`diag(g,h) = beta diag(gh,1) alpha` (images in C).
- `Blocks`: Fin (m+n) = Fin m + Fin n (`injl`, `injr`, `side`, `join`), `sum-plus`,
  block matrices `blk a b c d` (opaque after `at-ll` .. `at-rr`), `Equal` (equality by
  blocks), `block-mul`, `blk-one`, `map-blk`.
- `Whitehead`: `u`, `lo`, `diag`, `u-left`/`lo-left`, inverses, `diag-mul`, `whitehead`
  (u h' l(-h) u h' u(-1) l 1 u(-1) = diag(h',h), multiplied out from the right), and the
  homotopy `word c X1..X6` (every block times c): inverse `word'`, `word-zero`, `word-one`,
  `map-word`.
- `DiagonalProduct`: eps(T) = word T h' (-h) h' (-1) 1 (-1) over C[T]; eps(0) = 1,
  eps(1) = diag(h',h); then `Homotopy` for diag(gh,1).
Concrete instance DONE: `Localisations.seg` (with `LocalizationIdentities`, `MonoidFractions`,
`MonoidLocalization`, `MonoidLocalizationMap` copied unchanged from `horrocks`; 53 modules,
0.51 s). `Step[x,y,w,xy=w]`: A_x -> A_w (localisations at powers) is localising at y.
`Instance[setA,a,b,comaximal]` takes A_a -> A_ab <- A_b and gives
`HomotopyAt[N].theorem` (Lemma 3.5) and `DiagonalAt[M].theorem` (Lemma 3.6(1), matrix level).
Still open: the module level (P_g + P_h = P_gh + M), which needs glued modules and K_0.

## Status (2026-11-02, evening): Lemma 3.6(1) at the module level DONE, checked

`StableSum.Over.Lemma.theorem` (`../segc sag/gluing-homotopy all`: 65 modules, 0.64 s from a
fresh server; same theory parameters, no new axioms). Hypotheses: those of `DiagonalProduct`
plus `ka : A -> A_a localising at a`, `kb : A -> A_b localising at b`. Conclusion: merely an
isomorphism of A-modules `P_g + P_h ~ P_gh + A^M` (no K_0; step 5 not needed).
Concrete instance: `Localisations.Over.Instance[..].StableAt[M].theorem`, with
`Localisations.Over.Inclusion[x].localising` (A -> A_x localising at x).
Modules are qcqs's `SerreModule` (symlinked with `SerreModuleMaps`, `SerreModuleProducts`,
`RingMaps`); sums are `SerreModuleProducts.Pair`, A^M is `SerreModuleProducts.Over` of
`regular`. New files, in the order of the proof:
- `ModuleIso`: `Iso[Md,Nd]` (a `SerreModuleMaps` Hom over the identity + inverse map),
  `make`, `identity`, `inverse` (the inverse is linear), `compose`, `Sum` (iso of sums).
- `Vectors`: `Vec = Fin N -> R`, `act X u`, `act-mul`, `act-one`, `act-cancel`; `Map`: `map-act`.
- `GluedModule`: `Glue[g]` = P_g = {(u,v) | jb v = g ja u} as a submodule of A_a^M + A_b^M
  (`glued`, accessors `left`/`right`/`member`, `point`, `ext`); `Invariance[g,k,beta..,e]`:
  `P_k ~ P_g` when k = beta g alpha.
- `VectorBlocks`: halves of vectors over Fin(M+M) (`lhalf`, `rhalf`, `cat`, `Halves`),
  `diag-l`/`diag-r` (diag(a,d) acts by halves).
- `GluedSums`: `Diagonal[g,h].iso : P_{diag(g,h)} ~ P_g + P_h`.
- `Equaliser`: `Equalise` (psi localising at s, psi r = psi r' gives s^e r = s^e r'),
  `Combine`, and `Over.preimage`: unique r with ia r = u, ib r = v when ja u = jb v.
- `GluedFree`: `iso : A^M ~ P_1`.
- `StableSum`: the chain P_g+P_h ~ P_diag(g,h) ~ P_diag(gh,1) ~ P_gh+P_1 ~ P_gh+A^M.

## Status (2026-11-02, night): P_g finite projective (step 5) DONE, checked

`GluedProjective.Over.Projective[g,g',gi].theorem : FM.FiniteProjective P_g` (67 modules, 0.73 s;
same theory parameters, no new axioms): P_g is merely a retract of A^(M+M). Proof: StableSum
with h = g' gives P_g + P_g' ~ P_gg' + A^M; gg' = 1 so P_gg' ~ P_1 ~ A^M (Invariance with
beta = alpha = 1, then GluedFree); A^M + A^M ~ A^(M+M).
- `FreeModules`: `free K` (= A^K as SerreModuleProducts of `regular`), `Halving[M].iso`
  (A^(M+M) ~ A^M + A^M), `Retract[P]` / `FiniteProjective P` (the notion of
  chatelet/DescentProjective, for SerreModule), `Summand[P,Q,K,e].retract` (P + Q ~ A^K gives
  a retract).
- Instance: `Localisations.Over.Instance[..].ProjectiveAt[M].theorem`.

Next (see gabber-recollement.tex): a representation of K_0 (or of stable isomorphism classes
of f.g. projectives) so that Lemma 3.6(1) reads [P_g] + [P_h] = [P_gh] + M; Lemma 3.6(2)
needs tensor products P_g (x) P_h = P_{g (x) h} (no module tensor product in this directory
yet; check chatelet/exterior first); 3.6(3) needs bases of F + O^j on A_a, A_b.
Independent of this line: LQ X.5.5 (reduced K_0 is nil, for Lemma `roots`) and weak
cancellation (Lemma `efface`).

## K_0: the options (informal analysis, 2026-11-02)

What gabber-recollement uses: K = K_0 (x) Q, rho(F) = [F]/N; equations k([X] - [Y]) = 0,
i.e. X^k + T ~ Y^k + T; products (tensor) in `roots` (mu nilpotent, LQ X.5.5), `cheap`
(tensoring stable isos with V, W) and `correct` ((1 + tau)(1 - tau/n)^n = 1, tau^2 = 0 by
3.6(2)); restriction K_0(A) -> K_0(A_a) in 3.6(3) and `correct`.

- (A) No K_0: state every equation as a mere stable isomorphism of modules. Enough for
  3.6(1), 3.6(2) (module form, done), 3.6(3), weak cancellation, `cheap`. Not enough for
  `roots` and `correct`, which compute in a Q-algebra with nilpotents; unfolding those
  polynomial identities into module isomorphisms by hand is the wrong level.
- (B) K_0 from projectors: (e, k) with e an idempotent K x K matrix over A, meaning
  [im e] - k; equality = mere stable similarity; + = block sum, * = Kronecker (KRONECKER:
  mixed product, 1 (x) 1 = 1, so idempotents go to idempotents). Small (matrices over A), a set
  quotient (Quotient.seg), K_0 (x) Q by MonoidLocalization at positive integers, restriction
  by MatrixMap. Costs: ring laws up to similarity (permutation matrices for commutativity of
  (x) and of block sums), well-definedness on the quotient, and the bridge [P] = class of the
  projector of any retract of P (two retracts of one P give stably similar projectors).
  This is LQ's own setting, and lambda-operations for X.5.5 act on projectors.
- (C) K_0 from modules: iso classes of f.g. projective SerreModules (replacement for size),
  with a module tensor product. Unit has no module tensor product (sag/tensor and
  chatelet/Tensor are for algebras), so (C) costs a quotient construction with its laws
  up to iso before anything else.

Recommendation: (B), keeping the module statements (A) as the lemmas proved; they transfer
to (B) by "isomorphic modules have equal classes" and "+ is block sum".
The one place where (B) still needs real content is [P_g][P_h] = [P_{g (x) h}]: gluing
commutes with tensor products. Proof idea: a linear map of f.g. projective modules that is
an isomorphism after inverting a and after inverting b (a, b comaximal) is an isomorphism;
check it for im(e (x) f) -> P_{g (x) h} built from the retracts. The SerreModule
localisation files in ../qcqs (SerreModuleLocalisation*) may provide the local-global step.

## Status (2026-11-02, night): Lemma 3.6(2) at the module level DONE, checked

`GluedKronecker.Over[..,m,n].Lemma[g,g',gi,h,h',hi].theorem`: for inverse pairs g (n x n) and
h (m x m) over C, merely P_g^m + P_h^n ~ P_{h (x) g} + A^(times m n) (70 modules, 0.84 s; same
theory parameters, no new axioms). Instance: `Localisations...Instance[..].KroneckerAt[m,n]`.
- `Pairing`: `times`, `pair`/`unpair` (Fin (times m n) = Fin m * Fin n), sums as double sums,
  delta at pairs.
- `Kronecker`: `kron Y X` (entry Y_jj' X_ii'), `act-kron`, `mixed`, `kron-one`, `kron-inverse`.
- `GluedKronecker`: `Rows` (P_{1 (x) X} ~ P_X^m), `Columns` (P_{Y (x) 1} ~ P_Y^n), then
  STABLESUM for 1 (x) g and h (x) 1, with (1 (x) g)(h (x) 1) = h (x) g. No permutation matrix.
- `GluedModule.Equal[g,k,e]`: P_k ~ P_g for k = g (moved from GluedProjective).
Remaining for 3.6(2) proper: the K_0 product and [P_g][P_h] = [P_{g (x) h}] (see above).

## Status (2026-11-02, late night): K_0 (projector model) and the bridge DONE, checked

`K0.Over[A,setA].K0 : CRing` and `GluedTensor.Over[..,m,n].Bridge[g,g',gi,h,p,q,s,ep,eq,es].theorem`:
if p presents P_h, q presents P_g (g invertible) and s presents P_{h (x) g}, then
[p][q] = [s] in K_0(A) (81 modules, 2.14 s from a fresh server; heaviest declaration 0.14 s;
same theory parameters, no new axioms). Instance: `Localisations...Instance[..].BridgeAt[m,n]`.
Route (B) of the analysis above, with the tensor product given by "P (x) f" (TensorTwist), so no
module tensor product and no rectangular matrices are needed.
- `DirectSums`: block sums dsum p q for sizes m, n (parts lpart/rpart/catv, act-l/act-r, dsum-mul).
- `Projectors`: `Projector` record (size, matrix, idempotent), `Image[p].image` (submodule of
  A^K), zeroP, oneP, `Sum[p,q]`, `Product[p,q]`.
- `ProjectorSums`: Image(dsum p q) ~ Image p + Image q; Image zeroP single.
- `ProjectorReindex`: `Reindex` (along an index bijection), `Swap`, `Assoc` for Kronecker.
- `TensorTwist`: `Of[P,f]` = P (x) f = {c : Fin L -> P | sum f_yy' c_y' = c_y}; `Map` (functorial in P),
  `ImageOf` (Image(p (x) f) ~ Image p (x) f), `SumOf` (distributivity), `UnitOf`, `zero-single`.
- `ModuleIso`: + `Assoc`, `Swap`, `Single`, `Singles`, `ZeroRight`.
- `Semiring`: `CSemiring`, `FromCongruence` (quotient of a raw semiring by a congruence).
- `Grothendieck`: Grothendieck ring of a CSemiring (`ring`, `class`, `class-add`, `class-mul`,
  `effective`/`same-class`: same class iff a + u = b + u for some u).
- `K0`: the semiring of projectors up to isomorphic images, K_0 = its Grothendieck ring;
  `class`, `class-sum`, `class-product`, `class-iso`, `Presenting[P,p,q,e,f].same`.
- `GluedProjector`: for invertible g, merely a projector E (ia E = alpha D alpha',
  ib E = beta' D beta, D = blk 1 0 0 0) with Image E ~ P_g (`Explicit[g,g',gi].theorem`).
- `GluedTensor`: P_h (x) E ~ P_{h (x) g} (`Tensor`), and the bridge.
Also: `Vectors.mat-act`, `VectorBlocks.D/head/head-cat/head-head`, `VectorBlocks.Map`
(map-cat, map-D), `Kronecker.act-one-left/right`, `Pairing.Sums.swap-sums`, `GluedModule.Equal`.

Next: state Lemma 3.6(1) and 3.6(2) as K_0 equations, which needs [P_g^m] = m[P_g] (an
iso between the image of an m-fold block sum and the family product of SerreModuleProducts)
and the class of a free module; then 3.6(3) and the remaining items of gabber-recollement
(LQ X.5.5, weak cancellation, K_0 (x) Q by MonoidLocalization).

## Status (2026-11-02, after midnight): Lemma 3.6(1), 3.6(2) as K_0 equations DONE, checked

83 modules, 2.28 s from a fresh server (ClassSum 0.06 s, ClassProduct 0.02 s); same theory
parameters, no new axioms. Instances `Localisations...Instance[..].ClassSumAt[M]`, `ClassProductAt[m,n]`.
- `Projectors.Free[K]`: the unit projector 1_K, `iso : Image 1_K ~ A^K` (FreeModules.free K).
- `ProjectorSums.FreeSum[j,k].iso`: Image (1_j + 1_k) ~ Image 1_(j+k); `free-zero-single`.
- `K0`: `free K` (= [A^K]), `multiple j x`, `free-class` (a presenter of A^K has class free K),
  `class-zero`, `free-sum` ([A^j] + [A^k] = [A^(j+k)]), `free-zero`, `free-count` ([A^K] = K 1).
- `ClassSum.Over[..,M].Lemma[g,g',gi,h,h',hi,p,q,s,ep,eq,es].theorem`:
  [p] + [q] = [s] + [A^M] for p, q, s presenting P_g, P_h, P_gh (from STABLESUM).
  `ClassSum...Powers[g,g',gi,q,eq]`: `positive j` : [r] + j[A^M] = j[q] + [A^M] for r presenting
  P_(g^j), `negative j` : [r] + j[q] = (j+1)[A^M] for r presenting P_(g'^j) -- together the
  "[P_(g^j)] = j[P_g] - (j-1)M for j in Z" sentence. `power`/`copower`/`power-inverse` there.
- `ClassProduct.Over[..,m,n].Lemma[g,g',gi,h,h',hi,p,q,ep,eq].theorem`:
  ([p] - [A^m]) ([q] - [A^n]) = 0 for p presenting P_h (m x m), q presenting P_g (n x n).
  Proof uses only the bridge four times ([p][q], [A^m][q], [p][A^n], [A^m][A^n]) and ClassSum at
  N = mn for (1 (x) g)(h (x) 1) = h (x) g; no [P^m] = m[P] iso was needed. Presenters of the
  glued modules come merely from `GluedProjector.Explicit...theorem`. `Vanish` is the ring step.

Next: 3.6(3) and the remaining items of gabber-recollement (LQ X.5.5, weak cancellation,
K_0 (x) Q by MonoidLocalization).

## (Former brief) Lemma 3.6(1) at the module level

Goal: `[P_g] + [P_h] = [P_gh] + M` in K_0(A), for g, h in GL_M(A_ab), A_a, A_b, A_ab as in
`Localisations.Instance`. The matrix part is done: `Localisations.Over.Instance[..].DiagonalAt[M].theorem`
gives merely beta in GL_2M(A_b), alpha in GL_2M(A_a) with diag(g,h) = beta diag(gh,1) alpha.
What is missing is everything about modules:

1. **Glued module.** For g in GL_M(C) (C = A_ab, maps ja : A_a -> C, jb : A_b -> C),
   P_g = { (u, v) in A_a^M x A_b^M | jb(v) = g ja(u) } as an A-module (the A-action through
   A -> A_a and A -> A_b). This convention matches `Homotopy` (beta over A_b on the left, alpha
   over A_a on the right): jb(v) = beta g alpha ja(u) iff jb(beta' v) = g ja(alpha u), so
   (u, v) |-> (alpha u, beta' v) is an isomorphism P_{beta g alpha} -> P_g (beta' = beta^-1).
2. **Invariance** P_{beta g alpha} ≅ P_g (explicit A-linear iso, from inverse pairs).
3. **Sums** P_g ⊕ P_h ≅ P_{diag(g,h)} (uses `Blocks`: Fin(M+M) = Fin M + Fin M).
4. **P_1 ≅ A^M** (needs the sheaf property: A -> A_a x A_b -> A_ab is an equaliser for
   comaximal a, b; it may already exist in some form in sag/gluing (IdealGluing*, Localization*)
   or horrocks (LocalGlobal) -- search first).
5. **Finitely generated projective** P_g (needed for K_0): P_g is a direct summand of A^K.
   This is the real content (gluing of f.g. projectives); see LQ or the paper's "twisted modules".
6. **K_0**: decide representation. The statement only needs "stably isomorphic":
   P_g ⊕ P_h ≅ P_gh ⊕ A^M, which follows from 2-4 and avoids K_0 entirely. Recommended:
   prove that isomorphism and leave K_0 for later.

So the minimal target is: **P_g ⊕ P_h ≅ P_gh ⊕ A^M as A-modules** (steps 1-4 and 6; step 5 is
not needed for this isomorphism).

Existing pieces to check before writing (no module-level gluing exists yet in unit):
- `horrocks/LocalFree.seg`, `LocalGlobal.seg`: modules as quotients V/N with coordinates.
- `picard/`, `horrocks/`: projectors (idempotent matrices) for f.g. projective modules.
- `gluing/IdealGluing*.seg`, `gluing/Localization*.seg`: gluing for ideals / localisations.
- How A-modules and A-linear isomorphisms are represented elsewhere in sag (grep `Linear`,
  `Module`, `record Iso`) -- reuse one representation, do not invent a second.

Rules as above: every checker run < 60 s (`../segc sag/gluing-homotopy changed`), read
`../seg/WRITING.md`, lock constructions after their characterising lemmas, no ring solver,
`split` is a keyword (not a declaration name), and `module X = e` needs a module, not a value.

## Status (2026-11-02, night 2): Lemma 3.6(3) in K_0 DONE, checked

89 modules, 2.57 s from a fresh server (GluedImage 0.15 s, ClassKernel 0.08 s); same theory
parameters, no new axioms. Instance `Localisations...Instance[..].KernelAt.theorem`.
`ClassKernel.Over[..].Lemma[p,q,ha,hb].theorem`: for projectors p, q over A with
[p] = [q] in K_0(A_a) and in K_0(A_b) (ha, hb: classes of the base changes `ProjectorMap.map`),
merely L, inverse g, g' (L x L over C), a projector r and Image r ~ P_g, with
[p] + [A^L] = [r] + [q]. `ClassKernel.difference` turns this into [p] - [q] = [r] - [A^L].
Stated for x = [p] - [q] with the restriction computed on the representatives: the ring map
K_0(A) -> K_0(A_a) itself (well-definedness on the quotient) is NOT built; every x is merely
such a difference, but that lemma is not written either.
Proof route: pad p, q to one size (p + 0, 0 + q); stabilise on each side; isomorphic images
give a Murray-von Neumann equivalence; glue.
- `Vectors`: `act-madd`, `act-mneg`, `act-mzero`.
- `Projectors.Equal[n,X,Y,hX,hY,e]`: equal matrices, isomorphic images (no record eta in seg,
  so stated for `new Projector[n,X,hX]`; applies to any projector defined by `new`).
- `Complements`: `Complement[p]` (1 - p as a projector, `kills`, `kills-image`,
  Image p + Image (1-p) ~ A^K, `class`: [p] + [1-p] = [A^K]); `Null[n]` (zero projector, class 0).
- `Equivalence`: record `Equivalent[X,Y]` (u, v; vu = X, uv = Y, Yu = u, vY = v, Xv = v),
  `retarget`, `Act` (on vectors), `Split` (comp w = w - F w; v-comp, f-comp, u-v-comp, v-sum,
  comp-sum), `Pair` (G = q.u r.v + (1 - F); transport, v-matrix, comp-matrix), `Cancel`
  (G_qr G_rq = 1), `Columns` (matrix of a linear map of images), `FromIso`, `Map` (ring maps).
- `ProjectorMap`: base change `map p`; `Sum`, `Free`, `Null` (isos and classes).
- `Stabilise`: [s] = [t] in K_0(B) gives merely j with Image (s + 1_j) ~ Image (t + 1_j);
  `up-right`, `up-left` (larger j).
- `GluedImage`: E, F over A with equivalences over A_a and A_b; G = U_b V_a + (1 - F) over C is
  invertible and Image E + Image (1 - F) ~ P_G (`iso`, `presenter`, `presents`).
- `ClassKernel`: the assembly.

Next: the remaining items of gabber-recollement (LQ X.5.5, weak cancellation, K_0 (x) Q by
MonoidLocalization); possibly the restriction homomorphism K_0(A) -> K_0(B) (needs: Iso of
images => Equivalent (done: FromIso, after padding to one size) => base change => Iso).

## Status (2026-11-03): restriction K_0(A) -> K_0(B), and Proposition `correct` (K-theory core) DONE, checked

92 modules, 3.10 s from a fresh server (Correction 0.32 s, Restriction 0.08 s); same theory
parameters, no new axioms. A negative test (claiming rho(f) rho(S)^n = 0) is rejected.
- `K0Restriction.Over[A,B,setA,setB,f].restrict : Hom K_0(A) K_0(B)`, `restrict-class`: [p] |-> [f p].
  Route: `MapIso` (iso of images survives base change: pad p + 0, 0 + q to one size, FromIso,
  Equivalence.Map, ToIso, unpad), semiring map `shom` on classes (sums, Kronecker products,
  0, 1 via ProjectorMap), then `Grothendieck.Functor`.
- New generic pieces: `Equivalence.ToIso`; `Complements.PadRight/PadLeft`;
  `ProjectorMap.Product/zero-iso/one-iso`; `Semiring.Hom` (record); `Grothendieck.Functor`
  (semiring map => ring map, `class-map`) and `Grothendieck.difference`;
  `K0.difference` (every x is merely [p] - [q]).
- `ClassKernel.Kernel[x,ha,hb].theorem`: Lemma 3.6(3) as in the paper -- x restricting to 0 on
  both sides is merely [P_g] - L (Witness: L, g, g', inverse, r, Image r ~ P_g, x = [r] - [A^L]).
  Instance `Localisations...KernelAt.kernel`.
- `Rational`: `Integers[R]` (nat, nat-plus, nat-times, `Binomial`: a a = 0 => (1 + a)^n = 1 + n a),
  `NatMap`, `times-suc`, `times-split`; `Over[R]`: K = R (x) Q as MonoidLocalization at the
  positive integers nat (k+1), `iota`, `inverse`/`inverse-law`/`unit`, `rho a s` = a/s.
- `Correction.Over[..].Lemma[f,N0,kappa0,n0,ha,hb].theorem`: if kappa([f] - N) restricts to 0 on
  A_a and A_b (N = N0+1, kappa = kappa0+1, n = n0+1), merely e, R = R0+1 = (n kappa N) e and a
  projector S with [S] + e kappa([f] - N) = R in K_0(A) and rho(f) rho(S)^n = 1 in K_0(A) (x) Q.
  Proof as in the paper: 3.6(3) gives z = [r] - L, 3.6(2) gives z z = 0, e = L + 1,
  S = (presenter of P_(g'^e)) + 1_D with L + D = R, ClassSum.Powers.negative for [P_(g'^e)];
  in K: tau tau = 0, rho(S) = 1 - tau/n, binomial. Instance `Localisations...CorrectionAt`.
  Not covered (needs the twisted layer): P(V' (x) S) = P(V') (x) S^(x)n, i.e. multiplicativity of rho.

Next: LQ X.5.5 (reduced K_0 nil) for Lemma `roots`, or the design of twisted modules
(gerbe, P(V)) for `cheap`, weak cancellation and the main theorem.

## Status (2026-11-03, later): nilpotence on covers and Lemma `roots` DONE, checked

94 modules, 3.28 s from a fresh server (Nilpotence 0.07 s, Roots 0.03 s); same theory parameters.
Negative test (claiming rho(f) = 0 in Roots) is rejected.
- `K0Restriction`: + `Agree` (ring maps out of K_0 agreeing on classes agree), `Compose`
  (restrict along g f = restrict f then g), `Pointwise` (pointwise equal maps).
- `Nilpotence`: `Square` (x restricting to 0 on D(a), D(b) => x x = 0), `Trivial` (0 = 1 => K_0 = 0),
  `Cover A k` (s, c with sum c_i s_i = 1), `Vanishes` (restriction to the localisation at powers
  of s is 0), `nil : (k : Nat) -> Statement k` (Statement quantifies over rings, U (l+)):
  x vanishing on every D(s_i) is nilpotent. Step: b = sum_(i<k) c_i s_i, induction over A_b with
  t_i = s_i/1, comparison A_(s_i) -> (A_b)_(t_i) by MonoidLocalizationMap, then Square at (s_k, b).
- `Rational`: + `Expand` ((1 + a)^n = 1 + a P_n, P_n = n + a q_n), `Geometric` (a^m = 0 => 1 + a unit),
  `UnitPlus` (unit + nilpotent is a unit).
- `Roots.Over[A,setA].Lemma[f,N0,n0,k,cv,hv,hr].theorem`: if [f] - N vanishes on each D(s_i) of a
  cover (constant rank N, stated in K_0) and rho(f)^n = 1 in K_0 (x) Q, then rho(f) = 1.
  This is the paper's Lemma `roots` with LQ X.5.5 replaced by `Nilpotence` (constant rank on a
  cover suffices; the general rank map to H_0 is not built).

Gerbes: unit/sag/torsor has SAG 7.4 (Gerbe.seg: A-gerbe = connected 1-type with bands
beta_x : (x = x) ~ A for an abelian group A; Gerbe74 = Thm 7.4.7, Cech = Thm 7.4.8, Deligne's T_c).
Open design question for the twisted layer: twisted modules as families V : G -> Mod with loops
acting by beta (synthetic, SAG), versus the external K_0 work here (projectors over a ring A).

## Status (2026-11-03, night): twisted layer started in sag/twisted (internal first, then external)

Plan (agreed): use the SAG side only to externalise the gerbe; twisted modules and all K_0 work
stay external (projectors). A twisted module = projectors V_i over A[1/u_i] with
V_j ~ V_i (x) H_ij on D(u_i u_j), compatible with mu_ijk : H_ij (x) H_jk ~ H_ik.

`sag/twisted/`: symlinks to all of gluing-homotopy + the chatelet closure of AffineLineProjector,
Gerbe, SAGAxioms, PicardUnits (139 files, computed from `Name[l` references); All.seg concatenates
the two import orders. `../segc sag/twisted all`: 210 modules, 4.34 s.
Renames in gluing-homotopy to avoid clashes with chatelet names (no shadowing in seg):
  Lift -> PatchLift, Twist -> TensorTwist, Glued -> GluedModule, Restriction -> K0Restriction,
  Bounds -> ExponentBounds, ClassKernel.Pad -> ClassKernel.Padded.
(Older status sections above may still use the old names.)

DONE: `GerbeLines.Over[R,setR,axioms].At[Alg,fp,G,u,v,su,sv].theorem` -- for a family G of
R^x-gerbes over Spec Alg (Alg f.p.) with points su over D(u), sv over D(v): merely a localisation
Alg[1/uv] (AffineInterface.localize) and merely a rank-one projector H over it with
Gamma(line of the path torsors su x = sv x) ~ Fixed H, additively and linearly
(AffineLineProjector applied to x |-> Gerbe.GL[G x].PTor (su x) (sv x) on D(uv) = Spec Alg[1/uv]).

NEXT (the decisive part of the probe):
1. mu_ijk: composition of paths PTor(a,b) x PTor(b,c) -> PTor(a,c) gives on associated lines
   L_ab (x) L_bc ~ L_ac (sections: (v.v')(p.q) = v(p) v'(q), well defined by the weight);
   externally Image H_ij (x) Image H_jk ~ Image H_ik over Alg[1/u_i u_j u_k] (TensorTwist/Kronecker).
2. base change: the projector of the restricted line is the base change of H_ij
   (AffineLineProjector's sections iso, restricted along Alg[1/u_iu_j] -> Alg[1/u_iu_ju_k]).
3. ring comparison: Alg[1/f] (presented, AffineInterface) vs MonoidLocalization at powers of f
   (Localisations, used by K0Restriction/Nilpotence/Roots): both satisfy the universal property.
4. local points from mere inhabitation: Z-choice gives the cover D(u_i) and the su_i.

## Status (2026-11-03, night 2): mu_ijk externally DONE (sag/twisted), checked

`../segc sag/twisted all`: 215 modules, 4.35 s fresh; no new axioms (SAG axioms Loc, SQC, Z-choice
as the module parameter `axioms`, as in AffineLineProjector). Negative test (mu into Image H_ab) rejected.
- `PathProduct`: in a gerbe, a.h = l_x(a) h; composition is equivariant on both sides
  (`left`; `right` via band-conj: h l_y(a) = l_x(a) h); `Weighted[chi,..,x,y,z]`: product of
  weight-chi functions on (x = y) and (y = z) to (x = z), constant on factorisations, by unique
  choice; bilinear; `Multiplicative`: <d e, f g> = <d, f> <e, g> (LinePairing).
- `GerbeTensor.At[L,fp,G,a,b,c].Product[wab,wbc]`: product frame data `product-data` for T_ac
  indexed by Fin (m n) (sum of pairings = 1 by `double`), and `kronecker`: its projector entries
  are the Kronecker products of those of wab, wbc (checked pointwise, SQC).
- `LineRestrict`: frame data restrict along phi : Alg -> L; entries of the restricted projector
  are phi of the entries (base change).
- `LineModules.At[L,fp,T]`: `Of[w].projector` (a Projectors projector over L), sections <->
  image (encode/decode, additive, linear); `Compare[w,w'].iso` between images of two data.
- `GerbeMu.At[...].Mu[wab,wbc,wac].mu : Image (H_ab (x) H_bc) ~ Image H_ac` over L.

NEXT: (a) ring comparison Alg[1/f] (AffineInterface, presented) vs MonoidLocalization at powers
(used by K0Restriction/Nilpotence/Roots) -- both have the universal property;
(b) local points from mere inhabitation (Z-choice) -> cover u_i, points s_i, data w_ij on
Spec Alg[1/u_i u_j] (GerbeLines) and their restrictions to triple overlaps (LineRestrict);
(c) coherence of mu on quadruple overlaps (from associativity of composition: tassoc), if the
definition of twisted modules needs it; (d) twisted modules: V_i over A[1/u_i] with
V_j ~ V_i (x) H_ij compatible with mu.

## Status (2026-11-03, night 3): (a) ring comparison, (b) gerbe datum by Z-choice, mu on triple overlaps DONE (sag/twisted)

`../segc sag/twisted all`: 219 modules, 4.45 s fresh; no new axioms (same `axioms` parameter).
Negative test (mu_ijk into Image H_ij|L_ijk) rejected.
- `LocalizationRings`: (a). `Unique` (ring maps out of a MonoidLocalization agreeing on constants
  agree); `Over.At[A,f,loc]`: A_f as an R-algebra (`algebra`, `incl`, `f-unit`), `to : Alg[1/f] -> A_f`
  (universal property of the LocalizationWitness), `from : A_f -> Alg[1/f]` (MonoidLocalizationMap),
  `from-to`, `from-to-at`, `to-from`; `KF`, `KT`: restriction along to/from are mutually inverse on
  K_0 (`Retraction[..].theorem`, via `RestrictIdentity` = restriction along id is id; its `Renew` is
  the one no-eta step Image (new p) ~ Image p). `Over.Shrink[A,t,c,s,e,lt,ls]`: t c = s gives
  A[1/t] -> A[1/s] over A (`map`, `beta`).
- `DataTransport.At[L,fp]`: `move` frame data along a path T = T' of torsor families, and
  `iso`: their images are isomorphic (idJ; the motive may contain module applications).
- `GerbeDatum.At[Alg,fp,G]`: (b). record `Datum` = cover (Z-choice `ChoiceData` for x |-> (G x).1:
  n, u, unimodular, points `Cover[c].s i` over D(u_i)), `pairs i j` = Alg[1/u_i u_j],
  `frames i j` = frame data of the path line there (GerbeLines), `triples i j k` = Alg[1/(u_i u_j) u_k].
  `theorem : Tr1.Trunc[Datum]`. All choices at level l: fix a presentation first, then finite choice
  (AffineFinite.choice) of expressions for u_i u_j, (u_i u_j) u_k, then of the frame data.
- `GerbeTriple.At[Alg,fp,G,d].Triple[i,j,k]`: q y (point of Spec Alg below y in Spec L_ijk), unit-i/j/k,
  point families pa pb pc; `Restrict[a,b,c,e,ha,hb]` (Shrink L_ab -> L_ijk, LineRestrict, the two
  torsor families agree pointwise through `Two`, DataTransport.move; `iso`: Image (base change of H_ab)
  ~ Image (projector of the moved data)); `mu : K.Iso (K.product H_ij| H_jk|) H_ik|` where H| is
  `ProjectorMap.map` along L_ab -> L_ijk (GerbeMu + K0 left-iso/right-iso).

NEXT: (c) coherence of mu on quadruple overlaps (tassoc), if twisted modules need it;
(d) twisted modules: V_i over Alg[1/u_i] with V_j ~ V_i (x) H_ij on L_ij, compatible with mu_ijk
(single points D(u_i) are not yet localised: add `singles i` = Alg[1/u_i] to the Datum, same choice);
then K_0 of twisted modules, transported to the MonoidLocalization side by LocalizationRings.KF/KT.

## Status (2026-11-02, night 4): singles added; decision on (c)

- `GerbeDatum.Datum` has `singles i : LocalizationWitness Alg (u i)` (= Alg[1/u_i]), chosen like
  pairs/triples (`SingleReps`, `single-reps`, `Framed[sr,pr,tr]`). `../segc sag/twisted changed`: ok.
- (c) is NOT needed to *define* twisted modules (V_i over L_i, phi_ij : V_j ~ V_i (x) H_ij on L_ij,
  cocycle against mu_ijk on L_ijk), nor for sums, (x) ordinary, Hom(V,W), P(V): there the mu's
  cancel. It IS needed once: the base case of Theorem `main` (H_m. is a twisted module on D(u_m);
  its cocycle on (j,k,l) is the associativity of mu on the quadruple (m,j,k,l)).
- Cost found for external (d): every morphism is between projectors of different sizes, and the
  cocycle is an equation between morphisms after base change. Projectors/Equivalence/Kronecker are
  square only, so this needs rectangular matrices (mul, map, kron, mixed product), mu as a matrix
  (Compare's matrix is ds'_b(ss_a)), and composite-vs-direct Shrink maps (LR.Unique + map-ext).
  Also P(V) and Hom(V,W) are weight-0 data on the n-piece cover: getting a module over Alg needs
  Zariski descent of projectors with cocycle on n pieces (GluedModule has 2 pieces only).
  Alternative: internal twisted modules (weight-1 families over G), externalise only the weight-0
  families P(V), Hom(V,W) by a rank-r version of AffineLineProjector. Awaiting user choice.

## Status (2026-11-02, night 4, later): user chose the INTERNAL route for (d); first layer DONE

`../segc sag/twisted all`: 222 modules, 4.21 s fresh. Negative test (Descent with weight 1 instead
of weight 0) rejected.
- `TwistedModules.Over[R,setR].At[Gb]` (one gerbe, carrier Y): `Move[V]` (transport in a family of
  modules: zero/add/neg/scale/trans by J), `Weight chi V` (a loop p at y acts as chi(beta_y p)),
  `trivial` (weight 0), `identity` (weight 1); `Invariant[V]` (invariant sections, a submodule of
  the product, `carrier`, `at y0`); `Descent[V,w,y0].theorem : Id Module (Inv V) (V y0)` for
  weight 0 (via ModuleSIP2.sip; no choice of point needed to define Inv V);
  `Homs[V,W].Same[chi,wv,ww]`: Hom(V,W) has weight 0 (`weight`, cancel by the unit chi(beta q)),
  `descent y0 : Inv Hom(V,W) = Hom(V y0, W y0)`.
- `TwistedModules.Over.Family[X,G]`: `Weighted chi`, `Twisted` (weight 1), `descend V x`,
  `descend-fibre`: the descended module at x is the fibre at any g : G x.
- `HomModule.At[M,N]`: Hom(M,N) as the submodule of linear maps of N^M (`carrier`, `ext`).
- Symlinked chatelet/DescentSubmodules.

NEXT (internal route):
1. rank-r AffineLineProjector: a family M : Spec Alg -> Module with fibres merely free of rank r
   (weakly QC; Restriction718 on M and on its dual) gives frame data s_ia, d_ia with
   sum_i,a d_ia(m) s_ia = m and a projector over Alg whose image is the global sections. Local
   frames on D(g_i) are lifted by 7.1.8; the endomorphism sum_a d_ia(-) s_ia equals g_i' id only
   on D(g_i), so kill the difference by a power of g_i (the Kill clause of weak QC, for End M)
   before normalising. This is the bridge descended module -> projector -> K_0.
2. P(V) without tensor products (module tensor needs a quotient): use the dual,
   P(V)^v = n-multilinear maps V^n -> Lambda (weight 0 as for Hom); rho(P^v) = 1 iff rho(P) = 1.
3. Fibres merely free of rank r for twisted V (needs a point of G x locally: Z-choice).
4. Base case of `main` is free internally: on D(u_m), g |-> line(s_m x = g) is weight 1.
(c) not needed on this route.

## Status (2026-11-02, night 5): NEXT item 1 DONE -- rank-r AffineLineProjector (sag/twisted)

`../segc sag/twisted all`: 228 modules, 4.44 s fresh; slowest new declaration 0.03 s; no new axioms
(same `axioms` parameter: Loc, SQC, Z-choice). Negative test (normalised forms without the weight
w_i, i.e. D_ia = q_i C_ia) rejected in `Normalise.inner`.
- `AffineFrameProjector.Over[R,setR,axioms].At[Alg,fp,Mx,r,frames].theorem`: for Mx : Spec Alg -> Module
  with `frames x : Trunc (Frames.Frame[Mx x, r])`, merely a projector p over Alg (Projectors) and
  `FrameProjector.Representation p`: Sections Mx ~ Image p, additive and Alg-linear.
  Hypothesis = fibres merely retracts of R^r (frame: e_a, linear forms c_a, sum c_a(m) e_a = m);
  free of rank r is a special case. Weak QC of the fibres is DERIVED, not assumed.
- `Frames`: `Frame[P,r]` (record vector/form/law), forms are `HomModule.At[P,regular]`; `Of.dual-frame`
  (P* has a frame of rank r); `weakly-qc`, `dual-qc` from a mere frame (componentwise regular WQC).
- `FrameProjector.At[Alg,fp,Mx]`: record `Data` (size, section, form, law: sum_k d_k(m) s_k = m);
  `From[w].projector` (entries back(d_i(s_j)), idempotent by `contract`), `representation`.
  The rank-one AffineLineProjector is the special case d = pairing.
- `AffineFrameData.At[...].theorem : Trunc FrameProjector.Data`: Z-choice of local frames; 7.1.8 for Mx
  and Mx* gives S_ia, C_ia with one exponent k_i (`Numerators`); the linear map
  delta_i = E_i - h_i h_i (E_i = sum_a C_ia(-) S_ia, in Hom(Mx x, Mx x)) vanishes on D(g_i) at the
  S_jb, so one power q_i kills it there (`Kills`), hence everywhere (`Killed.everywhere`: on D(g_j)
  every m is a combination of the S_jb); G_i = q_i h_i h_i cover, unimodular w; index (i,a) in
  Fin (times n r) (Pairing).
- helpers: `ExponentReps` (Rep/Kill of weak QC with Ring's Nat exponent, as monotone properties for
  ExponentBounds), `ModuleSumLaws` (sum-zero, scale-sum, Map.sum/combination, sum-plus, sum-pair).

NEXT (internal route, items 2-4 of night 4, later):
2. P(V)^v = n-multilinear maps V^n -> Lambda (weight 0, as Hom), no tensor quotient.
3. fibres of a descended twisted V merely have frames (Z-choice for a point of G x, then a frame of
   V at that point transported) -- this is exactly the hypothesis `frames` of AffineFrameProjector.
4. base case of `main` (weight-1 line on D(u_m)).

## Status (2026-11-02, night 5, later): item 3 DONE -- frames of descended modules, projector of Hom(V,W)

`../segc sag/twisted all`: 230 modules, fresh run below 4.5 s; slowest new declaration 0.06 s. Negative test (descending a
twisted = weight-1 family) rejected.
- `HomFrames`: `Of[P,Q,r,s,fp,fq].frame : Frame[Hom(P,Q), times r s]` (vectors m |-> c_a(m) f_b,
  forms phi |-> d_b(phi(e_a))); `transport` of mere frames along Id Module; `hom-frames` (mere).
- `TwistedFrames.Family[X,G]`: `Framed V r` (every fibre V x g merely framed); `descend-frames`: a
  weight-0 framed family descends to a framed family (G x merely inhabited, descend-fibre; no
  Z-choice needed); `Hom[V,W].weight-zero`, `descended`, `frames r s fv fw`.
- `TwistedFrames.OnAffine[axioms,Alg,fp,G].Hom[V,W,r,s,fv,fw].theorem`: merely a projector over Alg
  with Image ~ global sections of the descended Hom(V,W) (AffineFrameProjector).

NEXT: item 2 (P(V)^v as n-multilinear maps, weight 0, frame of rank r^n by iterating HomFrames:
multilinear maps V^n -> R = Hom(V, multilinear maps V^(n-1) -> R)); item 4 (base case of `main`).

## Status (2026-11-02, night 6): item 2 DONE -- P(V)^v as n-linear maps, its projector (sag/twisted)

`../segc sag/twisted all`: 231 modules, 4.38 s fresh; Multilinear 60 declarations, slowest 0.06 s;
no new axioms (same `axioms` parameter). Negative test (Lambda of weight n+1, used consistently in
`Dual`) rejected in `Dual.balance`.
- `TwistedModules.At.retag`: a weight depends only on the values of chi.
  `Homs.Weights[chi,psi,wv,ww].weight`: V of weight chi, W of weight psi => Hom(V,W) has weight
  `ratio a = psi a / chi a`. `Homs.Same` is now this with chi = psi, retagged by `UG.invr`.
- `Multilinear.Over`: `power P L k` (0 -> L, k+1 -> Hom(P, power k)) = k-linear maps P^k -> L;
  `rank r s k` (= r^k s) and `frames`: mere frames of P (rank r), L (rank s) give a mere frame of
  power P L k of rank r^k s (HomFrames k times).
- `Multilinear.At[Gb].Power[V,L,chi,psi,wv,wl]`: `weight-of k` (psi, then /chi), `weight k`;
  `Dual[n,V,L,wv,wl]` (V twisted, L of weight a^n): `balance` ((psi/chi^k) a . a^k = a^n), `balanced`
  (weight-of n a = 1), `weight : Weight trivial (power V L n)` = P(V)^v has weight 0.
- `Multilinear.Family[X,G].Dual[n,V,L]`: `weight-zero`, `descended`, `descended-frames r s fv fl`;
  `OnAffine[axioms,Alg,fp,G].Dual[n,V,L,r,s,fv,fl].theorem`: merely a projector over Alg whose
  image is the global sections of the descended P(V)^v (AffineFrameProjector).
- Checker observation (WRITING rule 6): `frames` and `Power.weight` open `power` 99 times; the text
  has one step (power (k+1) = Hom(P, power k)). The comparison Frame[power P L (suc k), ..] vs
  Frame[Hom(P, power P L k), ..] goes by components, not by arguments; defining the suc branch via
  HomFrames.hom, or a separate `frames-step` with the Hom type, did not change it. Cost 0.06 s.

NEXT: item 4 (base case of `main`: on D(u_m), g |-> line(s_m x = g) is weight 1); then
rho(P(V)^v) = 1 iff rho(P(V)) = 1 (dual of stably free is stably free), and Proposition `cheap`.

## Status (2026-11-02, night 6, later): item 4 DONE -- the twisted line of a point (sag/twisted)

`../segc sag/twisted all`: 232 modules, fresh run 4.4 s; TwistedLine 33 declarations, all < 0.06 s;
no new axioms. Negative test (`LA.Dual` instead of `LA.Line`, i.e. the wrong weight) rejected in
`TwistedLine.At.loop`.
- `Frames.regular`: R has the frame (1, id) of rank 1.
- `TwistedLine.At[Gb,s]`: `line g` = LineAssociated.Line of the path torsor s = g (GERBE.PTor);
  `move-apply` ((r_* f)(p) = f(p r^-1), J on r); `conj`, `translate` (GERBE.pft), `conj-band`
  (band-conj + sym-sym + bnd-sym: the translating unit is beta_g(q)^-1); `loop`; `weight :
  Weight identity line`; `frames g` (merely rank 1, via Based[p].module-equality and conn s g).
- `TwistedLine.Family[X,G,s]`: `twisted : TF.Twisted`, `framed : TFr.Framed twisted.1 1`. On
  X = D(u_m) with the point s_m of GerbeDatum this is the rank-one twisted L_m of Theorem main.

Not yet: goodness of L_m (rho(P(L_m)) = 1). It needs an isomorphism L_m^(x)n ~ Lambda on D(u_m)
(the doc's hypothesis, "trivial on a finer cover"), internally a nowhere-zero element of the
descended P(L_m)^v = Multilinear power L_m Lambda n, and then K_0 of the descended modules.
NEXT: decide how Lambda enters (global weight-n line with frames of rank 1, as a parameter, or
built from the datum), then rho(P^v) = 1 iff rho(P) = 1 and Proposition `cheap`.

## Status (2026-11-02, night 7): base case of `main` DONE -- L_m is good (sag/twisted)

User chose option (a): Lambda is a parameter (a weight-n family), L_m^(x)n ~ Lambda a hypothesis.
`../segc sag/twisted all`: 234 modules, fresh run below 4.8 s; new declarations all <= 0.06 s; no new
axioms. Negative test (c_x(sigma x) = 0 instead of 1) rejected in `Representations...Trivial.entry-one`.
- `Representations.Over[R,setR,axioms].At[Alg,fp,Mx]`:
  `Rep[p,rp]` (e, its inverse `sections`, `e-add`, `e-scale`, `sections-add`, `sections-scale`);
  `Compare[p,q,rp,rq].iso : K0.Iso p q`, `same : [p] = [q]` -- the class of the global sections
  does not depend on the representing projector;
  `Trivial[sigma,c,law,unit]`: a generator (frame data of size 1 with c_x(sigma x) = 1) gives
  `FD.projector` with `iso : Image ~ Image 1`, `class-one : [p] = 1`, and `theorem`: every
  representing projector has class 1.
- `GoodLine.Over[..].At[Alg,fp,G,s,n,Lambda].Good[sigma,c,law,unit]`: for the twisted line of the
  point s (TwistedLine) and P(L)^v = Multilinear power L Lambda n descended, a generator of the
  descended P(L)^v (= the hypothesis L^(x)n ~ Lambda) gives `projector`, `representation`,
  `class-one`, and `theorem` (every representing projector has class 1): L is good.
- Checker observation (as for Multilinear.power): comparisons involving `new` records reached
  through a field projection (FD.projector, frame-data.size) go by components; writing the
  point `Trivial.iso` and passing the literal idempotence proof to Projectors.Equal halved
  `class-one` (3406 -> 778 comparisons); `iso` still opens Sections/Forms ~90 times (0.01 s).

"Good" is used here as "the representing projectors of the descended P(V)^v have class 1"; the
paper's rho(P(V)) = 1 in K_0 (x) Q is weaker (Roots/Rational give the bridge when needed).
NEXT: Proposition `cheap` (gluing good modules over D(a) u D(b)) in this internal setting: needs
the K_0 classes of descended Hom(V,W), End V (TwistedFrames.OnAffine.Hom), the datum
V (x) H ~ W (x) E without tensors, and weak cancellation (Lemma `efface`).

## Status (2026-11-03, night 8): Proposition `cheap` -- design note + first three layers (sag/twisted)

Design: `sag/CHEAP-DESIGN.md` (datum without tensors, K_0 of descended Hom/End, weak cancellation,
build order). `../segc sag/twisted all`: 241 modules, 4.53 s fresh; new declarations all <= 0.05 s;
no new axioms (nothing here uses `axioms`). Negative test (FrameImage with the transposed matrix
d_j(s_i)) rejected in `FrameImage.At.expand`.
- `Efface.Over[T,add,assoc,comm]` (T : U l+, any associative commutative +): `power k a` (k+1 copies),
  `powers` (a^j + a^k = a^(j+k+1)), `Lemma[X,Y,S,S',S'',m,cancel,sx,sy].theorem : X^M + X^M = Y^M + Y^M`
  and `powers-theorem`. Weak cancellation is algebra on identities.
- `ModuleSums`: binary sum `plus` of MD.Module, `Assoc`/`Comm` as Id (SIP), `EM` = Efface on
  modules, `Families[X,Y]` (Fam = (x : X) -> Y x -> Module, pointwise add, `pointwise`, `E` = Efface
  on families). Isomorphisms of families are identities: no compatibility with Move to check.
- `MatrixTensor`: `I N e` (fixed vectors of e in R^N), `tensor U N e = Hom(I e, U)`; `Equivalent`
  (equivalent projectors: I X = I Y, tensor U X = tensor U Y), `All`, `Block` (I (p+q) = I p + I q).
- `HomSums`: `compose`, `Sum` (Hom(A+B,U) = Hom(A,U) + Hom(B,U)), `Regular` (Hom(R,U) = U), `One` (R^1 = R).
- `TensorPowers`: `block` (U [x] (p+q) = U [x] p + U [x] q), `unit`, `powers` (U [x] 1_(k+1) = EM.power k U).
- `FrameImage.At[P,K,fr]`: `theorem : P = I K matrix` (matrix d_i(s_j)), `hom U : Hom(P,U) = U [x] matrix` (C1).
- `Comparison.At[W,A,B,K,fr]` (fr a frame of Hom(A,B)): frame-free `map` Hom(F*,W) -> Hom(Hom(W,A),B),
  `Inverse[r,fw]` (phi-psi, Back.theorem), `Merely[r,fw].theorem : Hom(F*,W) = Hom(Hom(W,A),B)` for a
  mere frame of W (injective, fibres propositions, merely inhabited). (C2)
- `ModuleSumLaws`: + `sum-add`, `exchange` (double sums in a module).
Convention change vs the note's first draft: U [x] e = Hom(I e, U), so the datum reads
V [x] p_H' = Z = W [x] p_E^T (Z = Hom(Hom(W,V),V), H' = Hom(W,V), E = End V); the transpose is on E.

NEXT (CHEAP-DESIGN.md section 4): (datum) as an Id of families on X = Spec Alg (transport the global
frame data of the descended H', E to each fibre along descend-fibre; p(x)_ij = d_i(s_j x) by back-beta;
FrameImage on the dual frame for E* = I p^T); complements U [x] q + U [x] (1-q) = U^K; then LocalLift
(W a summand of Z), the K_0 part (KEY, transposes, Kronecker powers, Roots), and the assembly.

## Status (2026-11-03, night 9): Proposition `cheap` -- (datum), complements, LocalLift (sag/twisted)

`../segc sag/twisted all`: 250 modules, 4.58 s fresh; new declarations all <= 0.01 s (after the
--opened fixes below); no new axioms (the new files use only the Theory parameters and the SAG
`axioms` parameter, as AffineFrameData did). Negative tests: Datum dual-matrix without the transpose
(rejected in `Datum...Fibre.dual-matrix`), TensorComplements without the ring-map negation (rejected
in `...Family.Pt.entry`), LocalLift without c(v) = 1 (rejected in `...Fibre.Solve.unit-at`).
- `Datum.Over[R,setR,axioms].At[Alg,fp,G]`: `Mats[n]` (`at x e` = values at x, `transpose`),
  `tensor U n e` (U [x] e as a family), `Fibre[Mx,w,x]` (frame of Mx x from frame data, `hom`:
  Hom(Mx x, U) = U [x] p(x), `dual-hom`: Hom((Mx x)*, U) = U [x] p(x)^T, by back-beta),
  `Z V W` = Hom(Hom(W,V),V), `Left[V,W,dH].theorem : V [x] p_H' = Z V W`,
  `Right[V,W,s,fw,dE].theorem : Z V W = W [x] p_E^T`, `Datum[..].theorem` (both).
- `TensorComplements`: `Of[p].theorem U` (U [x] p + U [x] (1-p) = U [x] 1_K over R, reusing
  Complements.Complement's vector lemmas), `At[..].Family[q].theorem` (families, q over Alg;
  (1-q)(x) = 1 - q(x) entrywise via ProjectorMap).
- `Retracts.Of[A,B,i,r,ri].theorem : B = A + ker r`.
- `FamilyLift.At[X,aff,P,Q,f,wP,wQ,s,inh].theorem`: chatelet/DescentLift with P, Q, f depending
  on x (same torsor proof). New symlinks: ZBridge, DescentPointQC, DescentKernel, DescentTheorem736.
- `LocalLift.Over[..]`: record `Unimodular[M]` (vector, form, unit : c(v) = 1); `Fibre[V,W]`
  (`iota` w |-> ev_w, `restrict` rho |-> rho o iota, `Solve[u,s,fw].rho` with `solution`);
  `At[..].Summand[V,W,r,s,fv,fw,uv]`: `twisted` (Z with weight 1), `Pt[x]` (`map` rho |-> rho o iota
  between invariant sections of Hom(Z,W) and End W, `unit`, `solvable`), `theorem : merely
  (K, Z = W + K)`, `power : merely (N, K', V [x] 1_N = W + K')` (via frame data of Hom(W,V)).
  Route simpler than the design note: one LINEAR equation rho o iota = id for rho a global section of
  the descended Hom(Z, W), not the bilinear sum_j s'_j o tau_j = id.
- --opened lessons (rule 4 again): an alias `X : U l = DA.X` was opened 366x (removed); `refl`
  between D.descended x and Invariant[D.H x].carrier cost 655 comparisons as one step, 30 with the
  point Invariant[D.weight-zero.1 x].carrier written; FS.add .. x g needs its point
  MS.plus (.. x g) (.. x g) written (389 -> 116); a linearity proof `IE.S.eq _ _ (funext ..)`
  split into named add-at/section-add (1898 -> < 200).
- Gotcha: a nested declaration cannot reuse the enclosing module's name `theorem` (no shadowing).

NEXT (CHEAP-DESIGN.md section 4, item 5): the K_0 part -- (KEY) class of a presented descended
family, (i) Hom(P,Q) presented by p^T (x) q, (iii) transposes of projectors (MnAlgebra has no
transpose yet; Datum.Mats.transpose is matrix-only), (ii) and the cover step for Roots. Then
item 6 (assembly with Efface: T = V^K + W^K' is a summand of powers of V and W using
LocalLift.power both ways, and powers of tensor 1_N via TensorPowers.powers / Block).

## Status (2026-11-03, night 9 later): K_0 pieces + summand algebra, partly in parallel (sag/twisted)

Three workers in private copies (twisted-A/B/D, now merged and removed) + me. `../segc sag/twisted all`:
257 modules, 4.92 s fresh; all new declarations <= 0.02 s; no new axioms (Theory parameters and the
SAG `axioms` parameter only). Each file had a negative test rejected.
- `Transposes` (A): matrix transpose laws (`Mats`), dsum/kron commute with transpose, `Over[A,setA]`:
  `transpose p` (projector), `Iso[p,q,e]` (padding by zero), `Classes[p,q,h]` ([p]=[q] => [p^T]=[q^T]),
  `free`, `Multiple`, and `Rho[N0].Of[p,h].theorem` (rho(p) = 1 => rho(p^T) = 1, Roots' form);
  `nat-free : IK.nat N = K.free N`. Remaining cost: `one`, `zero-iso`, Block.iso open K.sum/Free/zeroP
  ~250x (PJ.Equal/FromIso/ToIso are typed with literal `new Projector[..]`; no record eta).
- `PresentedClass` (B): `Columns[N,e,idem]` (frame of I e), `At.Presented[q,..]`, (KEY) `Key[q,h].theorem`:
  Mx x = I q(x) pointwise => every representing projector has class [q].
- `HomClass` (B): (i) `At[Alg,fp,PF,QF,wP,wQ].theorem : [p_Hom] = [p^T][q]`, Hom(P,Q) presented by
  kron(p^T, q) (first factor indexes P; HomFrames' index = Kronecker's (first, second)); now uses
  Transposes.transpose. `PresentedClass.At.fibre` duplicates `Datum.At.Fibre.frame` (merge later).
- `LocalFree` (me): record `Basis[M,N]` (frame with c_a(e_b) = delta); `Local[f,loc,N,bs,w].vanishes`
  (basis on D(f) => [p] - N vanishes in K_0(Alg_f), via Alg[1/f] by pulling points back as in
  LineRestrict, and LocalizationRings.to); `Cover[w,N,bases].theorem` (merely a cover with
  Nilpotence.Vanishes everywhere: Z-choice; each Vanishes_i is a prop, so the localisation witness is
  eliminated per i, no finite choice). `restricted-class` opens From.projector ~226x (literal-new issue).
- `HomBases` (me): bases of Hom(P,Q) (delta of pairs), `Family.Hom[V,W,r,s,bv,bw].bases` (descended).
- `Summands` (D): generic `Summand A B`, chain/widen/sums, `raise`, `power-mono`, `iterate`/`exponent`,
  `Common[V,W,a,b,wv,vw,K,K',c,d]` (sx, sy for Efface; `Cancel[cancel].theorem : V^.. = W^..`),
  `absorb`; `Tensors[R,setR,X,Y]`: `free V N`, `powers`, `null` (N = 0), `summand` (V [x] 1_N = W + K'
  => W | power n V).
- `Dominance` (me): `At[..].Both[V,W,r,s,fv,fw,uv,uw]`: `in-v` (merely W | V^n), `in-w` (merely V | W^n').

HYPOTHESIS CHANGE: Roots needs constant rank, so V, W need fibres that merely have a BASIS of rank r
(LocalFree.Basis), not only a frame (retract of R^r). Twisted lines have it (rank-1 frame with c(e) = 1).

NEXT: (ii) Hom(P(V)^v, P(W)^v) presented by p_H'^(x)n (uses HomClass/PresentedClass, C2, Multilinear);
then rho(H') = 1 by Roots (cover from LocalFree.Cover + HomBases; convert K.free to IK.nat by
Transposes.nat-free); likewise rho(E) = 1; Grothendieck: merely t with p^c + t ~ 1 + t; tensor the stable
equivalences with V, W, use Datum.theorem and TensorComplements to get `cancel`; then
Summands.Common.Cancel.theorem; finally gluing over D(a) u D(b) and goodness of the restrictions.

## Status (2026-11-03, night 9, third part): (ii), rho(H') = 1, gluing (sag/twisted)

`../segc sag/twisted all`: 263 modules, fresh run below 5 s; new declarations <= 0.02 s; no new axioms
(Theory parameters fe/univ/images/surjections and the SAG `axioms` parameter). Negative tests rejected in
HomImage.hom-image (no transpose), PowerClass.class-power (no commutativity), HomRoots...vanishes
(nat-free without sym), PropGlue.post (worker G).
- `HomImage` (me): over R, `Idem[n,f,hf]` (columns frame, `transpose`, `dual : (I f)* = I f^T`),
  `hom-image : Hom(I f, I g) = I (kron f^T g)` (frame values by definition), `swap-map`/`Swap`
  (Hom(X,Hom(Y,Z)) = Hom(Y,Hom(X,Z))), `Step[V,W,A,B,r,fv,q,e,hq,he].theorem :
  Hom(Hom(V,A),Hom(W,B)) = I (e (x) q)` (C2 + dual + swap), `kronecker q k`, `Powers[..].base`.
- `ConstantIdentity` (me): A = B from e y : A = B at every point of a connected merely inhabited Y.
  Identities of modules are not known to form a set (isEquiv is bi-invertibility, its prop-ness is not
  in the corpus), so the forward/backward linear maps are descended (Fit trick) and SIP rebuilds A = B.
- `PowerClass` (me): (ii) `At[Alg,fp,G,n,Lambda].Pair[V,W,r,fv,bl,dH]`: `Pt[x].identity : M(x) =
  I (q^(x)n)(x)` (M = Hom(desc P(V)^v, desc P(W)^v)), `theorem` ([rep] = [q]^n via KEY),
  `Product[wP,wQ].equation : [q]^n = [p_V^T][p_W]`. bl: rank-1 bases of Lambda's fibres.
- `HomRoots` (me): `At[..,n0,Lambda].Pair[..].Good[wP,wQ,N0,NV0,NW0,bases,ranks].Hypotheses[gv,gw].theorem
  : rho(q) = 1` (Roots with the LocalFree cover). `ranks : N^n = N_V N_W` in K_0 is still a parameter
  (arithmetic, to discharge with ranks r^n, s^n, rs and Rational.nat-times). rho(E) = 1 is the instance W = V.
- `PropGlue`, `TwistedGlue` (worker G): gluing along a mere P + Q cover by univalence (Glue contractible),
  `TwistedGlue.Over.WeightProp` (weights are props), `Glue[X,G,Da,Db,pa,pb,cover].Data[V,W,e]`
  (`glued`, `restrict-V`, `restrict-W`), `Weights[..]` (glued family weighted, `to-given-V/W`),
  `Opens[loc,A,a,b,cm]` (D(a), D(b) cover Spec A from a merely comaximal pair; `loc` = StandardOpens
  Locality as a module parameter).

NEXT: (3) `cancel`: from rho(H') = 1, rho(E) = 1 get c([q] - rs) = 0 (RQ.Q.kernel as in Transposes.Rho),
Transposes.copies + Stabilise for a stable iso of images, tensor with V, W (MatrixTensor.Equivalent,
TensorPowers.block/powers), Datum.theorem, TensorComplements; then Summands.Common.Cancel with Dominance.
(4) discharge `ranks`; restrict V on D(a), W on D(b) to D(ab) (pull back along Spec A_ab -> Spec A_a) and
feed V^(ms) = W^(mr) to TwistedGlue as `e`; goodness of the glued restrictions (P(V^e) = P(V) (x) O^(e^n)).

## Status (2026-11-03, night 10): cancel + the isomorphism on the overlap (sag/twisted)

`../segc sag/twisted changed`: 266 modules, about 5 s fresh; new declarations <= 0.05 s, none opening
more than ~20 definitions (`--opened` checked); no new axioms (Theory parameters + SAG `axioms`).
Negative tests rejected: WeakCancel.Pair.zw (e without transpose), CheapOverlap...rho-h (hV/hW swapped).
- `TensorClasses` (T_U(p) = U [x] p as a function of a projector p over Alg): `Zero` (N + M [x] e = N
  when every fixed vector is 0), `At.sum`, `At.iso` (Image p ~ Image q => T_U(p) = T_U(q), via
  K0Restriction.MapIso.mapped at each x + MatrixTensor.Equivalent + padding), `empty`, `copies`
  (T_U(p^(c+1)) = T_U(p)^(c+1)), `ones` (T_U(1_(k+1)) = U^(k+1)), `free` (U + T_U(1_j) = U^(j+1)).
  Lesson: a local alias `at p = DA.Mats[p.size].at x p.matrix` was opened 3545x; sizes written
  `zero` vs `zeroP.size` cost 3448 opens of zeroP. Write the existing name and the same size.
- `WeakCancel`: `Combine` (monoid algebra), `At.multiplier` (rho = 1 => merely (k+1)(u - N) = 0),
  `Common[k,k']` (c0 with (k+1)(k'+1) = c0+1, `count`), `Stable` (merely Image(u^c + 1_j) ~
  Image((1_N)^c + 1_j)), `Tensor` (Z^c + A = (U^N)^c + A), `Equation` (= Summands.Common.Cancel's
  hypothesis), `Pair[V,W,s,fw,dH,dE,N0,M0,hH,hE].theorem : merely Equation`, `Powers`,
  `Equalise[V,W,r,s,fv,fw,uv,uw,cancel].theorem : merely V^(m+1) = W^(m'+1)` (Dominance + Common).
- `CheapOverlap`: `unimodular` (from a basis of positive rank), `At.Good V NV0` (rho(p) = 1 at NV0+1 for
  every frame data of the descended P(V)^v), `nat-rank`, `ranks` (discharges HomRoots' `ranks`),
  `Pair[V,W,r0,s0,bv,bw,bl,NV0,NW0,hV,hW,gV,gW].theorem : merely V^(m+1) = W^(m'+1)` on Spec Alg, with
  only: bases of ranks r0+1, s0+1 in the fibres, rank-1 bases of Lambda, r^n = NV0+1, s^n = NW0+1, goodness.

Later the same night: Proposition `cheap` COMPLETE (internal form).
`../segc sag/twisted all`: 271 modules, 0 failed, 5.03 s; new declarations <= 0.03 s; no new axioms
(Theory parameters fe/univ/images/surjections, the SAG `axioms` parameter, and `loc` = locality of R as
in TwistedGlue.Opens). Negative tests rejected: GoodRestrict.Data.restricted-entry (no sym),
CheapGlue.SB (b a = ab proved as a b = ba).
- `Transposes.Rho.Multiplier`/`multiplier` (rho = 1 => merely (k+1)(u - N) = 0), now used by WeakCancel
  and GoodRestrict; `WeakCancel.Common` uses `Rational.times-suc`.
- `GoodRestrict.At[Alg,fp,Alg',fp',phi,Mx]`: `Data[w].class` ([p'] = h [p] for frame data pulled back along
  Spec phi), `Rho[N0].theorem` (rho(u) = 1 => rho(h u) = 1), `restrict N0 good mere : Good' N0`.
- Merged from the parallel session (sag/twisted-P): `PowerSums` (power (P^(e+1)) L k = (power P L k)^(count e k + 1)),
  `GoodPowers` (`At.power`, `Power[V,e,wP].Good[NV0,gv].theorem`: V^(e+1) good of rank (e+1)^n N_V).
  Its `Sum` (weight of a sum) moved to `FamilyMoves`; GoodPowers.power-weight = FamilyMoves.Powers.weight.
- `FamilyMoves`: `Pull` (powers commute with precomposition), `Sum`, `Powers` (power of a twisted family
  over any base), `Move` (an overlap identity at one point moves along a path of points).
- `CheapGlue.Over[R,setR,axioms,loc].At[A,fp,G,a,b,cm,la,lb,lab,n0,Lambda,bl]`: `Side[f,c,e,lf,du]` (one
  open: points p_f, families on Spec L_f and Spec L_ab, `same` (point below y . (L_f -> L_ab) is d y),
  `Good[..].theorem` (goodness moves from Spec L_f to the overlap), `Powers[..].theorem` (V^(m+1) . p_f good
  of rank `rank NV0 m`)), `Pair[V,W,r0,s0,bv,bw,NV0,NW0,hV,hW,gV,gW].theorem : merely Result`, Result =
  (m m' : Nat) * (V' twisted on Spec A) * (restrict-a V' = V^(m+1)) * (restrict-b V' = W^(m'+1)) *
  goodness of both restrictions (on Spec L_a, Spec L_b). Localisation witnesses la, lb, lab are parameters
  (they exist merely: AffineInterface.localize).
  Lesson: the identity "descended P(V . p)^v = dual . p" by conversion inside idJ opened 776x; as refl
  lemmas at a point (`at-lf`, `at-ab`) it is checked once.

Duplication left: GoodPowers.Images (I p(x) of sums/copies) parallels TensorClasses (U [x] p of sums/copies).

NEXT (paper, after `cheap`): the glued V' need not be good on A; its defect lies in the kernel of the
restriction (gluing matrices, Lemma `homotopy` -- already in sag/gluing-homotopy), Prop `correct`, and the
main theorem. Optionally: discharge la, lb, lab by AffineInterface.localize in a wrapper.

## Status (2026-11-03, night 11): Proposition `correct` DONE (internal form, sag/twisted)

`../segc sag/twisted all`: 277 modules, 0 failed, 5.74 s; `../segc sag/gluing-homotopy all`: 94 modules, 2.43 s.
No new axioms (Theory parameters fe/univ/images/surjections, SAG `axioms`, `loc` as in CheapGlue).
Negative tests rejected: TwistedCorrect side-basis with beta, beta' swapped; StandardBases Conjugate.xv (worker).
Main statement: `TwistedCorrect.Over[R,setR,axioms,loc].At[A,fp,G,a,b,cm,la,lb,lab,n0,Lambda,bl]
.Correct[V',r0,NV0,bv,hV,gA,gB].theorem : merely Corrected[V',r0]`, with record `Corrected` = rank0 (R = rank0+1),
`corrector` S (projector over A), `corrector-bases` (I S(x) merely has a basis of rank R at every x), power0,
`power-eq` ((R r)^n = power0 + 1), `corrected-good` (CheapOverlap.Good of TwistedTensor.Tensor[V',S].twisted).
Hypotheses as CheapGlue produces them: fibre bases of V' of rank r0+1, r^n = NV0+1, gA/gB = goodness of the
restrictions on Spec L_a, Spec L_b (CG.SA.CF.Good ...). Fibre bases of V' (x) S: TwistedTensor.Tensor.bases.
New files (twisted): PowerTensor, TwistedTensor, RhoMaps (GoodRestrict.Rho moved here, generic in h),
StandardBases (worker), RhoProducts, TwistedCorrect.  gluing-homotopy/Correction: + `standard L Dd E h` (S = E + 1_Dd)
and `Lemma.Result` record + `Lemma.explicit` (keeps the presenter: E = alpha D alpha^-1 over A_a, beta'^-1 D beta
over A_b, from GluedProjector.Explicit.Data.E-a/E-b).
Route as planned: (transfer) GoodRestrict.Data.class + RhoMaps along LocalizationRings.At.to + K0Restriction
Compose/Pointwise (to-beta) gives rho = 1 in K_0(A_a) (MonoidLocalization), multipliers k_a, k_b, kappa =
(k_a+1)(k_b+1) (Kill); (bases) at x with x(s) a unit, x factors through A_s (MonoidLocalizationMap J),
x(S) = dsum (J alpha D J alpha') 1 (PROJECTORMAP.Sum, map-mul, VectorBlocks.Map.map-D), StandardBases.Standard;
(good) TwistedTensor.Class + RhoProducts (respect, product, power) + CheapOverlap.nat-rank + Lemma.final.
Residual costs (<= 0.07 s, opened counts high): Correction.Given.Local.result (presenter record compared by
components, 152x: no record eta); TwistedCorrect...Both.CL/ha: the one conversion of RhoMaps.diff u against
Correction's literal [f] - N opens K0.product 4422x once (cached afterwards: hb 0.01 s); bisected, cause not found.

NEXT: Theorem `main` (Gamma = { s | a good twisted module with fibre bases exists on D(s) } is an ideal):
work over D(s + s') as Spec of a localisation, restrict the good modules from D(s), D(s') to the overlaps
(GoodRestrict), apply CheapGlue.Pair.theorem then TwistedCorrect.Correct (ranks: CheapGlue gives V^(m+1) of rank
(m+1) r; rewrite its goodness ranks into the hV form), base case GoodLine; then induction over the finite cover.
Optionally: discharge la, lb, lab by AffineInterface.localize.

## Status (2026-11-03, night 12): review repairs + `cheap`∘`correct` composed (sag/twisted)

`../segc sag/twisted all`: 282 modules, 0 failed, 6.15 s. No new axioms (same Theory parameters, SAG `axioms`, `loc`).
An outside review found two real interface defects; both are repaired.

1. **Lambda bases were chosen, now mere.** `bl : (x) (g) -> Basis(Lambda x g, 1)` is a function on the gerbe
   groupoid, so it commutes with transport along loops; a loop u acts on Lambda by u^n, so the hypothesis forced
   u^n = 1 for all units: unsatisfiable in general. Now `bl : (x) (g) -> ||Basis(Lambda x g, 1)||` in PowerClass,
   HomRoots, CheapOverlap, CheapGlue, TwistedCorrect. The only non-propositional use was HomImage.Powers.base
   (Hom(L, L) = I 1_1); it is now SCALARLINE: the canonical map I 1_1 -> Hom(L, L), w |-> w_0 id, is an
   isomorphism when L merely has a rank-1 basis (injective = prop; fibres props, merely inhabited), so the
   identity does not depend on a basis.
2. **Common rank.** CheapGlue.Pair forgot the relation between m and m' (and the overlap D(ab) may be empty, so it
   cannot be recovered from the glued iso). WeakCancel now keeps the common multiplier: `Balanced` (Equation with
   c = exponent N0 c0, d = exponent M0 c0), `Pair.balanced`, `PowersB`, `EqualiseB`; CheapOverlap.Pair.balanced;
   CheapGlue.Same (V, W of the SAME rank r0: N0 = M0 judgmentally, so ONE exponent m: V' restricts to V^(m+1),
   W^(m+1)). Old `Pair.theorem`/`Equalise` kept, derived from the balanced forms.

New files: ScalarLine, RankArithmetic (copies a k = rank-1 of A^(k+1); copies-times, times-comm, copies-comm;
in a ring: nat-copies, nat-count, Ranks.at-rank/powered), PowerBases (fibre bases of F^(k+1)), GoodModules
(record GoodModule = twisted family + fibre bases of rank r0+1 + r^n = N0+1 + Good at N0; `regood`: goodness
depends on N only through [N] in K_0, via RhoProducts.respect), CheapCorrect.

MILESTONE: `CheapCorrect.Over[R,setR,axioms,loc].At[A,fp,G,a,b,cm,la,lb,lab,n0,Lambda,bl]
.Step[V,W,r0,s0,bv,bw,NV0,NW0,hV,hW,gV,gW].theorem : merely GoodModules...At[A,fp,G,n0,Lambda].GoodModule`.
Route: normalise V1 = V^(s), W1 = W^(r) (both rank copies r0 s0 + 1 = r s after copies-comm), move goodness ranks
in K_0 (Ranks.powered + regood), CheapGlue.Same, bases of V' from the cover, TwistedCorrect.Correct, tensor bases.
Negative test: dropping the copies-comm rewrite of W1's rank is rejected (Step.bw1).

Also from the review (not yet in the note): the nilpotence needed is Nilpotence.seg (square-zero on two opens +
induction over a finite cover); LQ X.5.5 / lambda-gamma operations / exterior powers (note section 4 item 4) are
NOT needed. Strategic open point: the reduction of Gabber's input to this gluing problem (flattening to a finite
locally free D with a trivialising Zariski cover, then push-forward) has no checked statement yet.

NEXT: Theorem `main`. Gamma(s) = merely a GoodModule over L_s (AffineInterface.localize gives L_s merely) for
G, Lambda, bl restricted along p_s. Needed: (i) restriction of a GoodModule along L_s -> B when s is a unit in B
(GoodRestrict + the `same` trick of CheapGlue.Side), giving closure under multiples and the inputs of
CheapCorrect.Step over A' = L_{s+s'} with a = s/1, b = s'/1 (comaximal in A'); (ii) the output over L_{s+s'}
is Gamma(s+s'); (iii) base case GoodLine (class 1 => Good at N0 = 0); (iv) induction over sum c_i u_i = 1;
(v) Gamma(1) gives a twisted module of constant positive rank on Spec A.

Second review (night 12, after CheapCorrect): no new gap found; 282 modules, 0 failed, 5.55 s. Recommendations
for `main`, adopted as the plan:
- FIRST build one interface: restriction of a GoodModule along an algebra map phi : B -> B' (GoodRestrict +
  the CheapGlue.Side `same` trick, wrapped once). The finite-cover argument must then use only that interface
  and CheapCorrect.Step: it must not reopen frame data or K_0 computations.
- No general ideal construction: prove Gamma closed under multiplication by elements of A and under addition, then
  induct directly over the explicit certificate sum_i c_i u_i = 1 (Fin k recursion).
Still open after `main`: the reduction from Gabber's input (flattening, push-forward).

## Status (2026-11-03, night 13): Theorem `main` DONE (internal form, sag/twisted)

`../segc sag/twisted all`: 285 modules, 0 failed, 6.18 s. No new axioms (same Theory parameters, SAG `axioms`, `loc`).
Negative tests rejected: GoodSums.Sum.comaximal with `dist` unreversed; TwistedMain.sums with `addZ` unreversed.
Built as the second review asked: one restriction interface, then multiples, sums, Fin induction; the cover
argument never reopens frame data or K_0.

- `GoodOpens.Over[R,setR,axioms]`: `Goodness[B,fp].Good N0 M` (rho = 1 at N0+1 for all frame data of M on Spec B);
  `.At[A,fp,G,n0,Lambda,bl]`: `dual x F` (descended P(F)^v at x, pointwise), `Into` (A -> B with h(s) a unit
  factors through L_s), `On[s]`: record `Good` (witness L_s, family on D(s), bases rank r0+1, power-eq, goodness of
  y |-> dual (p_s y) V(p_s y) on Spec L_s), `Gamma = ||Good||`, THE INTERFACE `Restrict[M,B,fpB,pi,phi,same].theorem`
  (GoodRestrict + funext + idJ), `Transfer[ls,M].result` (a GOODMODULES.GoodModule on Spec L_s gives Good on D(s):
  move fibre+weight+bases along p_s(back z) = z; `keep`: moving does not change dual; back(p_s y) = y by sec-ret —
  no half-adjoint coherence needed). `Multiple`/`multiple s c : Gamma s -> Gamma (s c)`, `respect`.
- `GoodSums.Over[..,loc].At[..].sum s s' : Gamma s -> Gamma s' -> Gamma (s + s')`: over A' = L_(s+s'), a = s/1,
  b = s'/1 comaximal (a v + b v = 1), V z = M(p z.1, z.2) on D(a), goodness by Restrict along L_s -> L_a (Into),
  CheapCorrect.Step, then Transfer. All localisations merely (AI.localize).
- `TwistedMain.Over[..,loc]`: `regular-basis`, `LineBasis` (twisted line fibres merely have rank-1 bases), `rank-one`;
  `.At[..].Lines[u].LineDatum` (witness L_u, section of G . p_u, GOODLINE generator sigma, c, law, unit),
  `FromLine` (class 1 => rho = 1 at N = 1; Transfer), `sums` (induction on k, Fin (suc k)),
  `Main[k,u,c,one,lines].theorem : merely Result`, Result = (r0 : Nat) * twisted family V on Spec A * fibre bases
  of rank r0+1 everywhere; hypotheses sum_(i<=k) u_i c_i = 1 (FiniteIdeal.Sums) and merely a LineDatum on each D(u_i).

Notes: k + 1 >= 1 terms (Gamma(0) avoided: for one term use x + 0 = x). Lambda's rank-1 bases `bl` remain a
hypothesis on all of Spec A. Name clash gotcha: file-module names (Base, Datum, ...) cannot be reused as local names.

NEXT: the paper's remark "L_i^n ~ Lambda costs nothing on a finer cover" (not formalised); the strategic open point
stays the reduction from Gabber's input (flattening to D, Theorem main over D, push-forward). Update the note
(gabber-recollement.tex, Theorem main proof) to match: Gamma via D(s) + Transfer, k >= 1.

## Status (2026-11-03, night 13 later): item 1 DONE — Theorem main for any Zariski gerbe with Lambda

`../segc sag/twisted all`: 286 modules, 0 failed, 6.65 s. No new axioms (Z-choice is the SAG `axioms` field).
Negative test rejected: ZariskiMain.NoPoint.collapse with `one` unreversed.
`ZariskiMain.Over[R,setR,axioms,loc].At[A,fp,G,n0,Lambda,bl].theorem : merely TwistedMain Result` — only hypotheses:
G a family of R^x-gerbes on Spec A (A f.p.), Lambda of weight n0+1 with fibres merely of rank-1 bases.
Route (no trace argument, no refinement of a cover): ONE Z-choice on x |-> (g : G x) * Basis(desc x g, 1), where
desc x g = P(Line(g = -))^v descended at x; pointwise basis = Descent at g + `power-bases` (HomBases.hom-bases,
1^n = 1) + TwistedMain.LineBasis + bl. The chosen sections on D(u_i), composed with p_(u_i), ARE the LineData
(sigma = vector, c = form, law = frame law, unit = dual + delta-diag). k = 0: 1 = 0 in A contradicts locality
(loc.1), Result built trivially.
Remaining for Gabber proper: items 2 (flattening of T-covers to a finite free D with a Zariski cover) and 3
(push-forward from D, End descends to an Azumaya algebra, bridge to sag/chatelet AZ_n).

## Status (2026-11-03, night 14): Gabber proper, steps 1-2 of GABBER-PROPER-DESIGN.md section 4

`../segc sag/twisted all`: 347 modules, 0 failed, ~8 s. No new axioms (Theory parameters, SAG `axioms`; `sh` =
chatelet's SheafClosure.Ops for the root topology, a module parameter of the new files only).

Interface refactors (all callers updated, every affected tree re-checked green):
- TwistedModules.At now takes `Banded` = 1-type, ||a = b||, band (no inhabitation); `TM.banded : AGerbe -> Banded`.
  Clients write `TM.At[TM.banded (G x)]`; TwistedLine uses `TM.GB.GL[Gb]` directly.
- picard/LineAssociated (shared by picard, pn, chatelet, twisted, twisted-P): Weight.At takes `PreTor` (torsor laws
  without inhabitation); `pre : Tor -> PreTor`, `tor : PreTor -> ||T|| -> Tor`; Based builds its own pointed torsor;
  weakly-qc takes the inhabitation explicitly. Clients: LinePairing, AffineLineData, TwistedLine, TwistedMain, PathProduct.
- torsor/Gerbe (shared by ~20 trees): `Gerbes.Core[X,gpd,band]` = band identities + path action (pact, pad, pze, pft),
  no conn; `GL[Gb]` is a wrapper re-declaring Core's members (seg has no re-export) plus conn, PT, PTor. All 20 trees green.
- chatelet EtaleRoots/EtaleRing/EtaleCompact/Descent{Evaluation,QC,Average,Generators}: local `module Roots` renamed
  `RootSpectrum` (clashed with twisted's file-module Roots).
- twisted now links chatelet's sheaf/etale/descent closure (56 files + DescentFrames), imported at the end of All.seg.
  NOT yet linked: Prop331/Theorem342/AzumayaProbe closure — chatelet's ProjectiveLines declares a local `Vectors`,
  which clashes with twisted's file-module Vectors (to resolve for the AZ bridge, item 3).

New files:
- Hilbert90.At[T : PreTor, sheaf, local : close T].theorem : ||T|| (line of T is a sheaf, close frame of rank 1 from
  Based, DescentTheoremD, then Fixed = (t) * (f t = 1) a sheaf proposition, close-inhabited).
- TGerbes: record TGerbe (carrier, gpd, inh : close, conn : close, paths sheaves, band); At[Gb].pretorsor (from
  Gerbe.Core), connected (H90), banded : TM.Banded.
- NatSheaf: Nat is a sheaf for the root topology (3.3.3 bound on Root f, characteristic vector descended by R-local,
  finite locality; uniqueness by not-not-root); equality code of Nat via le, nat-set by Hedberg.
- RankDescent.At[Y,inh,conn,k].rank : (k0 : Nat) * (k y = k0 for all y) (unique choice into a sheaf proposition).
Negative tests rejected: Hilbert90 Fixed.Two.one with `sym` dropped; NatSheaf.sheaf with sec-eq unreversed.
Gotchas: `ap suc` is rejected (constructor arity): write `ap (\ t -> suc t)`. A Nat-valued equality code EqN defined
by nested split did not reduce at EqN zero zero (cause not found); the le-based code works. Top has no eta: use
Base.isTop / FinSum.top-prop. Sequential scope: declarations must precede their uses inside a module.

- Towers (step 3 begun): Shape = List Nat, cat; Tower s Y, Points, base, append (dependent; upper, lower), pull
  (pull-points, pull-base), Witness/Cover Y P.  348 modules, 0 failed, 8.4 s.
Review of night 14 (adopted): steps 1-2 accepted; wrappers re-declaring members are the right seg idiom.
Before clearing, add to Towers:
  (a) pullback IS a pullback of points: Points(pull u t) = (y' : Y') * (z : Points t) * (u y' = base z), and the
      base compatibility of append (base (cat) = base t1 . lower);
  (b) free functions RELATIVELY: O(Points t) = O(Y)^m(s) as O(Y)-modules, m(s) = product of stage degrees
      (pointwise power basis), used by both clearing and push-forward; affineness a SEPARATE result.
Split(E x) must require U merely free of rank N (design note corrected); its band and local connectedness are
separate obligations. Vectors clash: rename the local alias in chatelet ProjectiveLines (smaller change).
The EqN reduction issue: investigate separately; keep the le-based code.
NEXT (section 4, step 3): (a), (b), then LocallyConstant, TowerClearing
(equivalence invariant B[1/w] = B_old per stage), TowerGlobalise, RootCovers (bridge via sh.elim), Flattening.

## Status (2026-11-03, night 15): Towers (a) and (b) DONE (step 3 of GABBER-PROPER-DESIGN.md section 4)

`../segc sag/twisted all`: 349 modules, 0 failed, 7.77 s. No new axioms (Theory parameters, SAG `axioms`).
- Towers (a): `PathsTo[A,B,w]` (generic, by J: (x : B a) * (w = (a,x)) is (w.1 = a); first/lift inverse),
  `singleton-to`; `Over.Pullback s Y Y' u t = (y' : Y') * (z : Points t) * (base z = u y')`,
  `to-pullback z' = (base z', pull-points z', pull-base z')` (no recursion: its components ARE the existing maps),
  `pullback : isEquiv (to-pullback ..)` by induction: nil = singleton contraction; cons = `Stage.forward . to-pullback_s`
  definitionally (forward uses `ap (\ p -> p.1)`, the same as pull-base's cons clause), so EQ.compose's .2 is accepted.
  `append-base : base (append t1 t2) z = base t1 (lower z)` (lower_cons = lower_s definitionally).
- TowerFunctions (b): `rank nil = 1`, `rank (d :: s) = Pairing.times (suc d) (rank s)`;
  record `Expansion[s,Y,t]` = map : (Y -> R^(rank s)) -> (Points t -> R), equiv, add,
  scale : map (a v) = (a . base) (map v) for a : Y -> R (the O(Y)-module structure);
  `expansion s Y t` by induction over EVERY base Y. Stage = record `StageLinear[X,n,k]` from
  DescentEvaluation.Generator[idx].Free[k] (+ Linear add/scale), moved from Fin (len lower) to Fin (d+1) by
  subst over Nat of the whole record (so linearity is transported with the map). Step: Functions.post pairing,
  pi-equiv of stages, dependent uncurry (refl both ways), then the expansion over N.
Negative tests rejected: Towers Stage.forward with `sym (sym ..)` (breaks the definitional match);
TowerFunctions rank with factors transposed.
Gotchas: records with parameters are built with `new R[params, field := ..]` (tuples fail to infer);
file-module names `Base` clash again (local module renamed Start).

## Status (2026-11-03, night 15 later): step 3 DONE — Flattening

`../segc sag/twisted all`: 357 modules, 0 failed, 7.64 s. No new axioms (Theory parameters, SAG `axioms`; `sh` only in Flattening).
Division of labour (agreed with the other LLM): it owns sag/gabber-splitting (splitting gerbe, band, Skolem-Noether,
centre lemma; refactors chatelet SkolemNoetherPGL onto it; does the ProjectiveLines `Vectors` rename if needed).
New files (sag/twisted), in import order:
- OpenFractions.At[A,fp,w,g].theorem : merely b, n with x(b) = x(w)^n g(x) on D(w) (localize + spectrum + SQC + LocalizationFractions).
- ShapeCodes: code : Shape -> Nat, decode, decode-code (diagonal unpair/hit ported from sag/stone/Pairing;
  code s = pair(len s, list-code s), decoding by structural recursion with fuel len s — no order lemmas).
- RootRescaling: scaled t b (coefficient t^(q-1-j) b_j), rescale : g(t x) = t^q f(x) when b = t c (induction on q),
  Map.root-map : Root(scaled t b) -> Root c, x |-> x/t, for t a unit; power-unit (LocallyConstant uses it).
- LocallyConstant.At[A,fp,u,h].theorem : merely record Pieces (b_j, value_j, constant on D(u) n D(b_j), cover of D(u)).
  Route as proposed (characteristic functions delta (h x) j summing to 1; no idempotents). Shapes[..].constant for s = decode . code . s.
- TowerClearing: record Frame (Y, YD, incl, w unit on YD, fraction property for VECTORS with one exponent);
  Principal = (Spec A, D(w)) (common exponent k0 + K), Next (stage expansion of TowerFunctions + Pairing keeps the
  property); clear : any shape, any frame, any map e : YD -> X -> merely Result = (t' over Y, E : Points(pull incl t')
  -> Points t, base(E z) = e(base z)). Later coefficients are c . e, i.e. taken along the prefix map (rescalings
  accounted for). A MAP suffices (not an equivalence): the cover argument only needs points of t' over D(w) to give
  points of t. Clearing[A,fp,w].Restrict: point of t' over y with w(y) unit -> point of t over (y, unit).
- TowerAssembly: gather (family of one-shape towers over Top -> tower over the total space; gather-points/base),
  Two/product/project (finite product of towers over one base, points project over the same point).
- TowerGlobalise.At[A,fp,P,local].theorem : Cover (Spec A) P from pointwise Cover Top (P y): Z-choice, LocallyConstant
  per D(u_i), transport to constant shape, gather, clear on D(u_i b_ij), product; cover via AffineCovers + pieces.
- Flattening: At[P].sheaf (Cover Top P is a sheaf: Globalise on Spec B = Root f, prefix the stage f), bridge
  (sh.elim), theorem (A f.p., close (P x) everywhere -> Cover (Spec A) P).
Negative tests rejected: LocallyConstant delta(0,0) = 0; TowerClearing new coefficients unscaled (Stage.e' fails);
TowerGlobalise unit witnesses swapped.
NEXT (step 4): affineness of Points t for a tower over Spec A (AffineSigma, presentation uniform in y; or directly
Spec of the iterated monic quotient) to get D f.p. with Spec D = Points t; then PushForward (retain frame data:
AffineFrameProjector forgets it; positivity via zero sections + not-not inhabitation of towers), uniqueness of rank,
RankNormal, DescendedEnd, GabberMain. Split side: the other LLM.

## Status (2026-11-03, night 15, third part): inputs for the push-forward

`../segc sag/twisted all`: 360 modules, 0 failed, 8.47 s. No new axioms.
Parallel work (other LLM, sag/gabber-pushforward, README.txt there): ProjectiveFree (frame -> merely basis, via
horrocks/LocalFree), SectionNonzero (positive rank fibres + not-not inhabited affine base => sections nonzero),
AffineSectionFrame (frame of sections from global frame data + an R-frame of the scalar functions on Spec A).
New here (sag/twisted):
- TowerAffine: root-witness (Root i = Sol of the one-variable presentation), next (AffineSigma.bounded, bound 1),
  points : FA.Affine X -> FA.Affine (Points s X t), over-spec (towers over Spec A: Points = Spec D, D f.p., merely).
- RankUnique.rank M m n B B' : m = n for LocalFree.Basis of ranks m, n (local R). P Q = 1 from the two bases;
  m = n + k, k > 0 impossible: pad with zero columns/rows, MatrixLeftInverse.k2 gives Q'P' = 1, zero row => 1 = 0.
  No determinants. Negative test: padding rows 1 instead of 0 rejected (zero-row).
- TowerScalars: inhabited (not-not points over a not-not inhabited base; top-inhabited), Linear (R-linear
  equivalence R^m = (X -> R) gives Frames.Frame[Fn X, m]), Tower[s,t].frame (frame of rank (rank s) of the
  functions on points of a tower over Top, from TowerFunctions), Along (frames move along X = Y, e.g. to Spec D).
  Negative test: Linear.zero with scale 1 rejected.
These are exactly the "Remaining work" inputs listed in gabber-pushforward/README.txt (affineness, scalar frame,
not-not inhabitation) plus uniqueness of rank. NEXT: integrate gabber-pushforward into twisted (its README gives the
import order: exterior closure + ProjectiveFreeWorker before the chatelet block), then TwistedPush over the
flattened gerbe: fibre Y_x = Points of the tower pulled to Top at x (TowerAffine + Along), rank descent
(RankDescent with RankUnique), RankNormal, DescendedEnd.
Review of night 15 (adopted, see GABBER-PROPER-DESIGN.md section 5): this worker owns twisted/All.seg and the links
for integrating gabber-pushforward (its README import order). Next milestone: weight-one push-forward with a
well-defined positive rank (rank extracted as (n) * ||Basis(M,n)||, a proposition; affine presentation transported
once inside its truncation), then normalisation. End(U): one shared definition before DescendedEnd / Split_N(E).

## Status (2026-11-03, night 16): the twisted push-forward THEOREM checks (sag/twisted)

`../segc sag/twisted all`: 378 modules, 0 failed, ~9.3 s. No new axioms (Theory parameters, SAG `axioms`,
`loc`, `sh` = chatelet's SheafClosure.Ops; univalence used only as `ua` for one transport per file).
Integration: gabber-pushforward linked (not copied) per its README: exterior closure + ProjectiveFreeWorker
(horrocks) before the chatelet block; ProjectiveFree, SectionNonzero, AffineSectionFrame, PushForwardChecks at the end.
New files:
- PushSections: `affine` (Y affine + frame of Y -> R + not-not Y + fibres merely of rank r+1 => sections merely
  have a basis of positive rank; AffineSectionFrame.Positive at Spec A, then ONE subst along ua of the witness,
  the claim quantified over W, frame, inh, bases); `Rank M = (n) * ||Basis(M, n+1)||` is a proposition
  (RankUnique + nat-set), `extract`.
- TwistedPush.At[A,fp,G : Spec A -> TGerbe].Tower[s,t,r0,W,wt,wb]: fibre Y_x = Points of t pulled to x; W moved
  along pull-base (J: `move`, `keep` preserve weight and bases); V x g = (z : Y_x) -> W_x z g; `weight`
  (Product: transport in a product family is pointwise, J); `positive` (TowerAffine.points over Top,
  TowerScalars.Tower frame, top-inhabited); `rank x : Nat`, `bases x : (g) -> ||Basis(V x g, rank x + 1)||`
  (RankDescent on G x).
- PushMain.At[A,fp,G,n0,Lam,lw,bl].theorem : merely (V on G, weight 1, at each x a rank k with all V x g merely
  of rank k+1). Flattening (P x = G x) -> ZariskiMain on the tower points (G (b z) as AGerbe via TGerbes.connected;
  proved at Spec D, transported once along ua to the affine Points t) -> TwistedPush.
Negative tests (temporary mutations, all rejected): TwistedPush.bases with the rank path reversed; PushSections.along
without Hi.sym; TwistedPush.weight at weight 1 replaced by weight 0.
`--opened`: structural openings only (max 16 per declaration).
Remaining, in order (scope frozen): (1) RankNormal: K x bounded (3.3.3), V' = direct sums to one rank N >= 2;
(2) Azumaya: descended End(V') -> chatelet AZ_N (the other LLM is building the descended End algebra in its own
tree: do NOT duplicate; integrate its files); (3) Split_N(E) comparison (embedding with close-inhabited fibres).

## Status (2026-11-03, night 16 later): one rank + the Azumaya algebra — GabberAzumaya.theorem CHECKS

`../segc sag/twisted all`: 388 modules, 0 failed, ~9.2 s. No new axioms.
- RankNormal: k x <= L (SchemeBounded, 3.3.3), D L = (L+1)!, (k x + 1) | D (L+1) (`divides`, with
  times-plus/times-assoc), V' x = (q x + 1) copies (Efface power over the one-point base), N = D (L+1) = n0 + 2.
  FamilyMoves.Sum generalised from AGerbe to Banded (its only caller updated; gabber-end, which links it, green).
- gabber-end linked (README order, at the end): AlgSIPUA ModuleEnd BasisEnd ModuleEndConjugation DescendedEnd
  DescendedEndSheaf AzumayaProbe DescendedAzumaya.
- GabberAzumaya.At[A,fp,G,n0,Lam,lw,bl].theorem : merely (n, V twisted on G with fibres merely of rank n+2,
  x |-> AZ (chatelet's Azumaya type, M_(n+2)) = descended End(V x)). PushMain -> RankNormal -> DescendedAzumaya.
Negative tests rejected: D with (L+1) for (L+2); divides at L instead of L+1; Azumaya at the wrong N.
Remaining: comparison Phi_x : G x -> Split(E x) (band-preserving, fully faithful).

## Status (2026-11-03, night 16 end): GABBER'S THEOREM (gerbe form) CHECKS — GabberAzumaya.theorem

`../segc sag/twisted all`: 389 modules, 0 failed, ~9.0 s. No new axioms (Theory parameters, SAG `axioms`, `loc`, `sh`).
GabberAzumaya.At[A,fp,G,n0,Lam,lw,bl].theorem : merely
  n, V twisted on G (weight 1) with fibres merely of rank n+2, E x : AZ_(n+2) (= descended End(V x), chatelet's type),
  and for all x, g, g' : G x, phi : (g = g') -> Arrow g g' is an EQUIVALENCE, where Arrow g g' = linear bijections
  V x g -> V x g' intertwining the evaluations E x -> End(V x g), End(V x g') (morphisms of splittings of E x);
  loops go to their band scalars (SplitComparison.loop).
New: SplitComparison (scalar arrows; centre lemma by rank-one f_i = c_o(-) e_i, no matrices; Fibres.to-equiv;
  loops = scalar . band; general g' by ||g = g'|| + J). Negative tests rejected: loop without the weight; scalar arrow
  intertwining reversed; full with conn g' g.
NOT formalised (outside the frozen scope): equivalence G x = Split(E x) of groupoids (needs descent for objects, i.e. G
  a stack); the passage from etale H^2 classes to gerbes (Giraud); univalent Split type (we use explicit morphisms).

## NEXT (fresh session): from the gerbe form to H^2 (Br = Br' for Spec A)
GabberAzumaya.theorem is the gerbe form. To state Gabber literally (torsion c in H^2_et(Spec A, G_m) is delta(cl E)):
 (3, substantive, do first) Split(E) for E : AZ_N is an etale gerbe: objects (U : Module) * ||Basis(U,N)|| * splitting
     E = End U (use explicit morphisms as in SplitComparison.Arrow, or AlgIso + ModuleEndConjugation); band = scalars
     (SplitComparison.Centre generalises verbatim); close-inhabited from close(E = M_N); close-connected by
     Skolem-Noether (sag/gabber-splitting MatrixConjugators.Fibre.Local, raw SkolemNoether; coordinate with its owner,
     do not edit ProjectiveLines). Then Phi_x : G x -> Split(E x) (fully faithful: SplitComparison.full) is locally
     essentially surjective.
 (1, definitional) H^2: either add descent for OBJECTS to TGerbe (G a stack) or define H^2 via the sheafified
     K(G_m,2); then fully faithful + locally essentially surjective => equivalence => cl(G) = cl(Split E) = delta(E).
 (2, lemma) torsion <=> Lambda: n c = 0 (G^(x)n has a global object) gives a weight-n line (as TwistedLine);
     GerbeTensor exists for Zariski gerbes only.
Scope frozen to these three; report which of them checks.

## H^2 bridges: parallel plan (2026-11-03, end of night 16) — RULING: StackGerbe
Ruling (user agreed to the recommendation): keep TGerbe and GabberAzumaya as they are; add a record
StackGerbe = TGerbe + descent for objects, used only for the H^2 statement.
Shared interface (checked, owned by A): twisted/SplitObjects.seg — Obj, Arrow, arrow-eq, identity, scalar.
Workers: A = the session continuing this handoff (owns twisted/All.seg, merges); B = HANDOFF-SPLIT-B.md
(splittings merely isomorphic, Skolem-Noether); C = HANDOFF-TORSION-C.md (torsion <=> Lambda).
A's plan, in order:
 A1 SplitSIP: Id Obj o o' = Arrow o o' (ModuleSIP2 on the module, AlgSIP on the splitting via
    ModuleEndConjugation.action, the basis part a proposition); so Split(E) is a 1-type whose paths are Arrows.
 A2 SplitBand: Arrow o o = R^x (SplitComparison.Centre generalised to any Obj; move Centre to take an Obj,
    keep SplitComparison as a client); band homomorphism from composition of arrows.
 A3 SplitGerbe: for E : AZ_N, Split(E) is a TGerbe: close-inhabited from close(E = M_N) (M_N = End(R^N) by
    BasisEnd on the standard basis), connected by B's theorem (merely, hence close), paths are sheaves
    (Arrows: subtype of maps between sheaf modules), band A2; and a STACK (descent of objects: modules by
    DescentTheoremD, splittings by descent of maps).
 A4 StackGerbes + H2: record StackGerbe; H2(A) := || Spec A -> StackGerbe ||_0 (U l+ level); delta(E) := cl(Split E).
 A5 Comparison as types: Phi_x : G x -> Split(E x), ap Phi = SplitComparison.phi (via A1); fully faithful
    (SplitComparison.full); fibres of Phi are propositions, close-inhabited (A3 conn + G inh) and sheaves
    (G a stack) hence inhabited: Phi_x is an equivalence; so cl(G) = delta(E) for G a StackGerbe.
 A6 Final: GabberH2.theorem: for G : Spec A -> StackGerbe with torsion class (C's Lambda), merely E : AZ_N with
    delta(E) = cl(G). Merge B and C (their READMEs give import orders).
Paste prompts: see the end of the night-16 report in the chat, or:
 A: "continue unit/sag/twisted from 'H^2 bridges: parallel plan' in unit/sag/HANDOFF-GABBER-HOMOTOPY.md; you are worker A; work autonomously A1..A6, merging B and C when their READMEs report checked theorems"
 B: "you are worker B: do unit/sag/HANDOFF-SPLIT-B.md autonomously"
 C: "you are worker C: do unit/sag/HANDOFF-TORSION-C.md autonomously"

## Status (2026-11-03, night 17): H^2 bridges A1-A6 DONE — GabberH2.theorem CHECKS (sag/twisted)
`./segc sag/twisted all` (from unit/): 405 modules, 0 failed, ~8.1 s. No new axioms (Theory parameters univ (also at l+,
StackGerbes.Eq), fe, propUA + images/surjections (Quotient, Truncation); SAG `axioms`, `loc`, `sh`).
GabberH2.Over[R,setR,axioms,loc,sh].At[A,fp,G,stk,n0,torsion].theorem :
  || (n : Nat) * (E : Spec A -> AZ_(n+2)) * Id H2 (delta n E) (cl G) ||
  with G : Spec A -> TGerbe, stk x : G x is a sheaf (descent for objects), torsion x : (n0+1)_* (G x) has an object
  (BandChange.Obj = GabberAzumaya's Lambda), H2 = (Spec A -> StackGerbe) / mere equality (Quotient = set truncation),
  cl G = class of x |-> lift (G x), delta E = class of x |-> Split(E x).
New files (in order in All.seg): EndCentre (centre lemma, SplitComparison.Centre now a client), SplitSIP (A1: Id Obj o o' ~
Arrow o o'), BasisFrames (LF.Basis <-> DL.Frame, free => sheaf), StackGerbes (A4: StackGerbe = (X : U l+) * band * Laws,
Eq = band-preserving equivalence gives identity, H2, lift), SplitBand (A2), SplitGerbe (A3: paths sheaves, standard
splitting, stack condition by gluing over G_i with Pi (g : G_i), conn from SplitConnected; OfAzumaya.gerbe), SplitEquivalence
(A5: ap Phi = phi, fibres sheaf props locally inhabited, band preserved), GabberH2 (A6).
Merged: B (links AlgSIP2 MnElementary SkolemNoetherConj SkolemNoether -> ../chatelet, SplitConnected -> ../split-b) and
C (BandChange, BandChangeGerbe -> ../torsion-c; C1, C2 used: GabberH2's torsion hypothesis is BandChange.Obj).
NOTE for torsion-c: twisted/All.seg now imports BandChange, BandChangeGerbe; empty OWN-IMPORTS before regen.sh.
Negative tests rejected: SplitBand scalar-comp reversed; SplitEquivalence band to the inverse.
NOT formalised (outside the frozen scope): C3 (group law on H2 and n cl(G) = cl(n_* G)); the torsion hypothesis is
stated as "(n0+1)_* G has an object at each point" (T2 of torsion-c/C3-PLAN.md), not as n cl(G) = 0 in a group H2.

## NEXT (fresh session): remove the parameter `sh` — construct the closure, everything at level l
Goal: GabberH2's theorem from univalence + fe + propUA + replacement (images, surjections) + SAG axioms at ONE
level (SAGAxioms[l,l]); no `sh` parameter. Note: unit/doc/gabber-h2.tex (update §1, Remark 4.4, §6 at the end).
Key idea (user): use REPLACEMENT for the universe problem, but only via essential smallness (replacement does
not resize arbitrary propositions).
 S1 Split(E) is essentially small: S = AlgIso(E, M_N) -> Obj, sigma |-> (R^N, std basis, sigma . (End R^N = M_N))
    (SplitGerbe.Standard); Obj locally small (SplitSIP: paths = Arrow : U l); replacement image Im : U l, the
    inclusion an embedding; merely surjective (mere basis M = R^N, transport sigma); so Obj ~ Im.
 S2 StackGerbe with carriers in U l (StackGerbes): H2 over small stack gerbes; Split(E) enters via Im (transport
    band/laws along the equivalence, or SG.Eq). Removes Remark 4.4(3) of the note (size gap).
 S3 Construct the closure at level l: close P := Towers.Cover Top P. proposition, inc (empty tower): immediate;
    modal: Flattening.At[P].sheaf (already proved WITHOUT sh — move it out of Flattening's sh-module);
    elim into sheaf props Q at any level k: induction on the shape (one stage: G_f -> Q gives Q);
    lex (sheaves of U l form a sheaf): Pi-gluing over G_f + univalence (as SplitGerbe.Stack: Pi (g : G_f) F g).
    Package as an Ops value at level l (SheafClosure[l,l]); if `[j]`-polymorphism is forced, provide l only and
    rethread.
 S4 Rethread the level-l+ uses of sh: SplitGerbe (inh, conn), SplitEquivalence (Onto), StackGerbes (laws, up,
    close-up), DescendedAzumaya/AzumayaProbe (Azumaya = ... close (Id Alg A M): replace by close (AlgIso A M),
    small by AlgSIPUA — chatelet's file: prefer a bridge on the twisted side), GabberAzumaya, GabberH2.
    Check every other sh user (DescentTheoremD, Hilbert90, TGerbes, Flattening, NatSheaf, ...) is at level l.
 S5 GabberH2 instantiated with the constructed closure; ./segc sag/twisted all; negative test (e.g. elim into a
    non-sheaf prop rejected); update note §1 (◇ constructed), Remark 4.4 (size gap closed), §6 (parameters).
Worker C's tree links twisted files (regen.sh): tell the user if a linked file's interface changes.

## Status (2026-11-03, night 18): `sh` REMOVED — GabberH2.Closed.theorem CHECKS, closure constructed, one level
`./segc sag/twisted all`: 408 modules, 0 failed, ~9 s (chatelet 402, gabber-end 383, split-b 389, torsion-c 408 also OK).
GabberH2.Closed[R,setR,axioms,loc].At[A,fp,G,stk,n0,torsion].theorem : || (n) * (E : Spec A -> AZ_(n+2)) * delta n E = cl G ||
Parameters: Theory (univ, images, surjections; fe, propUA derived), SAGAxioms[l,l], loc. No closure parameter.
 S3 EtaleClosure (+ TowerDescent): close P = Towers.Cover Top P; proposition, inc (empty tower), modal = Flattening.Sheaf
    (Flattening split: module Sheaf without sh, module Over[..,sh] = bridge + theorem for any level-l closure), elim at any
    level k by induction on the shape (TowerDescent[l,k]), lex by Pi-gluing + ua (EtaleClosure.Lex); ops : SheafClosure[l,l].Ops.
 S4 rethread: every file of the chain takes sh : SheafClosure[l,l]...Ops (no [j]); `(sh @l)` -> `sh`. Chatelet Descent*
    (TheoremD, Basis, Generators, Span, Fractions, Evaluation) too; their chatelet callers (DescentAzumaya, DescentIdeal,
    DescentLeftInverse) and torsion-c BandChangeGerbe keep polymorphic sh and pass `sh @l`. DescendedAzumaya (gabber-end):
    Azumaya M = (A) * sheaf * sh.close (AlgIso A M) (level l), bridge Chatelet[shp].to-probe to AzumayaProbe's Id-form.
 S1 SplitSmall: D = Splits(R^N), f s = (R^N,|std|,s), Small = replacement image (images @l @(l+)), j embedding,
    fibres inhabited by J on the module path of a basis (moved), j-equiv; band on Small = SplitBand.bnd (j a) (ap j p).
 S2 StackGerbes at level l (StackGerbe : U l+, H2 : U l+, Eq by univ @l), lift trivial, `homotopic` (bands along homotopic
    maps, J on funext path). SplitGerbe.OfAzumaya.gerbe is carried by Small (gpd via set-from-equiv, inh from
    close(AlgIso E M_N), conn from SplitConnected, paths retract of arrows, stack via j and Obj's large stack proof).
    SplitEquivalence.Onto: fibre of Phi filled by sh.elim @(l+) + mere arrows (SplitConnected); ON.equivalence : G x ~ Small,
    ON.preserves (ap-comp, homotopic, band).
 S5 GabberH2.Over takes any level-l closure; GabberH2.Closed instantiates EtaleClosure.ops. Negative test (EtaleClosure):
    elim into ||A|| (not a sheaf) rejected. Note unit/doc/gabber-h2.tex updated (Prop p:close, Prop p:small, Split_0,
    universes U0 c U1, Remark scope: size item removed, section 6).
torsion-c: OWN-IMPORTS emptied and regen.sh run (its All = twisted's All). Interfaces changed for linked files: TGerbes,
Hilbert90, StackGerbes, SplitGerbe, SplitEquivalence, DescendedAzumaya, Flattening, chatelet Descent* (sh now level-l Ops).
Still open (frozen scope): C3 (group law on H2, n cl(G) = cl(n_* G)); torsion stated as a global object of (n0+1)_* G.

## NEXT (fresh session): C3 full route — group law on H2, n cl(G) = cl(n_* G), hypothesis as n cl(G) = 0
Read torsion-c/C3-PLAN.md first; tonight's changes simplify its steps 2-4:
 C1 Size: modules merely free of rank one form a connected, locally small type (paths = LinEquiv in U l), so by
    replacement (as SplitSmall) it is small; hence line families on G, and phi_* G, are small (carrier in U l).
 C2 General band change phi_* for homomorphisms phi : (R^x)^k -> R^x (weight phi on families over a product of
    gerbes); BandChange's band proof does not use the weight (only Point.object does). phi_* G a StackGerbe:
    stack by Pi-gluing of line families (as SplitGerbe.Stack), paths sheaves, Hilbert 90 for same-weight families.
 C3 Morphism criterion: f : G -> H over phi gives phi_* G ~ H (fully faithful by C1 of torsion-c, essentially
    surjective by descent for objects); transitivity psi_*(phi_* G) ~ (psi phi)_* G.
 C4 Group law: G (x) H = m_*(G x H); unit = trivial gerbe, inverse = (u |-> u^-1)_*; laws by C3 + StackGerbes.Eq;
    H2 an abelian group (set quotient, laws lifted along Quotient).
 C5 (T1) n_* G ~ m_*(Delta_* G) ~ G^(x)n, so cl(n_* G) = n cl(G); (T2) cl(K) = 0 iff K has a global object
    (H2 truncates whole maps, so the path is global under the truncation; TrivialGerbe).
 C6 GabberH2 restated with hypothesis n cl(G) = 0 (for G : Spec A -> StackGerbe); note gabber-h2.tex: drop
    Remark scope items, add the group law section.
Scope frozen to C1-C6; report which theorem statements check.

## Status (2026-11-03, night 19): C1-C6 DONE — GabberTorsion.Closed.theorem CHECKS (hypothesis n cl(G) = 0 in the group H^2)
`./segc sag/twisted all`: 415 modules, 0 failed, ~13 s (torsion-c 415, gabber-end 383, split-b 389 also OK; torsion-c regen.sh run).
GabberTorsion.Closed[R,setR,axioms,loc].At[A,fp,G,stk,n0,torsion].theorem : || (n) * (E : Spec A -> AZ_(n+2)) * delta n E = cl G ||
 with torsion : Id H2 (times cl-G (suc n0)) zero in the abelian group H2Group.At[Spec A]. No new axioms (same Theory parameters,
 SAG axioms at one level, loc). GabberH2.Closed (object hypothesis) kept.
Design (differs from torsion-c/C3-PLAN.md): no (R^x)^k bands. A CHARGED type = (X, mere conn, w : loops -> R^x, any function),
TwistedModules.Charged; TM.At now takes a Charged (callers pass TM.charge B); weights relative to any loop function (WeightBy,
Homs.WeightsBy, Homs.Same[om]). BandChange.At[C : Char] = line families of weight w over any close-inhabited charged type
(Power[Gb,n] = n_*); BandChangeGerbe.At[C] (Isos/H90/paths) + Power[Gb,n].Point; sh now level-l there.
SIGN: L(X,w) has class -w cl; D G = L(G, beta); G + H = D L(G x H, beta x beta); so n.G = D(n_* G).
New files (in All.seg order, after GabberH2): GerbeMaps (Map: band-preserving map of stack gerbes => Id; Shrink: large gerbe-like
type + split-onto small cover => StackGerbe via replacement, inv-bnd), LineGerbe (Lines small model, PiGlue descent, At[C,pt].gerbe,
Into: generic band lemma), GerbeOps (tg, char, dual, Pull[C,D,phi,compat].With[ptC,ptD], Eval (ev carries w to the band),
DoubleDual, trivial = L(Top,1), Pointed (point => = trivial), dual-trivial), GerbeSum (Prod of chars, Pair[G,H].K, sum),
GerbeLaws (Comm, Neutral, Inverse, Assoc, push, times, times-push : n.G = D(n_* G)), H2Group (Unary/Binary descend, comm, unit,
inverse, assoc, times, T1, trivial-class (T2 =>), trivial-class-back), GabberTorsion (Over, Closed).
Negative tests rejected: ev-inverse (GerbeOps), ratio-refl (GerbeSum), pr2-wrong (GerbeLaws).
Note unit/doc/gabber-h2.tex: new section 5 (line families, maps, group law, cl K = 0 iff ||Pi_x K x||, Theorem 5.6), scope remark removed.
Possible cleanup (not needed): SplitGerbe/SplitSmall could use GerbeMaps.Shrink; SplitEquivalence.Onto is an instance of GerbeMaps.Map.

## NEXT (other session): StackGerbe = root-sheafification of K(R^x,2) — see HANDOFF-K2-COMPARISON.md

## Status (2026-11-03): K(R^x,2) comparison DONE (HANDOFF-K2-COMPARISON.md)
StackGerbe is a sheaf (StackSheaf), K = AGerbe is K(R^x,2) (GerbeSpace: connected, loops ~ Tor), and the
inclusion eta : K -> StackGerbe is ◯-connected with fibres ||S.1|| (StackComparison): H^2 = ||X -> ◯K(R^x,2)||_0.
418 modules (twisted), torsion-c 418, gabber-end 383, split-b 389. No new axioms. Note §5.1.
