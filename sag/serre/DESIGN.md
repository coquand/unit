# Serre's nonvanishing theorem for S², without joins

Target (the theorem of github.com/olympichek/cubical-serre, `serreNonvanishing`):
for every N there are k > N and a non-trivial element of π_k(S²).

Assumptions: the Theory parameters of `sag/em` (univalence, images and their
surjectivity) and the universal property of S² (`SphereAxiom.Sphere`), at two
universe levels.  No join, suspension or pushout is formed.

## 1. Maps out of joins (Joins.seg)

CPⁿ = Σ (b : K(ℤ,2)), (o = b) ∗ ⋯ ∗ (o = b)  (n+1 factors), and S^{2n+1} is its
fibre over o.  The proof only maps out of these types, so we define the
type of maps out of them instead of the types.  Since
Map(A ∗ B, X) = Σ f g, Π a b, f a = g b, and Π b, f a = g b is the path
(const (f a) = g) between maps out of B, put, for types A and X:

    JU 0     = (A → X, x ↦ const x)
    JU (n+1) = step (JU n)
    step (T, c) = (Σ (h : A → X) (k : T), Π a, c (h a) = k ,  x ↦ (const x, c x, refl))

`J n` = (JU n).1 is "maps (n+1)-fold join of A → X", `c n` the constant maps.
Then

    Map(CPⁿ, X)      := Π (b : K(ℤ,2)), J n (o = b) X
    Map(S^{2n+1}, X) := J n (o = o) X

attach = evaluation at o; include = second projection; extend = J on p : o = b.

`step` respects equivalences under X (`step-ueq`: induction on the equivalence,
then J on the path e ∘ c = c').

## 2. Lemma 1: joins of the circle are odd spheres (JoinSpheres.seg)

Let A have the circle property: F ↦ (F a0, ap F g) : (A → Y) ≃ Σ y, y = y for
all Y.  Write Ω^{m+1}(X, x) for Lp m x (iterated loops at refl), and
Sph m = (Σ x, Ω^{m+1}(X, x), x ↦ (x, refl)).  Then, under X,

    JU n ≃ Sph (2n).

Proof.  n = 0: the circle property, with ap (const x) g = refl.
Step: by `step-ueq` it suffices that step (Sph m) ≃ Sph (m+2) under X:

    Σ h s, Π a, ι (h a) = s
  ≃ Σ s, Σ h, Π a, ι (h a) = s          (swap)
  ≃ Σ s, (A → fib ι s)                  (Π over Σ)
  ≃ Σ s, (A → (refl = s.2))             (fib ι (y, β) ≃ (refl = β), J)
  ≃ Σ s, Σ (δ : refl = s.2), δ = δ      (circle property)
  ≃ Σ y, Ω^{m+3}(X, y)                  (contract the singleton (β, δ))

and the constant map goes to (x, ap (const refl) g) = (x, refl).

## 3. Plan (theorem statements; lemmas added only when a proof needs them)

1. Lemma 1 (above).  CHECKED: JoinSpheres.Circle.lemma1; at o: CPMaps.CP.sph.
2. Lemma 2: if X is 2n-truncated, c n : X → J n (o = b) X is an equivalence;
   so Map(K(ℤ,2), X) ≃ Map(CPⁿ, X).  CHECKED: CPMaps.CP.Lemma2.every, restrict-equiv.
   Also checked: attach/include/extend, and CPMaps.CP.Obstruction.extends
   (G extends to CP^{n+1} once the Ω^{2n+1} part of its attaching map is refl).
3. Lemma 3 (degree): ψ_q acts on Ω^{2n+1} through Lemma 1 by q^{n+1}.
4. Lemma 4′ (Hopf): Map(fib_σ b, X) ≃ J 1 (o = b) X, σ : S² → K(ℤ,2); S³ := fib_σ o.
5. Cohomology of K(ℤ,2): x^k ≠ 0 in H^{2k}(K(ℤ,2); 𝔽_p).
6. The cup structure used by `CupPower`; `LoopCup`; `Stages`; `Obstruction`; the theorem.

## 4. The Hopf step (analysis, 2026-12-05)

What the proof needs from S³ (`LoopCup`, `BottomClass`, `PrimeClass`):
(a) π_k(S³) → π_k(S²) injective for k ≥ 3 (easy for F = fib σ: Ω^{k+1} K(ℤ,2) is contractible);
(b) a class on ΩS³ with p-th cup power 0 (`LoopCup`): sections over S³ of
    z ↦ ((north = z) → K), built from the SUSPENSION structure S³ = ΣS²;
(c) the bottom value, computable from Map(CP¹, X) ≃ Σ x Ω²(X,x) (no S² type needed).

For F = fib σ, maps out are computable abstractly:
  Map(F, Y) = Π_{s:S²} ((σ s = o) → Y)
            ≃ Σ (u : L → Y), (ap (q ↦ transport q u) gen = refl)     [dependent S² elimination]
            ≃ Σ (u : L → Y), Π_p (ap u (w p) = refl)                  [w: rotation of L = (o = o)]
            ≃ Σ y, Ω³(Y, y)                                           [contract (ℓ, r) as in Lemma 1]
But (b) needs dependent elimination over F, which needs the CANONICAL form
(φ ↦ (φ f0, ap³ φ surf3) is an equivalence), i.e. naturality in Y of every step:
the dependent S² elimination with its canonical forward map s ↦ (s base, apd² s surf)
and coherence of ap²-composition, ap²-id and Σ-path lemmas.  Large.

Option: first prove Serre for S³ under Unit's S³ axiom (Sphere3Axiom), where (b) is the
repo's argument and (c) needs no S²; then Hopf separately as the theorem
"F = fib σ satisfies the S³ axiom" (S³ axiom from S² axiom; also makes pi3-s2-postnikov's
π₄(S³) = ℤ/2 unconditional from the S² axiom alone).

## 5. CP¹ (CP1.seg)  CHECKED: CP1.CP1.cp1 : Map 1 ≃ Σ x, Ω²(X, x)

Map 1 → (Π over Σ) → constants (X ≃ Π b, (o = b) → X, by J) → Yoneda at o → happly
→ precomposition with Ω K(ℤ,2) ≃ K(ℤ,1) → circ0 → contract the singleton (y, q).

## 6. Order agreed 2026-12-05: S³ first, Hopf later

Serre for S³ under Sphere3Axiom, then "fib σ satisfies the S³ axiom".  What the
S³ argument still needs (repo modules in brackets):
- the degree lemma: ψ_q acts by q^{n+1} on the attaching sphere [JoinDegree, Extension];
- cup products  K(𝔽_p, 2a) × K(𝔽_p, 2b) → K(𝔽_p, 2(a+b)) and the power u ↦ u^p
  [CupPower];  Unit has only the cup square κ : K(ℤ,2) → K(ℤ,4) (pi3-s2-postnikov);
- u^p = 0 on ΩS³ [LoopCup];
- x^p ≠ 0 on CP^p: by Lemma 2 this is gen^p ≠ 0 in H^{2p}(K(ℤ,2); 𝔽_p), and any
  CP^p → K(𝔽_p, 2) is c·gen (Lemma 2 + H4Bilinear.H2) [ProjectiveGysin, ProjectiveCup];
- functoriality of J n in X (postcomposition: the pullback h^*);
- primes above N, roots of X^d − X in 𝔽_p [Primes, PolynomialRoots, Residues].

## 7. No truncation (agreed 2026-12-05)

Cohomology = the mapping type into K(𝔽_p, m) (Map n K on CPⁿ), never ∥−∥₀.
- vanishing statements are proved by explicit homotopies (LoopCup glues an explicit
  section; its "mere" came only from truncated input);
- non-vanishing statements are negations, and ¬A ↔ ¬∥A∥;
- theorem: Σ k > N, Σ (α : Ω^k S²), ¬(α = refl);
- Stages are Σ-types: q by finite search in 𝔽_p, extensions by Obstruction.extends;
- cup ring laws are pointwise paths of maps K_a × K_b → K_{a+b};
- Gysin becomes an equivalence of mapping types (Thom form):
    Map_*(K(ℤ,2), Y) ≃ Σ (s : K(ℤ,2) → Y), y0 = s o
                     ≃ Σ s, Π b, ((o = b) → y0 = s b)         (Yoneda, as in CP1)
                     ≃ Π b, Σ (y : Y), ((o = b) → y0 = y)    (swap)
                     = Π b, Map_*(Σ(o = b), Y)
  and for Y = K(𝔽_p, d+2) each factor should be K(𝔽_p, d) naturally (K(ℤ,2) simply
  connected; o = b is a circle torsor with only a mere point: the step needing care),
  giving Map_*(K(ℤ,2), K_{d+2}) ≃ Map(K(ℤ,2), K_d).  If this is "divide by x", then
  gen^p ↦ … ↦ const 1 : 𝔽_p, not null, so gen^p ≠ 0.

CHECKED (Thom.seg, 2026-12-05):
- Thom.thom : Map_*(K(ℤ,2), Y) ≃ Π b, SMap (o = b), SMap A = Σ y, (A → y0 = y);
  thom-o: at (o, refl) the value is (s o, q⁻¹), by definition;
- Thom.smap-o : SMap (o = o) ≃ Ω²(Y, y0)  (the CP1 chain with x := y0);
- Thom.Divide: for any fibrewise φ b : K → SMap (o = b), if smap-o ∘ φ o : K → Ω²(Y, y0)
  is an equivalence then (K(ℤ,2) → K) ≃ Π b, SMap (o = b) ≃ Map_*(K(ℤ,2), Y)
  (connectedness of K(ℤ,2), as in CPMaps.Lemma2.every).

The torsor step is therefore reduced to CONSTRUCTING φ, and φ cannot avoid the cup
product: an element of Π b, SMap (o = b) with constant first component y0 is a map
Σ b (o = b) → ΩY from a contractible type, hence constant; so φ_b k must move its
first component with b, i.e. k must give a pointed map K(ℤ,2) → K_{d+2}, and
φ_b k = thom (x ⌣ k) b.  So the remaining input is
    μ : K(G,d) → Map_*(K(ℤ,2), K(G,d+2))   (k ↦ x ⌣ k)
with μ followed by thom at o and smap-o equal to (an equivalence) K_d ≃ Ω²K_{d+2}:
the suspension compatibility of x ⌣ −.  CupSquare.kappa is the case G = ℤ, d = 2
on the diagonal; its construction (delooping, Cor. 11) is the model for μ.

DONE (2026-12-05): the torsor step, for every abelian G and d = n+1 ≥ 1.
- CupX.Cup[G, n]: CupSquare generalised from (ℤ, d = 2) to (G, d): iota : K_d ≃ Ω²K_{d+2},
  c1 (circle property), c2 : K(ℤ,2) →* Map_*(K_d, K_{d+2}) by delooping (Cor. 11;
  Map_*(K_d, K_{d+2}) is 2-truncated by Lemma4.cor5-map), cup-norm.
- ThomCup.Divide[G, n]: μ k = x ↦ c2 x k ("x · k"), φ b k = thom (μ k) b;
  norm : smap-o (φ o k) = iota k (sides (a)-(d): thom-ap, Thom.sing-conj, ev-ap, ap-conj,
  LoopHomotopy, Eckmann-Hilton), hence
    divide : (K(ℤ,2) → K(G,d)) ≃ Map_*(K(ℤ,2), K(G,d+2)),   β ↦ thom⁻¹ (b ↦ φ b (β b)).
- Thom also states smap-o-def (by definition) and thom-ap (the path is q⁻¹ · ap s p).

DONE (2026-12-05, later): d = 0 and the pointwise form.
- CupX.Cup[G, d] and ThomCup.Divide[G, d] for every d >= 0: the only use of d >= 1 was
  the truncation of Map_*(X, Y) by cor5-map with c = d, which needs isConn (suc d) (K d);
  at d = 0 that is (-1)-connectedness of G, given by its point (Cup.cX).  So
    Divide[G, zero].divide : (K(Z,2) -> G) ~ Map_*(K(Z,2), K(G,2)).
- ThomCup.Divide.xdot beta = (x |-> c2 x (beta x), pointed as mu (beta o)), and
  divide-xdot : divide beta = xdot beta.  Proof: thom (xdot beta) b = phi b (beta b), the
  points agree by definition and the paths by J on p : o = b (both q^-1 at (o, refl));
  then divide beta = thom^-1 (thom (xdot beta)) = xdot beta.

## 8. The degree lemma (plan, 2026-12-05)

Upstream (JoinDegree, Extension) states it as a Brouwer degree, fiberPower n q of degree
q^(n+1) on S^(2n+1), and uses it only through  g . fiberPower = loopPower d . g  for g into
a loop space, merely.  Here it is stated directly on mapping types, untruncated:

  for A with the circle property and f : A -> A with r : f a0 = a0 and
  conj r (ap f g) = g^q,  precomposition f^* on J n A X corresponds under Lemma 1 to
      (x, alpha) |-> (x, alpha^(q^(n+1)))      (power of the outermost loop of Omega^(2n+1)).

Pieces:
- D0 (Powers): pow r on Id Z z z; pow-add, pow-mul; ap-pow: for alpha : refl = refl in
  Id Z z z, ap (pow r) alpha, conjugated by pow r refl = refl, is (alpha)^r (ap-trans and
  interchange at refl).  Iterating: ap^2 (pow r) on Omega^2 of a loop space is pow r.
- D1 (functoriality): f^* : JU n A' -> JU n A under X, f^* o c = c by definition;
  step-ueq intertwines the step maps of intertwined maps (induction on the equivalence,
  stated for a general pair of maps, so nothing is computed through eqind).
- D2 (Key is natural): key-equiv intertwines step(f, pow r on Sph m) with pow (q r) on
  Sph (m+2): the circle property gives the factor q (E (F . f) = transport of (F a0, (ap F g)^q)
  along ap F r), the contraction of (beta, delta) gives ap^2 (pow r) = pow r (D0), pow-mul.
- D3: psi_q : K(Z,2) -> K(Z,2) (EMMaps.Functor for q : Z -> Z) has ap psi_q at o of degree q
  on the circle Omega K(Z,2) ~ K(Z,1) (EMMaps.loopK, then Omega K(Z,1) ~ Z sends g0^q to q).
- Use (Stages): for X = Omega S3 the outer power on Omega^(2n+1)(X, x) is the pointwise loop
  power of maps (Eckmann-Hilton), giving upstream's g . fiberPower = loopPower d . g, as a path.

## Status

`./segc sag/serre all` (from unit): 89 modules, 0 failed, 1.0 s (2026-12-05, after Stages).
CircleProperty.Circle[Y] locks its generator per Y; Circle0 proves they are all
equal to g0 (band injective) and gives circ0 for the one generator g0.

D0 CHECKED (Powers.seg): Pow.pow (u^(r+1) = u^r . u, so refl^r = refl at each numeral),
pow-refl, ApPow.ap-comp2, whisk-conj, ap-pow : conj (pow-refl r) (ap (pow r) a) = a^r.

D1 CHECKED (Joins.seg, JoinMaps.seg).
- Joins: UMap (maps under X, compatibility pointwise), Pre (explicit step map of f : A -> A' and
  m, f^* = pre n), StepEq.step-ueq (the explicit step map of the identity; an equivalence by eqind
  on a proposition, being pointwise the identity at the identity).  lemma1 uses it (eqind has no
  computation rule, so nothing downstream computes through it).
- JoinMaps: ucomp; umap-ind; UPath.umap-path; smap-comp; Assoc; UmapComp; umap-step-ueq.

D2 CHECKED (Degree.seg): Degree[A, a0, g, circ, X, f, r0, q, deg].degree n t :
    L n (f^* t) = (y, beta^(q^(n+1)))   where L n t = (y, beta),  L n = lemma1 n,
for f of degree q (conj r0 (ap f g) = g^q), via a path of maps under X
    f^* ; L n = L n ; (pw (q^(n+1)), pi)   for some pointing pi (thm).

D3 CHECKED (Psi.seg): psi = EMMaps.KMap[Z, Z, times q].K 2 (times q x = q x, a group map).
- deg1: on K(Z,1) the looping of K 1 is u |-> u^q (loopK 0, c0-conj by definition, band-pow);
- deg2: on Omega^2(K(Z,2), o) the double looping of psi is a |-> a^q
  (loopK 1: loop psi = e ; K 1 ; e^-1; loop-comp, deg1, loop-pow, pt-inv-l, loop-id);
- deg g: Degree's hypothesis for f = loop psi on L = (o = o), for EVERY g.

Circle property of L = (o = o) CHECKED (CircleL.seg), no eqind: Transfer (if B has the circle
property, h : B -> A an equivalence, r : h b0 = a0, then A has it with g = conj r (ap h g');
sq by J on r, then precomposition . circ'), instance gL, circL along e1^-1.  precomp-equiv moved
here from Thom.  CPMaps.sph is now Circle[L, refl o, gL, circL, X].lemma1 (join-equiv, the eqind
transport, is deleted), so Obstruction and Degree use the same Lemma 1.

CP^n application CHECKED (DegreeCP.seg): DegCP[q, X]
- psiStar n G b = (fb b)^* (G (psi b)), fb b p = r^-1 . ap psi p  (precomposition with psi on CP^n);
- move: phi^* (G c) = (phi . r1)^* (G o) for r1 : c = o (J on r1, refl at the base);
- attach-psi: attach (psiStar G) = f^* (attach G), f = loop psi;
- degree-cp: if sph (attach G) = (y, beta) then sph (attach (psiStar G)) = (y, beta^(q^(n+1))).

Stages, LOOP FORM (decided 2026-12-05, replacing the plan "functoriality of J n in X").
A map CP^n -> Omega(Y, y0) is taken as a loop at the constant map in Map n Y, fibrewise:
    Lmap n = (b : K(Z,2)) -> Id (J n (o = b) Y) (c y0) (c y0).
Pointwise products of maps into Omega Y are then compositions of loops, and everything happens
at the fixed Y: no naturality of Lemma 1 in X, no iterated ap2 on Omega^(2n+1).  Precomposition
with psi on loops is the loop action of the map under Y (f^*), and Lemma 1 enters through its
loop action, which is a homomorphism.

CHECKED (LoopAct.seg): act m u = conj (m.2 y) (ap m.1 u) for m : UMap X w w';
act-trans/-sym/-pow (homomorphism), act-comp (act (m1 ; m2) = act m2 . act m1), act-null
(m.1 an equivalence: act m u = refl -> u = refl), Vert.vert (a loop in (z : Y) * B z with first
projection refl is ap (y, -) of a loop in the fibre).

CHECKED (Extension.seg): Ext[q, Y, y0]
- include (ap of the second component), psiStar n G b = act (fb b)^* (G (psi b)), attach-psi;
- pointed n u: ap (first component of Lemma 1) u = refl;
- diff n G b = (G b)^d . (psiStar n G b)^-1, d = q^(n+1)  (upstream's difference);
- Null: G pointed => diff G o = refl.  s = act L (G o) is vertical, s = ap pair de; by Degree.thm
  act L (psiStar G o) = act (FM pw) s = ap pair (de^d) (pw-ap, conj-indep-Om); so
  act L (diff G o) = (ap pair de)^d . (ap pair de^d)^-1 = refl, and act-null;
- Extend: F with F o = refl extends (fibre over b: spoke (F b) then funext of F b = refl by J on
  p : o = b); include-G1 : include G1 = F;
- THEOREM extension n G pt : (G1 : Lmap (n+1)) * (include G1 = diff G) * pointed G1.

CHECKED (LoopAct.seg, added): pact m H = (m.2 x)^-1 . ap m H . m.2 y for H : w.2 x = w.2 y
(act = pact at x = y, by definition); pact-comp (dc-trans, ap-dc).

CHECKED (BottomDegree.seg): Bottom[q, Y, y0].bottom-degree u pt b :
    psiStar 1 u b = (u b)^q        for u : Lmap 1 with Extension.pointed 1 (u o), every b.
Route (CP1.cp1 not used; nothing computes through eqind):
- M2 = CP1.M2 = (x y : Y) * Pi b p, (\_ -> x) = (\_ -> y), under Y; xi b : M2 -> J 1 (o = b) Y,
  (x, y, Hf) |-> (\_ -> x, \_ -> y, Hf b); PsiT on M2 is DEFINED as the third component of psi^*,
  so xi (psi b) ; pre 1 b = PsiT ; xi b by definition (sq-def, refl).
- Representation: Xi = \ t b -> xi b t is an equivalence (CP1.e12, e01^-1), so funext u = ap Xi s
  (ap-equiv, used through sec/sec-eq only) and u b = act (xi b) s (u-rep); s pointed (y-coordinate).
- Main (as Null): Th : M2 -> Sph 1, (x, y, Hf) |-> (y, phi (x, pact B0 (Hf o refl))), an equivalence
  (CP1.e23, ap-equiv of E, swap, Key.fibEq); square PsiT ; Th = Th ; FM1 as a path of maps under Y:
  pointwise Nfib = mv (J on r + funext DC.hpt) ; pact-comp ; Degree.Zero.eq0 ; phi-trans ;
  Degree.Core.fib-sq ; conj-indep-Om ; pw-ap; the pointing pi1 of FM1 is chosen so that the
  coherence at the constants is Degree.G.  Then act PsiT s = s^q by Vert + act-null.
- psiStar 1 u b = act (pre 1 b) (act (xi (psi b)) s) = act (xi b) (act PsiT s) = (u b)^q.

CHECKED (ExtendBottom.seg): ExtBottom[q, Y, y0].extend-bottom m k hk G pt, for
hk : q^(m+2) = k + q and pointed G : Lmap (m+1), gives G1 : Lmap (m+2) with include G1 = diff G,
G1 pointed, and  bot (m+1) G1 b = (bot m G b)^k  (bot m = include iterated m times, to Lmap 1).
Lemmas: include-psi (include commutes with psi^*; pt-snd), pointed-incl, bot-pt, bot-psi,
bot-tps (bot preserves u^d . v^-1), then pow-add and cancel-r.

CHECKED (arithmetic, 2026-12-05): sag/serre-arith symlinked (NatOrder NatMul Search Residues Primes
PrimeField PolynomialRoots StagesArith; see its DESIGN.md).  One name per notion: Powers.mul deleted
(Pow.pow-mul uses NatMul.mul), Degree.e deleted (the exponent is NatMul.pow1 q n = q^(n+1) everywhere).

q-free refactor: Extension.Maps[Y, y0] holds Lmap, include, lpow (pointwise power), pointed (now
through CPMaps.sph, Lemma 1 at o, not Degree.Lm); Ext[q, Y, y0] opens it and adds psi_q.
ExtendBottom.Bot[Y, y0] holds bot, bot-cong, bot-pt, pointed-incl, tps, bot-tps; ExtBottom[q, Y, y0]
keeps include-psi, bot-psi, extend-bottom.

CHECKED (Stages.seg): Induction[n, prime, Y, y0, value, valuePower] with
  value : Maps.Lmap 1 -> Mod[n].Res,
  valuePower k u : value (lpow 1 k u) = mulR (reduce k) (value u);
- Stage m = (G : Lmap (m+1)) * pointed (m+1) (G o) * Not (value (Bot.bot m G) = zeroR);
- Next[m, below, st].next : Stage (m+1)  for below : m+2 < p  (StagesArith.step, extend-bottom with
  hk = gap^-1, funext of the restriction, valuePower, StagesArith.scale-nonzero);
- THEOREM Tower[first].stage : (m : Nat) -> Lt (suc m) (suc n) -> Stage m  (Sigma, no truncation).

NEXT (what the final theorem still needs, Y = Omega S^3):
- the bottom value: value/valuePower from the class u : Omega S^3 -> K(F_p, 2) (upstream BottomClass);
- the first stage: CP^1 = S^2 -> Omega S^3 adjoint to the identity, value 1 (upstream `first`);
- the obstruction at CP^p: u^p = 0 on Omega S^3 (LoopCup) against x^p /= 0 on CP^p, so Stage (p-1)
  cannot extend; then primeAbove N and the theorem.
