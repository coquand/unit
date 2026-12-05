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

NEXT: check the formal part of the Thom equivalence (to Π b, Map_*(Σ(o = b), Y)),
then the torsor step; then the degree lemma; then cup products.

## Status

`./segc serre all` (from unit/sag): 59 modules, 0 failed, 0.26 s (2026-12-05).
CircleProperty.Circle[Y] locks its generator per Y; Circle0 proves they are all
equal to g0 (band injective) and gives circ0 for the one generator g0.
