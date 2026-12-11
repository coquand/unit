# Godement §18–§19 in Unit: where the formal text and the informal text differ

Files:
- `FinFamilies.seg`: finite families. This file covers concatenation, skipping
  an index, `last`/`init` on `K^(n+1)`, and search in `Fin n`.
- `KernelImage.seg`: §18.1.
- `Noetherian.seg`: §18.2–§18.4 and Theorem 3 b′ ⇒ a. It also proves Remark 2
  for principal ideal rings.
- `FreeSubmodules.seg` (Classical): Theorem 3 a ⇒ b′, Remark 2 for division
  rings, and the bases of §18.4.
- `ZDomain.seg`: ℤ is an integral domain (constructive).
- `FreeZn.seg` (Classical): the Corollary of Theorem 3 (ℤⁿ).
- `MaximalCondition.seg` (Classical.DC): Theorem 4, NR2 ⇒ NR3.
- `Dimension.seg`: §19.4–§19.5 and Theorem 13 given bases.
- `FiniteSubsets.seg`: sums along an injection; subsets of a finite set
  X = {x₁, …, xₙ} and their bridge to families.
- `Bases.seg` (Classical): §19.1.
- `GodementBases.seg` (Classical): §19 Theorems 1, 2 with Godement's proof,
  for subsets.
- `DimensionTheorems.seg` (Classical): the Corollary of Theorem 9, §19.6,
  and §19.7.

No new axioms. The parameters are:
- Theory: `univ`, `images`, `surjections`.
- Classical: `lem`.
- Classical.DC: `dc`. This segment is nested in Classical and is new. Its
  parameter is dependent choice for relations on a type of any level:
  ```
  dc : [l] (X : U l) (R : X -> X -> U l) -> ((x : X) -> ||(y : X) * R x y||) ->
       (x0 : X) -> ||(f : Nat -> X) * (f 0 = x0) * ((n : Nat) -> R (f n) (f (n+1)))||
  ```

## 1. Which segment, and why

**§18.** Most of §18 is constructive and lives in Theory:
- Theorem 1;
- Theorem 2 in both directions;
- §18.4 (solutions of a homogeneous system form a finitely generated
  module);
- in Theorem 4, NR1 ⇒ NR2 and NR3 ⇒ NR1;
- in Theorem 3, b′ ⇒ a;
- Remark 2 for a principal ideal ring that is an integral domain.

Two places use more:
- **Theorem 3, a ⇒ b′ (Classical).** The induction on n splits a submodule
  L of K^n by the last coordinate f. Godement separates two cases: f(L) = 0,
  or f(L) = Ka with a ≠ 0. Deciding which case holds is the only use of
  `lem` (`Step.decide-at`). Remark 2 for a division ring is also in
  Classical. Every left ideal is then 0 or K, and telling which needs `lem`
  (`division-a`, via `dne`).
- **Corollary of Theorem 3 (Classical).** ℤ is an integral domain
  constructively (`ZDomain.domain`, by the rules of signs on z = ±m). That
  every ideal of ℤ is principal uses §7 Example 8 (`SubgroupsZ`), which
  needs `lem`: one must decide whether the ideal contains a positive
  integer. Godement's proof (Remark 2, then Theorem 3) is followed:
  `FreeZn.corollary` for ℤⁿ, and `corollary-module` for any ℤ-module with
  a basis of n vectors.
- **Theorem 4, NR2 ⇒ NR3 (Classical.DC).** Godement picks a non-maximal
  element, then a larger one, and so on. That is dependent choice. The
  proof runs dc on the type of ideals in the family. That type has level
  l+1, so dc is used at `l+`. Excluded middle is used only to turn "no
  maximal element" into "every element has a strictly larger one".

**§19.** The constructive core is in Theory, in `Dimension.seg`, under a
hypothesis of decidable equality:
- Theorems 6 and 7, and the corollary on homogeneous systems;
- dimension;
- Example 1;
- Theorem 8;
- Theorem 13 for L, Ker f and Im f given with bases.

Theorem 1 ("a finite-dimensional space has a basis") is in Classical. With
decidable equality alone, one cannot decide whether a vector lies in the
span of others, so the greedy extraction of a basis cannot be done. Every
result that rests on Theorem 1 is therefore in Classical (`Bases.seg`,
`DimensionTheorems.seg`):
- Theorems 2 and 10–12;
- Corollaries 1 and 2;
- Remark 1;
- the Corollary of Theorem 9;
- Theorem 13 for any f.

**The choice made for §19.** The constructive files take the decidable-
equality hypothesis. Classical takes `lem`, and decidable equality is then
derived from it (`ClassicalField.dK`).

## 2. Fields: three hypotheses, not one

Godement: "a division ring", meaning every x ≠ 0 is invertible. Here,
`Dimension.Field` takes three hypotheses:
- `div : DivisionRing`, in Godement's form;
- `dK : DecEq K.R`. Without `lem`, this does not follow from `div`.
  Gaussian elimination (`Pivot`) needs a coefficient that is decidably
  nonzero.
- `nt : 1 ≠ 0`. Godement's definition allows the zero ring, where every
  x ≠ 0 is invertible vacuously. Theorem 6 fails there: every family is a
  basis of the zero module.

## 3. Formal statements that differ in shape

- **§18 Theorem 1, relative to a submodule.** Theorem 1 is proved for a
  submodule S of E (`Theorem1`). Its kernel is `S ∩ f⁻¹(0)` and its image
  is `f(S)`. Godement's statement is the case S = E, which is
  `Godement.theorem1` with the kernel `E × (f x = 0)`. Noetherian rings need
  the relative form, because the induction works inside K^n.
  - "We can choose preimages a′ᵢ of the generators of the image" is finite
    choice, which needs no axiom (`FGen`).
- **Sets of ideals (NR3).** "A non-empty set of left ideals" becomes a
  proposition-valued family `Fam : Subset K → U l` of ideals that is merely
  inhabited. A family of level l, rather than a subset of the power set,
  avoids resizing.
- **Theorem 7.** Godement: "if M is generated by n vectors, any n + 1 vectors
  are dependent". The formal theorem (`Spanned.theorem7`) assumes only that
  the q vectors lie in the span of the p given ones. It does not assume that
  the p vectors are a basis or that M is finitely generated. The proof is
  Godement's: reduce to K^p and eliminate (`dep-kn`).
- **Dimension.** `Dim n` is "E has a basis of n vectors", truncated. By
  Theorem 6 it is a proposition in n (`dim-unique`), and `FinDim` is a
  proposition (`findim-prop`). Godement says "finite-dimensional" for
  "finitely generated". The two notions agree only through Theorem 1, so
  they are equivalent only in Classical (`theorem1`, `Th12`).
- **§19 Theorem 2.** Proved twice.
  - `GodementBases` follows Godement, with subsets of X = {x₁, …, xₙ}
    (`FiniteSubsets`): a subset is c : Iₙ → Bool, and free / span /
    generating / basis are Godement's notions with coefficients zero
    outside c. Among the free subsets containing A one of largest size
    exists by the pigeonhole bound and excluded middle (least m with no
    free subset of |A| + m + 1 elements); only "no free subset with one
    more element" is used. The statement is Godement's: A ⊂ B ⊂ X, B a
    basis.
  - `Bases.Extend` processes the xⱼ one at a time (greedy) for families;
    the later files use it.
  - Subsets and families agree: c is free iff the family of its elements
    is independent, and both have the same span (`FiniteSubsets.Of.
    Elements.free-iff`, `span-iff`), through sums along an injection
    (`sum-along`, which contains invariance under permutations).
- **Theorem 10.** The equivalences are proved in a cycle a ⇒ b ⇒ c ⇒ d ⇒ e ⇒ a
  (`Th10`). For e ⇒ a: if Σ ξₖxₖ = 0 with ξᵢ ≠ 0, the n − 1 vectors other
  than xᵢ already generate (`Drop.drop-gens`).
- **Theorem 12.** The converse direction takes the largest r for which r
  independent vectors exist. This is the least m with no m + 1 independent
  vectors, computed with `CS.least`, Classical §5 Remark 2. A family of size
  r is a basis by Theorem 10 c ⇒ d.
- **Corollary of Theorem 9.** For a subspace S, dim S ≤ dim E, with equality
  iff S = E (`Subspace`). Godement derives this from Theorem 9
  (annihilators), which is not formalised. Here the proof uses Remark 1 and
  Theorem 10 b ⇒ d.
- **Theorem 13, Corollary 1.** Godement proves "injective ⇔ surjective when
  dim L = dim M" from Theorem 13. The formal proof goes directly through
  Theorem 10:
  - f injective sends a basis to an independent family of n vectors (b ⇒ d);
  - f surjective sends it to a generating family of n vectors (d ⇒ e ⇒ a).

## 4. Not formalised

- §19 Theorems 3–5 and 9 (annihilators, consistency of linear equations),
  Theorems 14–17 (rank, rank of a matrix), Corollaries 2 and 3 of
  Theorem 13.
- The exercises of §18 and §19.
