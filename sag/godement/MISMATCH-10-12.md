# Godement §10–§12 in Unit: where the formal text and the informal text differ

Files: `Modules.seg` (§10), `Combinations.seg` (§11.1–4), `LinearMaps.seg`
(§12.1–2), `Matrices.seg` (§12.3). 623 lines in total, all in the Theory
segment: no new axioms (parameters `univ`, `images`, `surjections`). Every theorem of §10–§12 is checked except the ones
listed under 6 below.

The differences fall into five kinds: notation that Godement overloads,
steps he uses "without explicit reference", logical steps that are silent
in the informal text, small errors in the text, and material that was not
formalised.

## 1. Notation

- **Two zeros, two additions.** Godement uses 0 and + for both the ring
  and the module ("this does not in fact lead to any confusion"). In Unit
  they are different constants: `K.zero`, `K.add` and the module's
  `vzero`, `vadd`. The module record has 15 fields; Godement's definition
  has two axioms, (M 1) and (M 2).
- **`K^n`.** Godement defines `K^n = K × … × K` for `n ≥ 1`. Example 4
  then identifies it with the maps `{1,…,n} → K`, and Remark 1 adds the
  convention `K^0 = {0}` with the empty basis. Unit takes Example 4's
  identification as the definition: `Kn K n = Fin n → K`. The case `n = 0`
  then needs no convention.
- **Sets versus families.** Godement speaks of "a finite set of elements
  `a_1, …, a_n`", but uses them as a sequence. For instance, he notes that
  independent vectors are "necessarily distinct", which only makes sense
  for a family. Remark 1 then switches to families `(a_i)_{i∈I}`. In Unit
  a system of vectors is always a family `Fin n → M`. The remark about
  distinctness is not needed anywhere.
- **Left and right modules.** For §12.3 Godement switches to right modules
  so that the equations read `η_i = Σ_j α_ij ξ_j`; he calls the switch "a
  trivial exercise". Unit works with left modules, so the equations read
  `η_i = Σ_j ξ_j α_ij`. §10.4 (`opposite`, `to-left`, `to-right`) makes
  right `K`-modules literally left `K°`-modules, so his version is our
  version instantiated at `K°`. The identity `K° = K` for commutative `K`,
  an equality of rings, is not proved.

## 2. What "without explicit reference" amounts to

Godement says the consequences of (M 2) and formula (1) of §12 will be used
"without explicit reference". In Unit these steps are lemmas, and they make
up most of the text:

- **Finite sums.** `x_1 + … + x_n` is a definition, `sum`, by recursion
  on `n` over `Fin n`. It comes with the lemmas `sum-ext`, `sum-zero`,
  `sum-add`, `sum-smul`, `sum-swap`, `sum-single` and `sum-delta`. They
  appear on 31 lines of the four files. Godement's ellipses and the
  induction behind "and for general n is proved by induction on n" are
  these lemmas.
- **Linearity of `lc`.** `lc ξ a = Σ ξ_i a_i` is linear in `ξ`
  (`lc-add`, `lc-smul`, `lc-neg`, `lc-comb`). This is the "trivial
  calculation" in the proof of §11 Theorem 1.
- **Sums in `K^n` are componentwise** (`sum-at`). Godement never states
  this; it is needed for the canonical basis and for Remark 1.

## 3. Steps that are silent in the informal text

- **Unique choice gives the coordinate functions.** "To generate" is an
  existence statement ("satisfied by at least one n-tuple"), so in Unit it
  is a mere existence. Godement then says "It follows that the coordinates
  of x are functions of x". This step is unique choice: his logic gets it
  from τ. In Unit it is a lemma. Independence makes the type of
  expressions of `x` a proposition (`expr-prop`), so the truncation can be
  eliminated (`coords`). No choice is used. This is the step that makes
  Theorem 3 of §12 constructive: the linear map is
  `f x = Σ coord_i(x) c_i`.
- **Theorem 2 of §11, a) ⇒ b).** The hypothesis "x is a linear
  combination" is a mere existence, and Godement uses a specific
  expression of `x`. This is legitimate because b), linear independence,
  is a proposition (`independent-prop`). The formal proof states this
  explicitly.
- **The inverse of an isomorphism (§12 Theorem 1).** "Isomorphism" means
  bijective. In Unit a bijection is an `isEquiv` with a section and a
  retraction. The informal `f⁻¹` is the section, and the proof that it is
  linear needs the fact that the section is also a retraction (`sec-ret`).
  Godement's "which is visibly equal to λu + μv" hides this step.
- **Kronecker δ.** `f_i(a_j) = 1 if i = j, 0 if i ≠ j` is a definition by
  cases on `i = j`. It is constructive because `Fin n` has decidable
  equality (`fin-dec`). For an arbitrary index set it would need
  decidable equality on `I`, which is one reason §11.5 is not done.
- **Equality of linear maps.** Remark 1 of §12, the "canonical bijection"
  between `Hom(K^q, K^p)` and matrices, is an `Equiv`. Showing that two
  linear maps are equal uses function extensionality twice, together with
  the fact that linearity is a proposition (`linear-prop`, because the
  modules are sets).
- **"Regard isomorphic modules as identical".** After Theorem 1 (p. 185–186)
  Godement writes: "In practice we often regard two isomorphic modules L
  and M as being identical. More precisely, if we choose an isomorphism f
  of L onto M, then we can translate any algebraic relation between
  elements of L into an analogous relation between the images of these
  elements under f, and hence translate any property of L into an
  analogous property of M." The same remark is made for groups (§7
  Remark 6, p. 115–116). The "more precisely" is exactly the univalent
  reading: the identification depends on the chosen `f`, and what is
  translated is what can be stated about modules. It is now checked in
  `Identifications.seg`: an isomorphism gives an equality of modules
  (`sip`), every equality comes from exactly one isomorphism
  (`sip-equiv`), transport along `sip f` is `f` on elements
  (`translate`), and a relation `Q C v` stated for all modules `C` and
  families `v` passes from `v` to `f ∘ v` (`relation`). With a basis of
  `n` vectors, `M = K^n` (`free-eq`), which is the identification of
  §12.3. See section 7.

## 4. Errors and gaps in the text

- **§10 Theorem 1 (and §7 Theorem 1), unions.** The sufficient condition
  "for all `i, j` there is `k` with `M_i, M_j ⊂ M_k`" is vacuous for
  `I = ∅`. The union of the empty family is `∅`, which is not a
  submodule. Unit adds the hypothesis that `I` is inhabited (`union`,
  parameter `ne`).
- **§12 Corollary 2 (typo).** "the homomorphism `f : K^n → M` which maps
  each `e_i` to `e_i`" should read `c_i`. In Unit, "`c` generates `M`" and
  "`ξ ↦ Σ ξ_i c_i` is onto" are the same type: `generates-surjective` is
  the identity.
- **§12 Theorem 2.** The proof writes "`f(L')` contains `μu + μv`" where
  it should be `λu + μv`.

## 5. Places where Unit follows Godement's own route

- **Submodules.** Godement defines a submodule as an additive subgroup
  that is closed under scalars, then gives the criterion "`0 ∈ M'` and
  `λx + μy ∈ M'`". Unit takes the criterion as the definition
  (`IsSubmodule`) and proves that it agrees with Godement's definition
  (`submodule-godement`, `godement-submodule`), using `−x = (−1)x` as he
  does.
- **Linear maps.** As in Godement, linear means `f(λx + μy) = λf(x) + μf(y)`,
  shown equivalent to additive and homogeneous.
- **§12 Theorem 3.** The proof is Godement's: define `f` with the
  coordinate functions, then show uniqueness by formula (1). Injective iff
  the `c_i` are independent, surjective iff they generate.
- **Corollary 1.** The direction "isomorphism ⇒ basis" uses the
  uniqueness part, exactly as Godement does ("one and only one
  homomorphism").
- **§12.3.** The matrix is `α_ij = coord_i(f a_j)`, and equations (6)
  follow from formula (1) applied twice. The second application is to
  `coord_i`, which is a linear form. Godement notes this in §12 Example 3,
  after he has used it.

## 6. Not formalised

- Examples that need geometry or analysis: §10 Examples 2, 3, 7, 8;
  §11 Examples 9–11, 13–15; §12 Examples 1, 5–7. The library here has no
  ℝ and no Euclidean geometry.
- **§10 Example 5 / 10 (`Z`-modules are abelian groups).** Not done. It is
  straightforward from `Integers` and the powers in `Order`.
- **§10 Example 9 (submodules of `K` are left ideals).** Not done:
  `Rings` has only two-sided ideals.
- **§11.5, infinite linear combinations.** "Almost all zero" needs the
  support `{i | λ_i ≠ 0}` to be finite, so decidable equality in `K` and
  in `I`, and a sum that does not depend on the chosen finite `J`.
  Godement says it is not used before §26.
- **§11 Theorem 3 (bases of finite-dimensional vector spaces).** Godement
  defers it to §19. Constructively it needs "division ring" to mean
  discrete (every element is 0 or invertible) and a way to decide linear
  dependence of a finite family, which is Gaussian elimination.

## 7. Two kinds of identification

Godement writes "we identify" or "we regard as identical" in two different
situations, and only the first is made literal by univalence
(`Identifications.seg`).

- **Along an isomorphism.** (X × Y) × Z and X × (Y × Z) (§2, which Godement
  calls "strictly speaking, contradictory"); isomorphic groups and
  modules (§7 Remark 6, §12); a module with a basis and `K^n` (§12.3);
  later End(K^n) and M_n(K) (§14), GL(n, K) and Aut(K^n). With
  univalence these are equalities, and his convention is a theorem
  (`assoc-eq`, `sip`, `free-eq`). Transport along the equality is the
  isomorphism (`assoc-coe`, `translate`), which is the precise content of
  his "translate any relation by applying f".
- **Along an injection.** K inside L = K × K by x ↦ (x, 0) (§9, the
  construction of C from R; Godement's footnote there says the integer `n`
  and the fraction `n/1` are never identical, "all that can be said is
  that the mapping n → n/1 is injective"), N ⊂ Z ⊂ Q, M_i
  inside M_1 × … × M_p (§13), the basis vectors e_x of the free module on X
  with the points x. Here a set is identified with its image, which is not
  isomorphic to the whole of the larger set. Univalence identifies the set
  with its image (a subtype), not with the larger set; in Unit these stay
  explicit inclusions.

A related remark (§5, introduction) is also of the first kind: "the
notion of an integer is what subsists of the notion of a finite set when
equipotent sets are considered as identical". With univalence, equipotent
finite sets are merely equal, and Nat is the set of components of the type
of finite sets: two finite sets are merely equal iff they have the same
number of elements (`count-eq`), and maps from Nat to a set are maps from
finite sets (`Universal.equiv`). No quotient is needed.
