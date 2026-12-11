# Godement §15–§17 in Unit: where the formal text and the informal text differ

Files:
- `ChangeOfBasis.seg` (§15);
- `Duality.seg` (§16);
- `DirectSums.seg` (§17).

All three are in the Theory segment: no new axioms (parameters `univ`,
`images`, `surjections`). The following are checked:
- every numbered theorem and corollary of §15–§17;
- the constructions the theorems rest on: GL(M), the transition matrices
  with formulae (5) and (7), the dual, the bidual, the transpose, the sum
  of submodules, the direct product with its projections and injections,
  and direct summands.

Section 4 lists what was not formalised.

## 1. Left modules: every matrix statement is over K°

§15 and §16 use right modules ("Let M be a finitely generated free right
K-module"); §17 returns to left modules. The development keeps left
modules throughout, as in §13–§14 (MISMATCH-13-14.md, section 1).

**How Godement's statements translate.** A left K-module is a right
K°-module. So wherever Godement has `M_n(K)` and `GL(n, K)`, the formal
statements have `M_n(K°)` (the ring `GLn.MatOp`) and its units. The
product there is `opmul`; it equals the product of `MatK[opposite K]`
(`OpProduct.opmul-op`). For one of Godement's right L-modules, take
`K = L°`: the statements become his, with `L°° = L`.

**Places where this shows:**
- **§15.2.** `f ↦ A(f)` is a ring isomorphism `End(K^n) → M_n(K°)`
  (`to-mul`, `to-one`). So f is an automorphism iff `A(f) ∈ GL(n, K°)`
  (`automorphism-invertible`, `invertible-automorphism`).
- **Theorem 1 (§15).** The vectors `b_j = Σ_i β_ij a_i` form a basis iff
  β is a unit of `M_n(K°)` (`NewBasis.theorem1`).
- **Theorems 2 and Corollary (§15).**
  - `A' = V⁻¹ A'' U` and `A'' = U A' U⁻¹`, with the products computed in
    `K°` (`ChangeOfMatrix.theorem2`, `Similar.corollary`).
  - **Units in K vs K°.** Godement's "invertible in M_n(K)" and the
    formal "invertible in M_n(K°)" are different conditions for a
    non-commutative K. Theorem 4 c) relates them through the transpose:
    A is invertible in `M_n(K)` iff ᵗA is invertible in `M_n(K°)`. Neither
    Godement nor the formal text states that the two conditions coincide
    for the same matrix.
- **§16.1.** The dual of the left module E is a right K-module, i.e. a
  left K°-module (`Dual.dual`). This is Godement's remark "if we start
  with a left K-module L … it will be a right K-module".
  - **Scalar multiplication.** `(f·λ)(x) = f(x)λ`, where Godement has
    `(λf)(x) = λf(x)`.
  - **The isomorphism θ.** `θ : E* → K^n` is K°-linear.

## 2. K°° is K only up to an isomorphism

`opposite (opposite K)` has the same carrier, operations and laws as K
once the definitions are unfolded, but it is not the variable `K`. So
`Module[K°°]` and `Module[K]` are different types. This shows up in two
places:

- **The bidual.** E** is a module over K°°. The canonical map `j : E → E**`
  sends x to a K°-linear form on E* (`Bidual.j`). Its linearity is stated
  pointwise, `j(sx + ty)(f) = s·j(x)(f) + t·j(y)(f)` (`j-linear`). This is
  the form in which Godement verifies it ("this relation means that
  w(f) = u(f)α + v(f)β for all f").
- **Theorem 4 c), the converse.** Godement: "if ᵗA is invertible, then by
  what has just been proved the matrix ᵗ(ᵗA) is invertible, i.e., A is
  invertible". This applies the direct part over K° and reads the result
  over K°° = K. The formal proof instead proves the identity
  `ᵗ(XY) = ᵗY·ᵗX` once more, with the roles of K and K° exchanged
  (`tr-mul-op`), and repeats the two-line argument (`tr-invertible`).

**The identification K°° = K.** `OppOpp.oo-eq : Id Ring (opposite (opposite K)) K`.
- **Why no univalence is needed.** The two rings have the same carrier
  and, after unfolding, the same zero, one, addition, multiplication and
  negation. Only the proofs of the laws differ: in K°° associativity of
  multiplication is `symH (symH (mul-assoc x y z))`. The laws form a
  proposition (`RingLaws.laws-prop`, by function extensionality and
  because the carrier is a set), so the equality is the constructor
  applied to the equality of the law proofs. Univalence would be needed
  only for an identification along a non-trivial isomorphism of carriers.
- **Godement's converse, literally.** With the identification, the
  converse of Theorem 4 c) is Godement's argument (`OppOpp.tr-invertible`):
  the direct part over K°, applied to ᵗA, gives that ᵗ(ᵗA) = A is
  invertible over K°°, and transport along K°° = K gives invertibility
  over K.
- **Both proofs are kept.** The proof through `tr-mul-op` remains
  (`tr-invertible`).
- **The bidual is unchanged.** Linearity of `j` stays pointwise. Making
  it literal needs E** transported to a `Module[K]` along the same
  equality; this was not done.

## 3. Different routes

- **§15.1, GL(M) = units of End(M).** Godement: a unit is bijective; "the
  converse is obvious". For the converse, the inverse of a bijective
  linear map must be shown to be linear. That is §12 Theorem 1
  (`Inverse.linear`), used in `Automorphisms.equiv-unit`.
- **§15.2, units under a ring isomorphism.** Godement: "an isomorphism of
  a ring U onto a ring V clearly maps the set U* of units onto V*". The
  formal proof (`UnitIso`) shows that the inverse bijection is again
  multiplicative, then maps units both ways.
- **§15.4, the transition matrix.**
  - **Godement's definition.** The matrix of `w = v⁻¹ ∘ u : K^n → K^n`,
    where u and v send the canonical basis to (a) and (b).
  - **The formal definition.** The matrix of the identity of M with
    respect to (a) and (b) (`Transition.alpha`). It is the same matrix:
    column j holds the coordinates of `a_j` in (b).
  - **Formulae (5) and (7).** Formula (5) is then the formula (6) of §12
    for the matrix of a linear map (`formula5`). Formula (7) is the column
    formula for the matrix β of the identity with respect to (b) and (a)
    (`formula7`).
  - **α and β are inverse.** By the product theorem of §14: the matrix of
    `id ∘ id` is the product of the matrices, and the matrix of `id` in one
    basis is `1_n` (`alpha-beta`, `beta-alpha`).
- **§15.4 Theorem 1.** Godement's proof: β is the matrix of `u⁻¹ ∘ v`,
  and v is bijective iff `u⁻¹ ∘ v` is.
  - **The same proof.** `NewBasis` follows it, with `u⁻¹` the coordinate
    map `x ↦ (ξ_i(x))` (`matrix`).
  - **What the formal proof writes out.** Both directions of "v bijective
    iff `u⁻¹ ∘ v` bijective" are given as explicit inverse pairs
    (`Forward.h-equiv`, `Backward.v-equiv`).
- **§15.5 Theorem 2.** Godement goes through the "prototype" modules K^q
  and K^p and the maps `u′, u″, v′, v″`.
  - **The formal proof.** It writes `f = id_M ∘ f ∘ id_L` and applies the
    product theorem twice (`step1`, `theorem2`). No K^n appears.
  - **The Corollary.** It is Theorem 2 with the two bases exchanged
    (`Similar.corollary`). The transition matrix from (a″) to (a′) is
    `U⁻¹` by definition.
- **§16 Theorem 1.** As Godement: θ is bijective by §12 Theorem 3
  (`psi`, `theta-psi`, `psi-theta`), and linear (`theta-linear`). The dual
  basis is the image of the canonical basis under θ⁻¹ (`psi-e`,
  `dual-basis`), by §12 Corollary 1 to Theorem 3 (`Coordinates.equiv-basis`).
  - **"The u_i are just the coordinate functions."** This is now the
    definition (`u`).
  - **Coordinates of f.** Godement's remark that the coordinates of f in
    the basis (u_i) are the f(a_i) is `coord-u`.
- **§16 Theorem 2.**
  - **Godement's proof.** He shows that the `j(a_i)` form the basis dual
    to (u_i) and then concludes, silently, by §12 Corollary 1 to
    Theorem 3: a linear map that sends a basis to a basis is bijective.
  - **The formal proof.** The first fact is `j-a`. The proof itself gives
    the inverse, `w ↦ Σ_i w(u_i) a_i` (`pre`, `j-pre`, `theorem2`).
  - **Why the direct route.** Using the §12 corollary would require E**
    as a `Module[K]` (section 2).
- **§16.4, linearity of the transpose.**
  - **Godement's proof.** §14 Theorem 1 for additivity, and the
    homotheties h_λ for homogeneity.
  - **The formal proof.** Both are pointwise, by `lin-eq`: the value at
    x of either side is `w(f(x))s + v(f(x))t`, by definition.
  - **Theorem 2 a).** Godement's `u ∘ (f + g) = u ∘ f + u ∘ g` is §14
    Theorem 1, used as such (`Distrib.left`).
- **§17.2.** The injection `u_i` puts x in place i and 0 elsewhere. With
  dependent components this needs a transport along `j = i`
  (`Product.inj-at`). `pr_i(u_i x) = x` uses that Fin p is a set
  (`pr-inj`).
- **§17.4 Corollary, (DS 1) → (DS 2).**
  - **Godement.** "Take v(x) to be the projection of x on M parallel
    to N."
  - **Why there is a step here.** "L = M + N" says that each x has some
    decomposition `x = m + n`. To get a function, the decomposition must
    be unique.
  - **The uniqueness proof.** Two decompositions differ by an element of
    M ∩ N = 0 (`ind`, via Theorem 1). So the type of decompositions of x
    is a proposition (`decomp-prop`), and the decomposition can be taken
    out of the truncation (`proj`).
  - **Linearity of v.** By the same uniqueness (`comb-pair`, `v-linear`).
    Godement argues linearity only for p summands in general, from
    `v_i = j_i ∘ pr_i ∘ f⁻¹`.

## 4. Not formalised

- **§15.3, the examples.**
  - GL(1, K) = K*.
  - For K commutative, A ∈ GL(2, K) iff `ad − bc` is a unit. This
    includes `det(AB) = det(A)det(B)` for 2×2 matrices, which Godement
    asks the reader to check by expanding. It is better obtained from
    the general determinant, which Godement builds in §21–§24
    (multilinear and alternating maps, determinants). Unit already has
    the exterior-algebra proof of `det(AB) = det A · det B`
    (unit/sag/exterior, Determinant.seg).
  - The descriptions of GL(2, K) for a field and of GL(2, Z).
- **Remarks.**
  - §15 Remark 1: subrings, and invertibility over Z vs Q.
  - §15 Remark 3: the converse of Theorem 2.
  - §15 Remark 4: the index proof of Theorem 2.
  - §16 Remarks 1–3 and 5.
  - §17 Remarks 1–3.
  - §17 Examples 1 (geometry) and 2 (pZ has no complement in Z).
- **The definition of similar matrices.** It appears only inside the
  Corollary.
- **GL(M) as a group.** The theorem is that the automorphisms are exactly
  the units of End(M). The group structure is that of the units of a ring
  (§8 Remark 1), which is not restated here.
- **§17.4, the discussion before Theorem 2.**
  - **What it shows.** A decomposition `L = M_1 ⊕ … ⊕ M_p` gives
    projections `v_i` with `v_j ∘ v_i = δ_ij v_i` and `Σ v_i = 1`.
  - **What is done.** Only p = 2, inside the Corollary.
- **The exercises.**

## 5. Proof by proof

**§15.**
- **The text before Remark 1.** In the display of `η_i = α_i1 ξ_1 + ⋯`,
  the range is printed `(1 ⩽ j ⩽ n)`; it should be i.
- **Remark 2.** "The coordinate ξ of x is replaced by a⁻¹ξ" should read
  α⁻¹ξ. (The letters a and α may have been confused in transcription.)
- **Theorem 1.**
  - **The cited fact.** Godement uses "an endomorphism of K^n is
    bijective iff its matrix belongs to GL(n, K)" from section 2.
  - **What the formal proof adds.** Two transports: the matrix of
    `u⁻¹ ∘ v` is β (`matrix`), and bijectivity of v is equivalent to
    bijectivity of `u⁻¹ ∘ v`, both ways.
- **Remark 4.**
  - **A misprint.** The index ranges of A″ are printed
    `(α″_ji) 1⩽j⩽p, 1⩽l⩽q`; this should be `(α″_jl)`.
  - **A silent step.** "Since the vectors b′_i are linearly independent,
    their coefficients on either side must be equal": this is the
    uniqueness of coordinates, as in §14.

**§16.**
- **Theorem 1, the proof.** The display
  `(f(a_1), …, f(a_n)) + (g(a_1) + ⋯ + g(a_n))` should have
  `(g(a_1), …, g(a_n))`. "To compare the proof" means "to complete".
- **Numbering of the transpose theorem.** It is printed "Theorem 2".
  Remark 3 calls it "Theorem 3", and the next theorem is Theorem 4, so
  Theorem 3 is meant. (There is already a Theorem 2, on the bidual.)
- **The proof of b).** It ends "and therefore ᵗh = ᵗf + ᵗg", copied
  from a); it should be `ᵗh = ᵗf ∘ ᵗg`.
- **Section 5.** "The basis of L* dual to the basis (a_1, …, a_p)"
  should read (a_1, …, a_q).
- **The matrix of ᵗf.** It is computed through the coordinate functions:
  `u_j(x) = ξ_j`, `v_i(f(x)) = η_i`. The formal proof (`matrix-transpose`)
  needs only `coord-u`: the coordinates of `v_i ∘ f` in the basis (u_j)
  are `v_i(f(a_j)) = α_ij`.
- **Theorem 4 c).** See section 2.

**§17.**
- **Section 1.**
  - **The sum of p submodules.** "P contains M_i (put x_j = 0 whenever
    j ≠ i)": the family with x in place i and 0 elsewhere. Formally it is
    `x_j = δ_ji x`, and its membership in M_j is a case distinction on
    `j = i` (`single-mem`).
  - **The smallest submodule.** That P is contained in every submodule
    containing the M_i uses closure under finite sums (`Sub.sum-in`).
- **Section 3, the definition.** Independence is defined by injectivity
  of `f(x_1, …, x_p) = x_1 + ⋯ + x_p`. The equivalence with the kernel
  form is §7 Theorem 8 (`Map.injective-independent`,
  `independent-injective`).
- **Theorem 1.** Stated for two submodules. The formal statement uses
  the binary form `x + y = 0 ⇒ x = y = 0` (`Indep2`), not the family over
  Fin 2. The proof is Godement's: `x = −y ∈ M ∩ N`.
- **Theorem 2.**
  - **The hypotheses.** Godement states them as equalities of
    endomorphisms; the formal hypotheses are their values at each x.
  - **"There exist y_i ∈ L such that x_i = v_i(y_i)".** This is mere
    existence. The conclusion `x_i = 0` is a proposition, so the
    truncation can be eliminated (`fix`, `kill`).
- **(DS 3) → (DS 1).** As Godement.
  - **One more step.** `q(x − q(x)) = q(x) − q(q(x))` uses additivity
    and `q(−y) = −q(y)` of q, as a map into the module M
    (`QO.add`, `QO.at-neg`).

## 6. Where the formal proof is longer than the mathematics

**Bookkeeping that the text does not have:**
- **The ring K° in matrix statements.** Section 1.
- **The two sums.** The sum over K and the sum over K° are defined by
  the same recursion but are different constants. `sum-op` equates them,
  and `delta-op-at` equates the two Kronecker symbols. Each use costs one
  line.
- **Equivalences as explicit inverse pairs.** Theorem 1 of §15 and
  Theorem 2 of §16 give the inverse and the two identities each time.
  Godement says "bijective".

**Where the formal proof is the same length:**
- The transpose laws, Theorem 4.
- The direct sums.

**Where it is shorter:**
- Theorem 2 of §15, because the transition matrices are matrices of
  identity maps.
