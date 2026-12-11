# Godement §13–§14 in Unit: where the formal text and the informal text differ

Files: `HomGroups.seg` (§13.1, §14.1), `MatrixProducts.seg` (§13.2,
§14.2–4). Both are in the Theory segment: no new axioms (parameters `univ`,
`images`, `surjections`). Every numbered theorem and corollary of §13–§14
is checked, together with Examples 3 and 4 and the first part of Exercise
8. Section 4 lists what was not formalised.

## 1. Left and right modules now change the statements

In §12 the switch to right modules changed only how the equations (6)
are written. In §14 it changes the theorems.

- **Theorem 2.** For Godement's right modules, `f(a_j) = Σ_i b_i α_ij`,
  and the matrix of `f ∘ g` is `AB`. For left modules,
  `f(a_j) = Σ_i α_ij b_i`, and the same computation gives
  `γ_ik = Σ_j β_jk α_ij` (`ProductMatrix.mat-comp`). This is the product
  `AB` computed in the opposite ring `K°` (`opmul`). It is also the
  transpose of `BᵗAᵗ`, by definition (`opmul-transpose`). The two products
  agree when `K` is commutative (`opmul-comm`, `mat-comp-comm`).
- **"M_n(K) is clearly isomorphic to the ring of endomorphisms of the
  right K-module K^n."** For the left module `K^n`, the bijection
  `f ↦ (f(e_j)_i)` of §12 Remark 1 sends `id` to `1_n` and `+` to `+`, and
  it sends `∘` to `opmul` (`EndKn.to-comp`). So End(K^n) is `M_n(K°)`.
  Composing with the transpose gives End(K^n) = `M_n(K)^op`:
  `tau (f ∘ g) = tau g · tau f` (`tau-comp`). `tau-one` uses that δ is
  symmetric, `δ_ij = δ_ji` (`Delta-sym`), which the text never needs. For
  `K` commutative, `to` itself is multiplicative (`to-comp-comm`).
- **Where the switch happens.** §13.1 is about left modules ("say left
  K-modules"). §13.2 begins "Now suppose that L and M are finitely
  generated free right K-modules" without comment, and the rest of §13–§14
  uses right modules. Theorem 2 of §13 (the matrix of `f + g` is `A + B`)
  holds for both, because it uses only additivity.

## 2. Equality of linear maps replaces "Hom(L, M) is a subgroup"

Godement proves that Hom(L, M) is a group by showing that it is a subgroup
of the group of all maps `L → M`. In Unit a linear map is a pair: a map
and a proof of linearity. Two linear maps are equal when they agree at
every point (`lin-eq`), by function extensionality and because linearity
is a proposition. With `lin-eq`, every law of Hom(L, M) is the law of `M`
at each point. The ring End(L) (§14 Corollary) is built the same way.
There, associativity of composition and the unit laws hold pointwise by
definition.

## 3. Different routes

- **Associativity and distributivity of matrix products (§14.3).**
  Godement interprets `A`, `B`, `C` as linear maps between the `K^n`,
  applies Theorem 2, and uses associativity of composition. The step that
  a matrix determines its map is left implicit. Unit computes with sums
  instead (`mmul-assoc`): `Σ_k (Σ_j a_ij b_jk) c_km = Σ_j a_ij (Σ_k b_jk c_km)`,
  by the right distributive law for finite sums (`sum-mul-r`), associativity
  in `K`, `sum-swap`, and `sum-smul`. Godement's route would prove
  associativity of `opmul`, which is the product of `K°`. Associativity of
  `mmul` would then need the transpose, or right modules.
- **Unit matrix (Example 3).** Godement proves `1_n X = X` with the
  identity map and Theorem 2. Unit uses `sum-single`. That the matrix of
  the identity is `1_n` holds by definition (`to-one`).
- **Non-commutativity.** Godement takes `n = 2` and the matrices
  `(x 0; 0 1)` and `(1 y; 0 1)`, and says it "has no chance at all of
  happening if K has more than one element". Unit proves it for every `n`
  with two distinct indices `s`, `t`, from the product rule for matrix
  units: `E_ab E_bd = E_ad` (`unit-mul-eq`) and `E_ab E_cd = 0` for
  `b ≠ c` (`unit-mul-ne`). Then `E_st = E_st E_tt = E_tt E_st = 0`, so
  its `(s, t)` entry gives `1 = 0` (`Square.not-commutative`, a
  four-step chain). This is Godement's footnote "unless K = {0}".
- **Example 4.** The formulas `XY = (x_i y_ij)` and `YX = (y_ij x_j)` are
  `sum-single`. For "y_ij = 0 whenever i ≠ j", the integral-domain property
  gives a mere disjunction `x_i − x_j = 0` or `y_ij = 0`. It can be
  eliminated because the goal `y_ij = 0` is a proposition. The first case
  contradicts the distinctness of the `x_i` (`Commuting.diagonal`).

## 4. Not formalised

- §14.4 ("y = Ax") is the equations (6) of §12 (`Matrix.Of.equations`).
  For left modules it reads `η_i = Σ_j ξ_j α_ij`; see section 1.
- The converse in Example 4 (two diagonal matrices over a commutative
  ring commute).
- Example 2 (rotations; there is no ℝ in the library).
- Exercises 1–7 and 9–19, and the second part of Exercise 8, which needs
  characteristic 0. Exercise 7 (Cayley–Hamilton for 2 × 2 matrices) and
  Exercise 4 (`M_2(K)` inside `M_4(K)`) are direct calculations. Exercises
  13, 14 and 19 need quotient modules, which are not built.
- The scalar multiplications `Aλ` and `λA` at the end of §13 are only
  the module structure of `(K^q)^p` (`Mat-module`), and `mat-smul` for
  `K` commutative.

## 5. Proof by proof

- **§13 Theorem 1, second part (gap).** "if f, g are homomorphisms then
  so is f − g, by the first part of the theorem". The first part covers
  only `f + g`; `f − g = f + (−g)` also needs `−g` linear, which is not
  shown. Unit proves negation separately (`hneg`: `−(u + v) = −u + −v`
  and `λ(−u) = −(λu)`).
- **§13 Theorem 1, first part.** Unit follows Godement's single
  computation `h(λx + μy) = (λf(x) + μf(y)) + (λg(x) + μg(y)) =
  λh(x) + μh(y)` (`hadd`). The regrouping he leaves silent is `swap-mid`.
  The same holds for `λf` when `K` is commutative (`hsmul`), where the
  silent step is `λ(αu) = α(λu)`.
- **§13 Theorem 2.** "Consequently the entries of C are given by (1)"
  reads the coefficients off `h(a_j) = Σ b_i(α_ij + β_ij)`, which is
  uniqueness of coordinates (independence of the `b_i`). Unit uses that
  `coord_i` is additive.
- **§14 Theorem 1.** "Similarly for the second assertion" hides an
  asymmetry: `h ∘ (f + g) = h ∘ f + h ∘ g` needs `h` additive, while
  `(g + h) ∘ f = g ∘ f + h ∘ f` holds by definition (`refl` at each point).
- **§14 Theorem 2.** Godement substitutes the coordinates of `g(x)` into
  those of `f(g(x))`, expands, regroups, and compares coefficients of
  `ξ_k`. The comparison is again uniqueness of coordinates (take
  `x = a_k`), and the regrouping is distributivity plus `sum-swap`. Unit
  applies equations (6) of `f` directly at `x = g(a_k)`. By definition the
  coordinates of `g(a_k)` are the column `β_·k`, so no expansion and no
  comparison are needed (`mat-comp` is one line).
- **Example 3 (wrong reference).** "Theorem 1 shows that 1_n.X is the
  matrix … of j ∘ f" should cite Theorem 2. The argument also needs a map
  `f` with matrix `X` (§12, `From`) and that the identity has matrix `1_n`.
- **§14.3, distributivity (incomplete reference).** "applying Theorem 1":
  besides §14 Theorem 1 this uses §13 Theorem 2 (matrix of a sum), §14
  Theorem 2, and that a matrix determines its map. Unit proves the laws
  directly with `sum-add`.
- **§14.3, associativity.** See section 3. Godement's route needs every
  matrix to be the matrix of some map, and the matrix to determine the
  map. Both are implicit.
- **Non-commutativity.** "we should therefore have xy = y for all x, y"
  is correct; Unit uses matrix units instead (section 3).
- **Example 4.** "(x_i − x_j) y_ij = 0 … therefore y_ij = 0": as in Unit,
  through the integral-domain disjunction (section 3).

## 6. Where the formal proof is longer than the mathematics

- **Not mathematical:**
  - Left modules: `opmul`, the transpose in `tau`, `Delta-sym`. With
    right modules these would match Godement's statements.
  - Checker syntax: a case split must be its own definition, so Example
    4's two-line argument is the module `Commuting` with four
    declarations. `sum-ext` needs its two functions written out when
    they cannot be inferred.
  - Redundant fields of `Groups.Group` (`unitl`/`invl` besides
    `unitr`/`invr`).
- **Not extra complexity:** linear maps are pairs, but linearity is a
  proposition, so `Lin` is a subtype of the maps and `lin-eq` (equal when
  equal at every point) is the formal form of Godement's "Hom(L, M) ⊂ E".
  The only cost is that pointwise-definitional equalities, such as
  associativity in `End`, are not `refl` on pairs: they go through one
  `lin-eq`, because the checker has no definitional proof irrelevance.
- **Fixed (were badly written):** non-commutativity used to compute the
  entries of `E_st E_tt` and `E_tt E_st` directly (two chains of 7 and 5
  steps). It now uses the product rule for matrix units, as a
  mathematician would. `hadd` and `hsmul` used to check additivity and
  homogeneity separately and combine them; they now follow Godement's
  single computation.
