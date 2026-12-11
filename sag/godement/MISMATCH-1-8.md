# Godement §1–§8 in Unit: where the formal text and the informal text differ

The representation choices (τ, subsets, cardinals, finiteness, `Z`, the
segments `Classical` and `Ch`) are in `DESIGN.md`. This note compares the
proofs. Line numbers `l.` refer to the text of `godement.pdf` extracted with
`pdftotext -layout`.

## 1. Errors and gaps in the text

**Wrong statements or arguments**
- **§2 Theorem 1** (l.2455–2459). "Put Y′ = f(Y)" should be `f(X)`. The proof
  then extends `g′ : Y′ → Z` to `Y` "as we have seen in section 5"; that
  remark (l.2354) needs the target `Z` to be non-empty. The theorem is false
  for `X = Z = ∅ ≠ Y`: b) holds vacuously and there is no map `Y → ∅`.
  `ClassicalSets.Factor` takes a point `z0 : Z`.
- **§5 Theorem 9** (l.4557–4580). In the induction step `X` has `p + 1`
  elements and `X′ = X − {a}` has `p`, so the inductive hypothesis gives
  `(q−1)!/((q−1)−p)!` injections over each `b`. The text writes
  `(q−1)!/[(q−1)−(p−1)]!`, the count for `p − 1` elements, and so reaches
  `q!/(q−p)!` for a set of `p + 1` elements, where the theorem says
  `q!/(q−p−1)!`. The step mixes the indices; the theorem is true. The formal induction
  (`Injections.IH`) is over `p` for all `Y`, `q` at once, and proves that
  `Y − {b}` has `q − 1` elements (`count-eq`); the text uses this silently.
- **§8 Theorem 2** (l.7442–7452). "Every finite integral domain is a field",
  where a field is a *commutative* division ring (l.7262–7264). The proof
  gives only a right inverse `ax = 1` and never commutativity; Remark 3
  (l.7454) then says that "every finite division ring is a field" is far
  beyond the book. The proof shows "division ring". `Rings.finite-domain`
  concludes `DivisionRing` and gets the left inverse as well
  (`left-right` of §6).
- **§8, footnote** (l.7294): a field "is also required to satisfy 1 ≠ 0".
  With this convention Theorem 2 fails for the zero ring, which is a finite
  integral domain by his definition. The formal `DivisionRing` has no
  `1 ≠ 0`, and Theorem 2 holds without exception.
- **§2 Theorem 5** (l.2655): "an immediate consequence of Theorems 3 and 4".
  Theorem 3 assumes `X`, `Y` non-empty (l.2549); Theorem 5 does not, so the
  case `X = ∅` is not covered. `Maps.Bijection` needs no such case: the
  inverse is defined by unique choice on fibres.
- **§3 Theorem 8** (l.3194). The argument proves `X − ⋂ Aᵢ = ⋃ (X − Aᵢ)`,
  the *second* formula, then says "This establishes the first formula. The
  second follows from it". The labels are swapped. The step "not ∀ ⇒ ∃
  not" is classical; `Families.compl-union` proves the other formula
  directly and constructively.
- **§7 Theorem 7** (l.6448). The text has "there exist x, y ∈ G" but means
  `G′`, as the next line ("Since x y⁻¹ ∈ G′") shows. The proof also never
  shows that `f(G′)` is non-empty, which the definition of subgroup
  requires; `Homs.image-sub` supplies `e = f(e)`.
- **§7 Theorem 5** (l.6219). The kernel of `q ↦ x^q` "is of the form sZ
  where s is a well-determined positive integer". Example 8 gives `s ≥ 0`
  ("positif" in the French original means ≥ 0); `s = 0` is excluded because
  `G` is finite and `Z` is not, which is not said. `Order` gets `s > 0` from
  the pigeonhole principle.
- **§8, Z/pZ prime** (l.7438). "if p divides a product xy, then it divides x
  or y" is Euclid's lemma, which has not been proved; it follows from Bézout
  (§7 Example 8), and the text does not say so. `Prime` avoids
  divisibility: `p = ab` gives `θ(a)θ(b) = 0` in a domain.

**Misprints and references**
- §2 Th 3, direct proof (l.2575): `y = f(X)` for `y = f(x)`.
- §2 Th 6 (l.2731): "Theorems 4 and 5, applied to f⁻¹": Theorems 3 and 4,
  or Theorem 5 alone, are the ones that apply.
- §4 Example 12 (l.3718): the addition table mod 5 has row 2 as
  `2 3 4 1 0` for `2 3 4 0 1`.
- §5.2 (l.3969): "x ∈ X and y ∈ X imply x ∈ y" for `x = y`.
- §8.3 (l.7368): "Example 14 of the same chapter": §4 has Examples 1–12; the
  laws are Example 12.
- §8 Example 3 (l.7192): `f(g + h) = fg + fg` for `fg + fh`.
- Two "Theorem 6" in §5 and two "Remark 4" in §8.

**Redundant hypotheses** (the formal statements drop them)
- §2 Th 3: `Y` non-empty (follows from `X` non-empty); `Retraction` takes only
  `x0 : X`.
- §3 Th 5, 7, 8: the family non-empty. Only Th 6 (image of an intersection
  under an injection) needs it.
- §5 Th 7: `f` surjective (fibres with `p ≥ 1` elements force it; `p = 0`
  forces `X = ∅`); `FinCount.Uniform` does not assume it.

## 2. Steps that are silent in the text

- **Unique choice.** "We have only to choose x such that y = f(x)" (§2 Th 1,
  l.2444), §2 Th 5 and §4 Th 1 define a map from a mere existence. In Unit
  this is the elimination of a truncation into a proposition (the fibre or
  the candidate is a proposition), which needs the target to be a set.
- **Excluded middle.** In the classical results, it is hidden in "define
  g(y) arbitrarily for y not in f(X)" (§2 Th 3), "X − X′ is not empty" from
  `X′ ≠ X` (§5 Th 3), the least element of any `F ⊂ N` (§5 Remark 2), and
  "choose the smallest positive integer in I" (§7 Example 8, twice: whether
  `I` has a positive element, and which is least). The last is unavoidable:
  `{x | x = 0 or P}` is a subgroup of `Z`, and writing it as `nZ` decides `P`.
- **Choice where none is needed.** §5 Th 4 (injective ⇔ surjective for a
  finite set) and §5 Th 5 use the axiom of choice and Zermelo; Unit uses
  finite choice (Th 4) and excluded middle only (Th 5). §2 Th 5 goes through
  Th 3 and Th 4, which use τ; Unit's inverse needs no choice.
- **Finite choice.** §5 Th 7 "for each y ∈ Y, choose a bijection u_y" is
  finite choice, by induction on the number of elements (`sigma-fin`).
- **Inductions behind "and so on".** General associativity (§6, stated
  without proof: `prod-append`); `(y₁…y_q)⁻¹ = y_q⁻¹…y₁⁻¹` from the
  two-factor theorem (§7 Th 2: `prod-inv`); "the w_j are transpositions"
  and "u(n) = n" in §7 Th 3 (`lift-adj`, `to-top`); `n·x ∈ I` (§7 Example 8).
- **Quotients.** Operations on `Z/nZ` and `K/I` must be shown well defined,
  including negation, which the text only shows exists (§8.3); every law is
  proved on representatives by induction on the quotient into a set.
- **Decidability.** δ, removing a point (`Y − {b}`), and the least period in
  §7 Th 5 need decidable equality: `Fin n` has it, and a finite set has it.
- **Levels.** §7 defines the subgroup generated by `B` as the intersection
  of all subgroups containing `B`, which quantifies over `𝒫(G)`. In Unit
  this is one level up; Theorem 2 (words in `B`) brings it back down.

## 3. Different routes

- §2 Th 2 (associativity of composition) and §3 Th 7 (inverse images) hold
  by definition (`refl`).
- §5 Th 3: Unit proves "finite (≃ Fin n) ⇔ Dedekind-finite" (pigeonhole one
  way; choice and Hilbert's hotel the other). Godement's a) ⇔ b) via
  Cantor–Bernstein is not formalised.
- §5 Th 6: Godement derives induction from least elements; in Unit induction
  is the eliminator and least elements follow.
- §5 Th 10: Unit counts subsets as characteristic maps `Fin n → Bool` with
  Pascal's rule, avoiding the division by `p!`. Godement's version needs `P`
  finite and cancellation of products, neither of which he proves.
- §5 Th 1: comparability via Bourbaki–Witt (Godement gives no proof);
  Cantor–Bernstein in the form of Escardó.
- §7 Th 5: pigeonhole, least period, `{x⁰, …, x^(r−1)}`, Lagrange, all with
  natural powers. This is constructive; Godement's route through Example 8
  is classical.
- §8 Th 1: `p = ab ⇒ θ(a)θ(b) = 0`, without divisibility. §8 Th 3: `binom`
  by Pascal's rule, so no factorials; base case `n = 0`.

## 4. Where the formal proof is longer than the mathematics

- Not mathematical: the double quotient `Z/nZ` (with `Z = N × N/∼`); Fin/Nat
  conversions (`Order.closed`, `Prime.zero-a`); missing local definitions
  (repeated terms in `SubgroupsZ.cases`, `Permutations.prod-w`).
- Rewritten after this note (2026-12-09):
  - `Sets.one-element` is now Godement's "choose x": the truncation is
    eliminated into `X` itself, which is a proposition (`contr-of-prop`).
  - `Subsets.theorem10` is a two-line count per case, using the lemmas
    `step-card` (a subset of `Fin (n+1)` leaves out the last point or
    contains it) and `t-card-zero`, `t-card-suc`, instead of composing
    equivalences inline.
  - `Binomial.step`: three steps of reassociation are one lemma,
    `left-comm` (a + (b + c) = b + (a + c)).
  - Repeated terms are bound once: `SubgroupsZ.pos-case`, `Order.rest`,
    `Permutations.lw`.
  - Redundant hypotheses are removed: `isSet Y` in
    `Families.image-inter-injective` (unused), and `isSet I` in
    `FinCount.Uniform` (a finite set is a set).
  - The unused `Quotient.Descend` (a duplicate of `Maps.Factor`) is
    removed.

## 5. Not formalised

§1 Th 5 converse and the characterisation of `∅`; §2.4 elementary facts;
binary `∪`, `∩` (§3.1); the second inclusion of §3 Th 8 in `Classical`; §4
Th 2 converse and Th 3 uniqueness as a statement; §5 Th 2, Remarks 3, 5, 7
(`x < 2^x` as a statement on `Card`), 8; "N is infinite"; cancellation for
finite cardinals; the closed forms `q!/(q−p)!` and `n!/(p!(n−p)!)`; §5.8
uniqueness statements and the order on `Z`; integer powers in groups (§7
Example 9) and Remarks 1, 2; Examples 12, 16; uniqueness of `n` and
Bézout in Example 8; finite products of groups; §7.11 (operations);
quotient groups; §7 Th 10 (cyclic groups); §8 subrings, units, subfields,
symmetry of binomials, §8.5, composition of ring homomorphisms.

## 6. Corrections to the formal text made with this note

- `SubgroupsZ` was labelled §7 Theorem 10; it is §7 Example 8 (Theorem 10
  is the classification of cyclic groups, which uses it).
- `DESIGN.md` said a field is "discrete"; the code uses Godement's form
  (`x ≠ 0 ⇒ x invertible`), with decidable equality added where a proof
  needs it.
- A stale comment in `Rings` (Example 9, not formalised) and an
  overclaiming one in `Integers` ("every integer is n or −n") were removed
  or corrected.
