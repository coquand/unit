# Correspondence with the note

The note is [`doc/free-colimit.pdf`](../../doc/free-colimit.pdf)
(source [`doc/free-colimit.tex`](../../doc/free-colimit.tex)). Every
numbered result of the note is checked in this directory. The table gives,
for each one, the file and the declarations that state it. The proofs
follow the printed proofs: the same constructions, induction variables and
case distinctions.

The development assumes univalence and replacement (images and their
surjectivity), as everywhere in `sag/`. Function extensionality,
propositional truncation and set quotients are derived from them. There are
no new axioms and no higher inductive types.

Check (from the root of the repository): `./segc sag/freegroup all`
(36 modules, 1260 declarations, 0 failed, about 0.2 s).

## §2 Finite stages

| Note | File | Declarations |
|---|---|---|
| codes 0, 1, + and `El(c)` | `Codes` | `FT`, `El` |
| decidable equality on `El(c)` | `Codes` | `eqEl`, `eqEl-sound`, `disc` |
| `El(c)` inhabited or empty | `Codes` | `point` |
| a decidable predicate has a witness or none | `Codes` | `decide` |
| discrete types | `Decisions` | `Discrete` |

## §3 The free group on a discrete type

| Note | File | Declarations |
|---|---|---|
| reduced words, `act`, `ev` | `Words` | `Free.red`, `Free.act`, `Free.ev` |
| Lemma 3.1 (C), (K) | `Words` | `act-cancel`, `ev-act` |
| Lemma 3.1 (A), (N), (I) | `Words` | `ev-ev`, `ev-id`, `ev-rinv-l`, `ev-rinv-r` |
| Proposition 3.2 (group, generators distinct) | `Words` | `assoc`, `unitl`, `unitr`, `invl`, `invr`, `gen-inj` |
| groups | `Group` | `Grp`, `HomL` |
| Proposition 3.3 (universal property) | `Universal` | `UP.lift`, `UP.lift-mul`, `UP.lift-gen`, `UP.Unique.unique` |
| Proposition 3.4 (functoriality) | `Functor` | `Map.fmap`, `fmap-mul`, `Comp.fmap-comp`, `Ident.fmap-id`, `Ext.fmap-ext` |
| Proposition 3.4 (support: an occurrence of `b` in `s_*u` comes from an `a` occurring in `u` with `s(a)=b`) | `Functor` | `Origin`, `occ-origin` |
| Proposition 3.4 (`Φ_f ∘ s_* = Φ_{f∘s}`) | `Universal` | `Natural.lift-fmap` |

## §4 The free abelian group on a finite type

| Note | File | Declarations |
|---|---|---|
| Lemma 4.1 (finite sums) | `FinSum` | `Sums.sum-add`, `Sums.sum-swap`, `Sums.delta` |
| Lemma 4.2 (integer multiples) | `Multiples` | `Mult.mult-add`, `Mult.mult-sum`, `Mult.FromZ.is-mult` |
| Proposition 4.3 (`Z^c`, push, support) | `AbelianInstance` | `Zc`, `push`, `push-comp`, `push-id`, `gen-inj`, `support` |
| Proposition 4.4 (universal property) | `AbelianInstance` | `lift`, `lift-mul`, `lift-gen`, `lift-push`, `uniq` |

## §5 The colimit

| Note | File | Declarations |
|---|---|---|
| the list of properties of the finite stages | `Interface` | record `FinFree` |
| the two instances | `FreeInstance`, `AbelianInstance` | `free`, `abelian` |
| stages and maps of stages | `Stages` | `Stage`, `Over`, `splus` |
| Lemma 5.1 (coequaliser) | `Stages` | `Merge.coequalise` |
| Lemma 5.2 (links form an equivalence relation) | `Colimit` | `rel-refl`, `rel-sym`, `rel-trans` |
| the quotient `F(X)` | `Colimit` | `Q`, `F` |
| Theorem 5.3 (`F(X)` is a group) | `FreeGroup` | `mul`, `inv`, `one`, `assoc`, `unitl`, `unitr`, `invl`, `invr`, `FX`, `eta` |
| Theorem 5.4 (universal property) | `Lift` | `lift`, `lift-mul`, `lift-eta`, `Unique.unique` |

## §6 Injectivity

| Note | File | Declarations |
|---|---|---|
| Theorem 6.1 (`η` injective for a set) | `Injective` | `eta-inj` |

## §7 Size

| Note | File | Declarations |
|---|---|---|
| Lemma 7.1 (one identification `r`) | `Identification` | `Ident.RLink`, `eq-of`, `of-eq` |
| Lemma 7.2 (being small is a proposition) | `SmallProp` (link to `sag/replacement`) | `SmallProp.prop` |
| Theorem 7.3 (fibre formula, for any set `E`) | `Small` | `FibreFormula.formula` |
| Theorem 7.3 (local smallness, small fibres) | `Small` | `Size.small-eq`, `Size.small-fib`, `Size.locally-small`, `Size.small-fibres` |

## §8 The free abelian group

| Note | File | Declarations |
|---|---|---|
| Theorem 8.1 (`A(X)` is abelian, with its universal property) | `Abelian`, `Theorems` | `AbelianFree.comm`, `ab-lift-*` |
| Theorem 8.1 (equality by a map `r` with equal fibre sums) | `AbelianEquality` | `AbEq.ALink`, `eq-of-alink`, `alink-of-eq` |
| Corollary 8.2 (equality by a partition) | `AbelianEquality` | `PLink`, `eq-of-plink`, `plink-of-eq` |
| Corollary 8.3 (a finite disjunction) | `AbelianEquality`, `Codes` | `Cand`, `eq-of-cand`, `cand-of-eq`; `fn`, `dec`, `enc`, `all` |
| Example 1 | `AbelianExamples` | `ex1-fwd` (the class of `X_2` contains `X_1` or `Y_1`: `From1.x2-class`), `ex1-back` |
| Example 2 | `AbelianExamples` | `ex2-fwd` (the class of `X_1` contains `X_0` or `X_2`: `From2.x1-class`), `ex2-back` |
| Example 3 | `AbelianExamples` | `ex3` (the augmentation) |

## Files from other directories

Thirteen files of this directory are symbolic links, so that every
development uses the same copy of a library file. GitHub does not follow
these links: clicking one shows only its target path. The real files are
here:

| File | What it provides |
|---|---|
| [`Base`](../../core/Base.seg) | the small data types (empty, unit, Booleans, sums, natural numbers) |
| [`Prelude`](../../core/Prelude.seg), [`Paths`](../../core/Paths.seg) | identity types, Σ-types, h-levels, Hedberg's theorem, equivalences; path lemmas |
| [`Axioms`](../../core/Axioms.seg) | function extensionality and univalence, as types (the parameters of `All.seg`) |
| [`FunExtUA`](../../core/FunExtUA.seg) | function extensionality from univalence |
| [`Replacement`](../replacement/Replacement.seg) | the replacement parameters: small images and their surjectivity |
| [`Truncation`](../replacement/Truncation.seg) | propositional truncation, derived from replacement |
| [`SmallProp`](../replacement/SmallProp.seg) | Lemma 7.2: being small is a proposition |
| [`Quotient`](../projective/Quotient.seg) | effective set quotients, derived from replacement and univalence |
| [`Integers`](../stoneseq/Integers.seg), [`NatArith`](../stoneseq/NatArith.seg) | the integers as an abelian group; arithmetic on the natural numbers |
| [`Logic`](../stoneseq/Logic.seg) | decidability and logical equivalence |
| [`Torsor`](../stoneseq/Torsor.seg) | abelian groups (`Ab`, `AbL`), used for ℤ and the targets of `A(X)` |

## Final statements

[`Theorems.seg`](Theorems.seg) states the results with explicit types, for
groups and for abelian groups:

- `free-group`, `free-lift-mul`, `free-lift-eta`, `free-lift-unique`
  (Theorem 5.4), `free-eta-inj` (Theorem 6.1), `free-fibre`,
  `free-locally-small`, `free-small-fibres` (Theorem 7.3);
- the same with prefix `ab-`, and `ab-comm`;
- `ab-eq-identification`, `ab-eq-partition`, `ab-eq-finite`
  (Theorem 8.1, Corollaries 8.2 and 8.3);
- `ab-example1`, `ab-example2`, `ab-example3`.

Uniqueness in the universal properties is stated pointwise: a
homomorphism that agrees with `f` on the generators agrees with `lift` at
every element.
