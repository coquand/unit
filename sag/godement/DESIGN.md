# Godement, *Algebra*, in Unit

Source: `godement.pdf` (R. Godement, *Algebra*, the English translation of
*Cours d'algèbre*). Goal: the mathematical results of §1–§8 (worker A),
§10–§20 (worker B) and §21–§28 (worker C), each with the assumptions it
actually needs. §0 (logic, the Hilbert operation τ) and §9 (complex
numbers) are not formalised.

## Segments

`All.seg` has one theory segment with three nested segments:

| segment | parameters | contents |
|---|---|---|
| `Theory` | univalence, replacement (`images`, `surjections`); `fe`, `propUA` derived | everything constructive |
| `Theory.Classical` | `lem : [l] (P : U l) -> isProp P -> Dec P` | the results that need excluded middle |
| `Theory.Classical.DC` | `dc` (dependent choice, any level) | §18 Th. 4 NR2 ⇒ NR3 and Krull |
| `Theory.Ch` | `ac` (choice for set-indexed families of sets, as in sag/choice-prime) | the results that need choice; `lem` from Diaconescu, then `Classical[lem]` |

Univalence is used only where it is part of the statement: cardinals
(`Card X = Card Y` iff `X` and `Y` are equipotent) and transport of
structure. Most files need only `fe`, `propUA` and replacement (quotients).

## Godement's τ, and what replaces it

Godement's logic contains Hilbert's τ (global choice), which is
incompatible with univalence. Its uses in §1–§8:

- `Card(X) = τ_Y Eq(X,Y)` (§5.2): with univalence the cardinal of `X` is
  its class in the quotient of the universe by mere equivalence
  (replacement); this is the definition Godement says is impossible
  "because there is no set of all sets" — the universe `U l` is a type of
  level `l+1`, and cardinals of level `l` form a set of level `l+1`.
- a section of a surjection (§2 Theorem 4): choice, in `Ch`.
- representatives of a family of cardinals (§5 Remark 8): choice, in `Ch`.

## Definitions (constructive base, Godement's form as a theorem)

| notion | here | Godement's form, where it is proved |
|---|---|---|
| subset of `X` | `X -> Prop` (level `l+1`) | `P(X)` in `U l`: resizing, `Classical` |
| non-empty | merely inhabited | `not (X = empty)`: `Classical` |
| finite | merely equivalent to `Fin n` | Dedekind-finite (§5 Theorem 3): `Ch` |
| natural number | the inductive `Nat` | finite cardinal (§5.4): `Ch` |
| `Z` | `Nat x Nat` modulo `x + y' = x' + y` (§5.8, as Godement) | |
| field | Godement's form, `x /= 0` invertible (`DivisionRing`); decidable equality is added where a proof needs it (`Prime`) | |

## Files (worker A)

| file | Godement | contents |
|---|---|---|
| `Logic` | §0 | sum, negation, mere existence, decidability |
| `Sets` | §1 | subsets, inclusion, extensionality (Th. 2, 3), separation (Th. 4), complements (Th. 5, first half), one-element sets (Th. 6) |
| `Maps` | §2 | images, injective/surjective/bijective, Th. 1 (surjective case), Th. 2, 5, 6, inverse images |
| `Families` | §3 | unions and intersections of families, Th. 1–8 |
| `Equivalence`, `Equivs` | §4, §5.1 | equivalence relations, quotient (Th. 1), functions on a quotient (Th. 2, 3); the bijections of §5.3 |
| `Cardinals` | §5.1–3 | equipotence, `Card`, `<=`, sum, product, power and their identities, Cantor (Ex. 1) |
| `Naturals`, `NatRing`, `Discrete` | §5.5–6 | `Nat`, order, least element of a decidable inhabited subset, arithmetic, decidable equality |
| `FinSets`, `FiniteSets`, `FinNat`, `FinCount` | §5.4–7 | `Fin n`, pigeonhole, finite sets, `Card` of `Fin n`, Th. 4, Th. 7, 8, Euclidean division |
| `Injections`, `Subsets`, `Binomial` | §5.7 | Th. 9 (injections), `n!` permutations, Th. 10 (`binom n p` subsets with `p` elements) |
| `Integers` | §5.8 | `Z` as a quotient, its ring structure |
| `Laws`, `Lists` | §6 | laws of composition, neutral and reflexible elements (Th. 1–4), general associativity |
| `Groups`, `Homs`, `Permutations`, `Cosets`, `Order` | §7 | subgroups (Th. 1), generated subgroup (Th. 2), adjacent transpositions (Th. 3), Lagrange (Th. 4), order of an element (Th. 5), homomorphisms (Th. 6–9) |
| `Rings`, `QuotientRing`, `ZMod`, `Prime`, `Binomial` | §8 | rings, finite domains are division rings (Th. 2), ideals, `A/I`, `Z/nZ`, `Z/pZ` a field iff `p` prime (Th. 1), binomial theorem (Th. 3) |
| `Modules`, `Combinations`, `LinearMaps`, `Matrices` | §10–12 | modules, submodules (Th. 1), opposite ring; linear combinations (Th. 1, 2), bases, coordinates; linear maps (Th. 1–3, Cor. 1, 2), matrices, `Hom(K^q,K^p)` = matrices; see `MISMATCH-10-12.md` |
| `HomGroups`, `MatrixProducts` | §13–14 | `Hom(L,M)` group/module (Th. 1), matrix of `f+g` and of `f∘g` (Th. 2, product over `K°` for left modules), `End(L)` and `M_n(K)` rings, `End(K^n) = M_n(K)^op`, non-commutativity, Ex. 3, 4, trace; see `MISMATCH-13-14.md` |
| `ChangeOfBasis` | §15 | `GL(M)` = units of `End(M)`, ring iso `End(K^n) = M_n(K°)` preserves and reflects units, Th. 1 (new bases), transition matrices, formulae (5), (7), Th. 2 and Cor. (change of basis for a matrix); see `MISMATCH-15-17.md` |
| `Duality` | §16 | dual (a `K°`-module), Th. 1 (dual basis), bidual, Th. 2, Cor. 1, 2, transpose and its laws (Th. 2/3), matrix of the transpose, Th. 4 |
| `DirectSums` | §17 | sum of submodules, direct product, independent submodules, Th. 1, Th. 2 (projections), Cor. (DS 1–3) |
| `FinFamilies` | §18–19 | finite families: concatenation, skipping an index, `last`/`init` on `K^(n+1)`, search in `Fin n` |
| `FiniteSubsets` | §11, §19 | sums along an injection (permutation invariance); subsets `c : Fin n → Bool` of a finite set `X`, free/span/basis with coefficients zero outside `c`, bridge to families (`free-iff`, `span-iff`), insertion and counting |
| `KernelImage` | §18.1 | generators and bases of a submodule, Th. 1 relative to a submodule `S` |
| `Noetherian` | §18.2–4 | Th. 2 both ways, homogeneous systems, Th. 4 NR1 ⇒ NR2 and NR3 ⇒ NR1, Th. 3 b′ ⇒ a, Remark 2 for PIDs |
| `ZDomain` | §18.3 | ℤ is an integral domain; every integer is `±m` (`sign`, used by `SubgroupsZ`) |
| `Dimension` | §19.4–5, 7 | under `DivisionRing`, `DecEq`, `1 ≠ 0`: Th. 6, Th. 7 and Cor., dim, Ex. 1, Th. 8, Th. 13 given bases; see `MISMATCH-18-19.md` |
| `Unfolding` | §2, §7, §10, §16, §17 | Godement's appeals to definitions as tests: `refl` where the step is definitional, the proof where it is not |
| `SipGeneric`, `Identifications` | §2, §5, §7 Rem. 6, §12 | identifications along isomorphisms, by univalence: `(X×Y)×Z = X×(Y×Z)`, `Nat` = components of finite sets, structure identity principle for `Module[K]` with transport = the isomorphism, `M = K^n` for a module with a basis; `SipGeneric` copied from `sag/chatelet` |
| `ClassicalSets`, `CantorBernstein`, `ClassicalFinite`, `SubgroupsZ` (`Classical`) | | §1 Th. 5, §2 Th. 1 (general), Th. 3, least elements in `Nat` (§5 Remark 2), Cantor–Bernstein (§5 Th. 1, second part), subsets of finite sets, Lagrange for every subgroup, §5 Th. 5, subgroups of `Z` are `nZ` (§7 Example 8) |
| `FreeSubmodules`, `FreeZn`, `Bases`, `GodementBases`, `DimensionTheorems` (`Classical`) | §18–19 | §18 Th. 3 a ⇒ b′, Remark 2 for division rings, Cor. of Th. 3 (ℤⁿ); §19 Th. 2 also with Godement's own proof (maximal free subset, `GodementBases`); §19 Th. 1, 2, Cor. 1, 2, Remark 1, Cor. of Th. 9, Th. 10–12, Th. 13 and Cor. 1 |
| `MaximalCondition` (`Classical.DC`) | §18 | Th. 4 NR2 ⇒ NR3, Remark 3 (Krull) |
| `Diaconescu`, `Resizing`, `BourbakiWitt`, `Choice`, `Comparability` (`Ch`) | | `lem` from `ac`, §2 Th. 4, Dedekind-finite = finite (§5 Th. 3), comparability of cardinals (§5 Th. 1, first part) |

Not done in §18–§19: see `MISMATCH-18-19.md`, section 4.

Not done in §1–§8: §5 Th. 2 (bounds of sets of cardinals), `P(X) = 2^X`
(§5 Remark 6), §7 Th. 10 (cyclic groups), quotient
groups `G/N`.

Check: `./segc sag/godement all` from `unit/`. Files follow `seg/WRITING.md`.
