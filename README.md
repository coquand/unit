# Unit

**Unit** is a small proof checker for a dependent type theory with
definitions. Its module system is based on the segments of Automath.

See [building and checking](#building-and-checking) to run the checker,
the [developments](#developments) and [documents](#documents-doc) for the
mathematics, and the [language overview](#language-overview) for modules,
records and recursion.

## Featured developments

### The universe as a complete semi-Segal category

We adapt **[Ulrik Buchholtz’s proof in AnTT](https://github.com/ulrikbuchholtz/classical-sst)**
to Unit **without using any higher inductive types (HITs)**. We follow his
construction of semi-simplicial types with type-valued fillers and his
argument for filling inner horns.

[Mathematical account (PDF)](doc/sst-universe.pdf) · [LaTeX source](doc/sst-universe.tex) · [Main theorem](sag/classical-sst/Main.seg) · [Proof guide](sag/classical-sst/README.txt)

The vertices are small types, the edges are functions, and a triangle
with edges `f`, `h`, `g` is a path `g ∘ f = h`. The
[horn-filling argument](sag/classical-sst/UniverseFill.seg) gives the
[Segal condition in every dimension](sag/classical-sst/ColumnsUniverse.seg).
Univalence gives completeness. The construction also exhibits a hom type
that is not a set.

To construct the supply of names, we replace sequential colimits with
inverse limits of sections. We assume univalence, replacement, choice
for sets and set covers.
Run `./segc sag/classical-sst all` to check the 135 modules.

### Normalisation by Artin gluing

This is a proof of normalisation for a dependent type theory with dependent
products, two Tarski universes `U₀ : U₁` and a two-element type with dependent
elimination, presented as Ehrhard's calculus of explicit substitutions.
The proof is semantic: it defines no reduction relation on terms.
It follows T. Coquand, [*Reduction free normalization for a proof-irrelevant
type of propositions*](https://doi.org/10.46298/LMCS-19%283%3A5%292023),
without the proof-irrelevant universe.

[Mathematical account (PDF)](doc/cocan1-embeddings.pdf) · [Entry point](cocan/embedding/All.seg) · [Proof guide](cocan/embedding/README.md)

The term model, whose elements are terms modulo conversion, is the initial
model of the theory. Artin gluing builds a second model over it, along the
functor that sends a context `Γ` to the presheaf of substitutions into `Γ`.
This presheaf is defined on the category of telescopes (lists of types) and
[order-preserving embeddings](cocan/EMBEDDINGS.md), which select some of
the variables of a telescope.
A type of the [glued model](cocan/embedding/GluedSorts.seg) is a type `A` of
the term model with a family of witnesses over the elements of `A`, and two
maps: quotation, from witnesses to expressions, and reflection, which gives
witnesses for variables in particular.

By initiality, the projection from the glued model to the term model has a
[section](cocan/Section.seg). Applied to a term, the section gives a witness,
and quotation then gives an expression. The consequences checked are:

- [normalisation](cocan/Reify.seg): each type and each term modulo conversion
  is assigned an expression that denotes it;
- [decidability of conversion](cocan/Decide.seg), for types and for terms,
  by comparison of these expressions;
- [injectivity of Π](cocan/embedding/PiInjective.seg): if `Π A B` and `Π A' B'`
  are convertible, then so are `A` and `A'`, and `B` and `B'`.

The proof assumes univalence and replacement. To check it, run
`python3 embedding/check.py` from `cocan/` (6899 declarations, about 15 s).

### Initiality for Russell type theory

At each fixed universe bound `N`, the term model of Ehrhard’s explicit-substitution
calculus is initial. For every Ehrhard model at that bound, the type of morphisms
from the term model to it is contractible. Russell judgements modulo conversion
correspond to elements of this initial model, so the unique morphism gives their
interpretation. The proof assumes univalence and replacement.

See the [initiality theorem](russell-initiality/InitInitialObject.seg),
[correspondence with Russell syntax](russell-initiality/RGAT.seg), and
[mathematical account](https://github.com/coquand/domain-semantics/blob/69af74c03a563ebbb9d437967ab498b996584cb9/UNIT/gat-ehrhard.pdf).
To check the [complete proof](russell-initiality/InitCheckInitial.seg), run
`seg InitCheckInitial.seg` from `russell-initiality/`.

### Dilators and ptykes as categories of embeddings

If a category of embeddings `C` has good finite objects, then its category
of stable functors `Stab(C)` also has good finite objects and is again a
category of embeddings. Starting with decidable linear orders and order
embeddings, one can iterate this construction to obtain Girard’s hierarchy
of pre-dilators and higher-type pre-ptykes. [Closure theorem](https://github.com/coquand/domain-semantics/blob/69af74c03a563ebbb9d437967ab498b996584cb9/UNIT/StabCEF.seg) · [Linear-order instance](https://github.com/coquand/domain-semantics/blob/69af74c03a563ebbb9d437967ab498b996584cb9/UNIT/LOCEF.seg)

The development proves constructively that every dilator is monotone and
that the Bachmann–Howard collapse is a type-2 ptyx. For every dilator
`D`, the order `ϑ(D)` is well-founded. With univalence, dilators and
type-2 ptykes each form a set. [Monotonicity proof](https://github.com/coquand/domain-semantics/blob/69af74c03a563ebbb9d437967ab498b996584cb9/UNIT/DilMono.seg) · [Bachmann–Howard proof](https://github.com/coquand/domain-semantics/blob/69af74c03a563ebbb9d437967ab498b996584cb9/UNIT/ThetaFun2.seg) · [Mathematical account (PDF)](doc/ptykes-catemb.pdf)

### Serre's equivalence: modules and quasi-coherent sheaves

For a commutative ring `A`, the univalent category of `A`-modules is
*equal* to the univalent category of quasi-coherent module sheaves on
`Spec A` ([identification](sag/qcqs/SerreQCohEquivalence.seg)). The functor
`M ↦ M~` is fully faithful, since `Γ(M~) = M`
([proof](sag/qcqs/SerreTildeFaithful.seg)). It is essentially surjective because
`Γ(F)~ ≅ F` for every quasi-coherent `F` ([proof](sag/qcqs/SerreTildeEssential.seg)).
No choice is used: both categories are univalent, so a fully faithful,
merely essentially surjective functor is already an equivalence.

Structure then moves across the equality instead of being rebuilt on
sheaves. `QCoh(Spec A)` is abelian ([transport](sag/qcqs/SerreQCohAbelian.seg)),
additive, with the abelian groups of maps and bilinear composition
([transport](sag/qcqs/SerreQCohPreadditive.seg)),
and it is symmetric monoidal, with pentagon, triangle and hexagon
([transport](sag/qcqs/SerreQCohMonoidal.seg)). Kernels and cokernels are
obtained without sheafification. The transported tensor sends `M~` and `N~`
to `(M ⊗ N)~` and has unit `A~` ([objects](sag/qcqs/SerreQCohObjects.seg)).
Transport sends a map `u` to `u~`, so the cokernel of `u~` is `(coker u)~`,
and the tensor of maps, the associator and the unitors are the images of
those of modules ([arrows](sag/qcqs/SerreQCohArrows.seg)).
The development assumes univalence and replacement, and checks with the
checker on the `core-abstraction` branch (`segc sag/qcqs`, 535 modules).
[Plan and status](sag/qcqs/PLAN-QCOH-UA.md)

### Scott domains and definitional inversion

The [revised note](https://github.com/coquand/domain-semantics/blob/main/UNIT/scott-domains-revised.pdf) and [checked development](https://github.com/coquand/domain-semantics/tree/main/UNIT) establish the [equivalence of Scott domains with embedding–projection pairs and conditional upper semilattices (CUSLs)](https://github.com/coquand/domain-semantics/blob/main/UNIT/ScottCUSLEquivalence.seg), dependent products and sums, the continuous `Fp` functor, and adequacy and definitional inversion via an independent logical relation.
The projector proof uses [admissible fixed-point induction](https://github.com/coquand/domain-semantics/blob/main/UNIT/IndependentKleeneProjector.seg); in Theorem 4.2, the [independent Unit session](https://github.com/coquand/domain-semantics/blob/main/UNIT/CUSLFpCheck.seg) follows the mathematical passage from finitary projectors to their [compact fixed-point families](https://github.com/coquand/domain-semantics/blob/main/UNIT/ScottCUSLClosedFamilies.seg).

### A synthetic proof of Gabber's theorem for the étale topology

The [étale note](doc/etale-gabber.pdf), [root-topology proof](doc/gabber-h2.pdf), and [checked development](sag/etale-gabber) give an internal proof of Gabber's theorem for étale stack gerbes over affine spectra in synthetic algebraic geometry: the sheafifications are constructed, and [Hilbert 90 reduces the étale case to the root topology](sag/etale-gabber/EtaleStacks.seg).
The [gluing argument](doc/gabber-recollement.pdf) uses elementary weak cancellation and an explicit clutching correction, avoiding general effectiveness, Bass cancellation, and reduction to noetherian rings; the complete Unit check covers 425 modules.

### The fourth homotopy group of the 3-sphere: π₄(S³) = ℤ/2

This is a proof in univalent type theory that π₄(S³) is the group ℤ/2.
S³ is not a higher inductive type: only its universal property is assumed
(a map out of S³ is a point together with a 3-dimensional loop).
The strategy, by universal properties, and the delooping and cup-product
constructions are due to David Wärn.

[Mathematical account (PDF)](doc/pi4-s3.pdf) · [Main theorem](sag/pi3-s2-postnikov/Pi4Sphere.seg) · [Proof guide](sag/pi3-s2-postnikov/README.txt)

The [cup square](sag/pi3-s2-postnikov/CupSquare.seg) is a map
K(ℤ,2) → K(ℤ,4). Reduce its coefficients modulo 2 and let R be the fibre of
the resulting map K(ℤ,2) → K(ℤ/2,4), so that π₃(R) = ℤ/2. The type R has a
delooping BR, and there is a map S³ → BR with the universal property of the
4-truncation of S³. Hence π₄(S³) = π₄(BR) = π₃(R) = ℤ/2.

The number 2 comes from comparing two computations. Doubling on K(ℤ,2)
multiplies the cup square by 4, but it multiplies by 2 any map
K(ℤ,2) → K(B,4) obtained by looping. So if a multiple `h` of the cup square
is obtained by looping, then `4h = 2h`, and `2h = 0`.

The same method, one dimension lower, gives
[π₃(S²) = ℤ](sag/pi3-s2-postnikov/Presentation.seg). The proof uses no
pushouts, smash products or spectral sequences. It assumes univalence and
replacement. Run `./segc sag/pi3-s2-postnikov all` to check the 105 modules
(about 5 s).

### Serre's nonvanishing theorem for the 2-sphere

The [note](doc/serre-s2.pdf) and [checked development](sag/serre-cups) prove that for every N there is a k > N and a k-dimensional loop of S² that is not trivial. S² is not a higher inductive type: only its universal property is assumed (a map out of S² is a point together with a 2-dimensional loop). The fibre of the Hopf map is shown to satisfy the corresponding universal property of S³, which has a non-trivial 2p-dimensional loop for every prime p, and this loop is carried down to S². The argument follows [V. Huhnin's proof in Cubical Agda](https://github.com/olympichek/cubical-serre). The development assumes univalence and replacement; the theorem is [`serre-S2`](sag/serre-cups/HopfS2.seg), and `./segc sag/serre-cups all` checks 146 modules in about 5 s.

### The book *Symmetry*

[`symmetry/`](symmetry) formalises chapters 1–8 of [*Symmetry*](https://github.com/UniMath/SymmetryBook) (Bezem, Buchholtz, Cagne, Dundas, Grayson), following the book's [Rocq formalisation](https://github.com/UniMath/SymmetryBook/tree/cdc1dc873dda4ddc0373ca8696be7a299a1ca4cf/Formalization) as a blueprint. It covers univalent foundations and the circle, concrete groups as pointed connected groupoids, actions, Burnside's lemma and the orbit–stabilizer theorem, Cayley's theorem, Lagrange's theorem, categories with the Rezk completion, the equivalence between concrete and abstract groups with their homomorphisms and actions, heaps, and semidirect and wreath products. [Per-chapter indexes](symmetry/README.md) map the book's numbered items to declarations and list what is still open. The development assumes univalence and replacement. The three entry points have 11714, 2215 and 1270 declarations, including the imported libraries, and check in about 4 s, 0.5 s and 0.2 s on an Apple M4 Pro: `cd symmetry && python3 check.py --universe-tests`. On the same machine, the book's Rocq formalisation of chapters 2–8 builds in about 340 s with Rocq 9.1 and Coq-HoTT 9.1, one file at a time, against about 5 s for the corresponding Unit files:

| Chapter of *Symmetry* | Rocq | Unit |
| --- | ---: | ---: |
| 2. Univalent foundations | 3.7 s | 0.31 s |
| 3. The circle | 117.8 s | 0.74 s |
| 4. Groups | 97.2 s | 1.49 s |
| 5. Actions | 92.9 s | 0.81 s |
| 6. Categories | 11.8 s | 0.94 s |
| 7. Abstract groups | 12.6 s | 0.36 s |
| 8. Constructing groups | 3.8 s | 0.15 s |
| Total | 340 s | 4.8 s |

Unit checks each chapter's own files with its libraries trusted, as the precompiled HoTT library is for Rocq; the two developments do not prove exactly the same items. Method, line counts and caveats: [comparison by chapter](symmetry/README.md#checking-time-compared-with-rocq).

### Godement's *Algebra*

[`sag/godement`](sag/godement) formalises §1–§8 and §10–§19 of R. Godement's *Algebra* (the English translation of *Cours d'algèbre*): sets, maps and quotients; cardinals, with Cantor–Bernstein and the counting theorems for finite sets; groups, with Lagrange's theorem and the generation of Sₙ by adjacent transpositions; rings, ℤ/nℤ and the binomial theorem; modules, linear maps and matrices, change of basis, duality and direct sums; noetherian rings and modules; and dimension of vector spaces over a division ring. Godement's logic includes Hilbert's τ, which is incompatible with univalence: the cardinal of a set is instead its class in the quotient of the universe by equipotence, and each use of choice is made explicit. The constructive results are in a segment that assumes univalence and replacement. The results that need excluded middle, dependent choice or the axiom of choice (from which excluded middle is derived by Diaconescu's argument) are in nested segments that take these principles as parameters, so each theorem shows exactly what it depends on. Godement's "by definition" steps are tested against the checker's conversion, and his "regard as identical" is made literal with univalence. [Results by section and segment](sag/godement/README.txt) · [Design](sag/godement/DESIGN.md). `./segc sag/godement all` checks 72 modules in under 1 s.

### Free groups as filtered colimits

The [note](doc/free-colimit.pdf) and [checked development](sag/freegroup) construct two free structures on an arbitrary type X, without higher inductive types: the free group F(X) and the free abelian group A(X). Both are filtered colimits of the same kind. A finite stage is a finite type, given by a code built from 0, 1 and +, with a map to X. On each stage one takes the free structure on that finite type: reduced words for groups and integer vectors ℤ^c for abelian groups. For reduced words, associativity of the product is not checked by direct computation; following van der Waerden, each letter acts on reduced words (put it in front, cancelling it against an opposite first letter), a word acts by the composite, and the product of two words is the action of the first on the second. The colimit is the quotient of these by links between stages. The colimit and its properties are proved for any choice of free structures on the finite stages satisfying a short list of properties ([`Interface.seg`](sag/freegroup/Interface.seg)); reduced words and integer vectors are two such choices, which give F(X) and A(X). Hence every general result holds for both F(X) and A(X): the universal property, injectivity of the unit for a set X, a [formula for the fibres of the unit](sag/freegroup/Small.seg), and, for a locally small set E, local smallness and small fibres of the unit. For abelian groups only, equality in A(E) is a finite disjunction of conjunctions of equalities in E, worked out on three examples. The development assumes univalence and replacement. A [correspondence](sag/freegroup/CORRESPONDENCE.md) maps every numbered result of the note to its declarations, and [`Theorems.seg`](sag/freegroup/Theorems.seg) states the results with explicit types, with prefix `free-` for groups and `ab-` for abelian groups. `./segc sag/freegroup all` checks 36 modules in about 0.2 s.

## Developments

This repository contains the checker and eighteen developments written with it:

- a formalisation of a model of univalent type theory over a base category
  with an interval, with finite posets and simplicial sets as instances
  (`core/`);
- formalisations of results of *A foundation for synthetic algebraic
  geometry* (Cherubini, Coquand, Hutzler) over univalence and Rijke's
  axiom of replacement (`sag/`);
- a synthetic proof of Gabber's theorem for étale stack gerbes, with
  constructed sheafifications and a gluing argument using an explicit
  clutching correction ([`sag/etale-gabber`](sag/etale-gabber));
- formalisations of *A foundation for synthetic Stone duality* and
  *Cohomology in synthetic Stone duality* (Cherubini, Coquand, Geerligs,
  Moeneclaey), up to Theorem 5.16 and Theorem 3.3.2 (`sag/stone`,
  `sag/stoneseq`, `sag/cca`, `sag/em`, `sag/ccacoh`);
- a formalisation of *Constructive finite free resolutions* (Coquand,
  Quitté), §2–§8, with the true grade and Wiebe's theorem of *An
  elementary proof of Wiebe's theorem* (Coquand, Tête) (`sag/cffr`,
  `sag/koszul`, `sag/wiebe`);
- a constructive theory of Girard's dilators: normal form, well-foundedness
  up to the Howard ordinal, morphisms, connected components and kinds
  (`dilators/`).
- **π₄(S³) = ℤ/2** in univalent type theory, a non-trivial computation of
  a homotopy group of a sphere, from the universal property of S³ alone, by
  a Postnikov universal property; on the way, π₃(S²) = ℤ
  (`sag/pi3-s2-postnikov`; the directory is named after its first theorem).
- Zariski's main theorem over any commutative ring, in every dimension,
  and the local structure of étale algebras (`sag/zmt-general`,
  `sag/etale-local-zmt`, `sag/etale-flat-unramified`,
  `sag/etale-field-product`);
- quasi-compact quasi-separated schemes as locally ringed lattices and
  their functor of points, with the equivalence of the two univalent
  categories (`sag/qcqs`);
- higher categories from the axioms of Sattler and Wärn: the Segal
  condition for every n, composition and its laws, and Wärn's results on
  fully faithful functors (`sag/hcat`);
- the free group and the free abelian group on a set as filtered colimits
  of free structures on finite sets: universal properties, injectivity of
  the unit, and, for a locally small set, local smallness and small fibres
  of the unit ([note](doc/free-colimit.pdf), [checked development](sag/freegroup),
  [correspondence](sag/freegroup/CORRESPONDENCE.md); `./segc sag/freegroup all`);
- Escardó's searchable sets: ℕ∞ is searchable, the Cantor space is
  searchable for uniformly continuous predicates, and WLPO holds iff some
  function ℕ∞ → 2 is discontinuous at ∞ (`sag/searchable`);
- a translation of Escardó's *DialogueTreesHeight*: the dialogue tree of
  every term of System T of type (ℕ → ℕ) → ℕ has height below ε₀, and ε₀
  is the least such bound (`sag/dialogue`);
- definitional inversion without normalisation for MLTT with η (Π, U : U,
  β, η), after Carneiro, Coquand, Frabetti Mathieu, Lennon-Bertrand,
  Melliès, Weirich, *Definitional inversion, without normalisation*,
  section 2: domain semantics with the compact elements as intersection
  types, soundness, a logical relation at compact witnesses, adequacy,
  Π-injectivity and subject reduction (`domain/mltt`; comparison with the
  Agda mechanisation below); on the same filters, the finitary projections
  of Coquand and Huber, *An adequacy theorem for dependent type theory*
  (Proposition 1, with El (U → U) as the continuous functions
  El U → El U), and their extension of the logical relation to infinite
  types by continuity (Definition 1, Propositions 2–3) (`domain/mltt-proj`);
- the lazy evaluator of Henderson and Morris (*A Lazy Evaluator*, 1976),
  with the compact elements as intersection types: invariance of the
  observations under the rules of the evaluator, partial correctness of the
  procedure Eval, and the run of the paper's Example 4 (`domain/lazy`);
  the infinite elements as filters of types, and the semantics in the
  paper's own form (`domain/ideal`). An Agda version with finite elements
  is `LAZY/` in [coquand/domain-semantics](https://github.com/coquand/domain-semantics).
- Novikov's consistency proof (*On the consistency of certain logical
  calculus*, 1943; announced in a note of 1939): admissibility of the rule
  of inference for regular formulas of an infinitary propositional
  calculus with letters and constants, by induction on regularity proofs
  and without induction on the cut formula, both in Novikov's own form,
  with his operators B_τ and A_τ, and in the variant of the appendix of
  Coquand, *A semantics of evidence for classical arithmetic*; the atomic
  cut; consistency; induction as a regular formula; Novikov's auxiliary
  theorem (a regular sum of finitary formulas has a regular finite part)
  and his application to existence proofs (Markov's rule), with witnesses
  and bounds computed through the elimination of a cut (`novikov`).
- chapters 1–8 of the book *Symmetry* (Bezem, Buchholtz, Cagne, Dundas,
  Grayson): concrete groups, actions, abstract groups and heaps, with an
  index of the book's numbered items (`symmetry/`).
- §1–§8 and §10–§19 of Godement's *Algebra*: sets, cardinals, groups,
  rings, modules, matrices, duality, noetherian modules and dimension,
  with excluded middle, dependent choice and choice as segment parameters
  where they are needed (`sag/godement`).

### Mathematical attribution

**All mathematical results concerning the D
modality and the D_n modalities in this repository are due to Christian
Sattler.** This includes the constructions and proofs, the localisation
results, the finite approximations, their truncation properties, and the
strict-limit and homotopy-limit results for their tower. The corresponding
Unit files and notes record a formalisation and exposition of Christian
Sattler's mathematics.

**Mathematical attribution for `sag/pi3-s2-postnikov` (π₃(S²) = ℤ and
π₄(S³) = ℤ/2): David Wärn developed the universal-property strategy used
here, together with the delooping and cup-product constructions.** Our
contribution was to develop the argument in detail and formalise it in Unit.
Owen Milner formulated the Sính invariant in homotopy type theory.

## Definitional inversion: Unit and Agda

`domain/mltt` ports the Agda mechanisation of section 2 of *Definitional
inversion, without normalisation* (the MIN development). Both prove the
same chain, with no postulates: soundness of the domain model, adequacy
of the logical relation, Π-injectivity (Corollary 2.37) and subject
reduction (Theorem 2.38).

|                         | Agda 2.9.0 (MIN)     | Unit (`domain/mltt`) |
|-------------------------|----------------------|----------------------|
| files checked           | 54 modules           | 27 files             |
| size                    | 21,987 lines, 1.10 MB | 6,045 lines, 0.34 MB |
| check from scratch      | 13.0 s               | 0.26 s               |

Measured on the same machine; the Agda time is a check without interface
files of `MIN/SubjectReduction.agda` and everything it imports. The Unit
size includes its general library (Base, Prelude, Lib, 406 lines) and
excludes the first, superseded version of the relation (LogRel, Laws); the
Unit time is that of the whole `All.seg`, both versions included.

Where the difference comes from:
- **Compact elements.** Agda carves the stages C_n out of one nested type
  with a rank (19 modules, 4,900 lines, of order, rank and membership
  lemmas). In Unit
  the compact elements are intersection types with an order given by
  rules; transitivity and inversion are one induction on depth
  (`Types.seg`, `Consistency.seg`, `Typing.seg`).
- **No type witness in the relation.** The arguments of the Π clauses are
  read off the arrow selections of the element itself, so the relation
  needs no monotonicity in the type (Agda's `MonoTypeIncr`/`MonoTypeDecr`)
  and stability (Corollary 2.33) is an enough-fuel lemma
  (`RelC.seg`, `LawsC.seg`; `NOTE-4.txt` §4.14).
- **Adequacy without stage bookkeeping.** No fuel is left in the statement
  of adequacy, and the application needs no special case.
- **Head reduction is a function,** so it is deterministic by
  construction.
- **The semantics is larger:** terms denote filters, over environments of
  filters (infinite elements included), where Agda uses compact
  environments.

The proofs are written first as informal arguments (`NOTE-1-2.txt`,
`NOTE-3.txt`, `NOTE-4.txt`), which the files follow step by step.

## Documents (`doc/`)

- [*Normalisation over telescope embeddings*](doc/cocan1-embeddings.pdf)
  proves normalisation by Artin gluing: it describes the
  [glued model](cocan/embedding/README.md) over the term model, and how its
  section gives idempotence of normalisation and decidable conversion.
- [`lfm.pdf`](doc/lfm.pdf): *Notation, Computation and the Representation
  of Proof: the emergence of a language for formal mathematics, 1971–1987*.
  How the language in which dependent type theories are now formulated
  emerged, independently of logical strength: a pure calculus with explicit
  contexts, a small set of typing rules, conversion defined as computation on
  expressions, and substitution and subject reduction obtained as
  metatheorems.
- [`novikov.pdf`](doc/novikov.pdf): Novikov's consistency proof, with
  letters and constants: regular sequents, Novikov's proof of the rule of
  inference with his operators, and the variant of Coquand's appendix,
  neither using induction on the cut formula (as Mints stressed); the
  auxiliary theorem of 1939/1943, Markov's rule, and a remark relating
  Novikov's operators to the operation (A) and to bar induction; as
  checked in `novikov/`.

Research discussions and continuation plans are indexed in
[`MEMORY.md`](MEMORY.md), including the Arcata discussion and the handoff
for an internal proof that étale algebras are locally monic standard étale.

- [`unit1.pdf`](doc/unit1.pdf): Unit, its uniform treatment of definitions
  and what checking the developments below opens.
- [`scott-domains-revised.pdf`](https://github.com/coquand/domain-semantics/blob/main/UNIT/scott-domains-revised.pdf):
  the latest Scott domains note: continuous function spaces, the EP–CUSL
  equivalence, dependent products and sums, the continuous finitary-projector
  functor, and adequacy via an independent logical relation. The projector
  proof uses admissible fixed-point induction.
- [`etale-gabber.pdf`](doc/etale-gabber.pdf): Gabber's theorem for étale
  stack gerbes, internally, reduced by Hilbert 90 to the
  [root-topology theorem](doc/gabber-h2.pdf); the
  [gluing argument](doc/gabber-recollement.pdf) uses an explicit clutching
  correction. The full checked snapshot is [`sag/etale-gabber`](sag/etale-gabber).
- [`lazy-intersection.pdf`](doc/lazy-intersection.pdf): the lazy
  evaluator of Henderson and Morris by intersection types, the informal
  proof followed by `domain/lazy` and `domain/ideal`.
- [`gcddomain.pdf`](doc/gcddomain.pdf): a reading example. Gauss's lemma
  and "if A is a gcd domain, then so is A[X]", written as an informal proof
  that follows the Unit files in [`sag/gcddomain`](sag/gcddomain)
  declaration by declaration, so that text and files can be read side by
  side. Following van Benthem Jutting's "The development of a text in
  AUT-QE" (1973), it gives the proof at four levels: in conversation (A),
  as in a textbook (B), in detail following the files (C), and the Unit
  files themselves (D). [`sag/gcddomain-mere`](sag/gcddomain-mere) is
  another version in which gcds only merely exist (`∥GcdOf a b∥`), with the
  same conclusion for A[X].
- [`prototype.pdf`](doc/prototype.pdf): the checker: its type theory
  (Π, Σ, records, data types with recursion through eliminators, identity
  type, cumulative universes with level expressions and constraints) and its
  module system.
- [`model.pdf`](doc/model.pdf): the model: relative contractibility
  structures, fibrations, gluing (Theorem 7), univalence, the fibrancy of the
  universe, the instances (posets, constructive; simplicial sets, with
  excluded middle at one point), and identity types with a strict
  computation rule.
- [`localisation.pdf`](doc/localisation.pdf): the localisation of the poset
  model at D. All the mathematical results concerning D are due to
  Christian Sattler: D is a strict monad, DA is fibrant when A
  is, the two maps DA → D²A are homotopic homotopy equivalences, and the
  universal property of η.
- [`postnikov-limit.pdf`](doc/postnikov-limit.pdf): Christian Sattler's
  results on D and the D_n modalities. For a type A of the
  poset model, DA is the strict limit of the tower of its finite
  approximations D_N A and, for fibrant A, its homotopy limit (the
  comparison with the internal limit is a homotopy equivalence); the maps of
  the tower need not be fibrations.
- [`sag.pdf`](doc/sag.pdf): what has been formalised of synthetic algebraic
  geometry, and how.
- [`chatelet.pdf`](doc/chatelet.pdf): Châtelet's theorem (a Severi–Brauer
  variety with a point is projective space) as checked in `sag/chatelet`,
  with the changes made to the source note and a correspondence with the
  formal declarations.
- [`chatelet-descent.pdf`](doc/chatelet-descent.pdf): descent of finite
  freeness and of bases with a retraction, following the checked proof.
- [`finite-projective-flat.pdf`](doc/finite-projective-flat.pdf): the
  finite-matrix proof that finite projective modules are
  exactly the finitely presented flat modules, with a correspondence to
  the formal declarations.
- [`horrocks-divisor.pdf`](doc/horrocks-divisor.pdf): a new
  proof of rank-one Horrocks over a local ring, by division. An ideal of
  A[X] containing a monic polynomial, with an A-linear retraction, is
  generated by a monic polynomial. Induction on the degree of a monic
  element, with the retraction fixed; Nakayama without determinants and
  without the radical; no residue field, no freeness, no Schanuel. With the
  correspondence to `sag/horrocks`.
- [`horrocks-determinant.pdf`](doc/horrocks-determinant.pdf): a short
  proof of the same theorem by determinants (A[X]/L is free, the
  characteristic polynomial of X lies in L), checked with the determinant
  of `sag/exterior`.
- [`horrocks-gluing.pdf`](doc/horrocks-gluing.pdf): rank-one Horrocks over
  any commutative ring, by a local-global principle for comaximal monoids,
  organised as the formal proof suggested.
- [`wiebe.pdf`](doc/wiebe.pdf): Wiebe's theorem relative to an ideal J
  (Δ⊥ = (a) and (a)⊥ = (Δ) modulo (J, b) when Gr(b) ≥ n), following
  Coquand–Tête with the generic change as a chain of elementary operations,
  as checked in `sag/wiebe`.
- [`dilators-constructive.pdf`](doc/dilators-constructive.pdf): a
  constructive theory of dilators (Girard, *Proof Theory and Logical
  Complexity*, chapters 8 and 9), as checked in `dilators/`.
- [`pi4-s3.pdf`](doc/pi4-s3.pdf): π₄(S³) = ℤ/2 by a Postnikov universal
  property: the main ideas of the formal proof (strategy due to David Wärn;
  Owen Milner formulated the Sính invariant in homotopy type theory). The detailed notes:
  [`br-universal.pdf`](doc/br-universal.pdf) (the marked universal property
  of BR), [`cross-term.pdf`](doc/cross-term.pdf) (R deloops),
  [`cup-square.pdf`](doc/cup-square.pdf), [`h4.pdf`](doc/h4.pdf),
  [`fibre-h3.pdf`](doc/fibre-h3.pdf),
  [`circle-torsors.pdf`](doc/circle-torsors.pdf),
  [`mapping-fib.pdf`](doc/mapping-fib.pdf),
  [`postnikov-presentation.pdf`](doc/postnikov-presentation.pdf),
  [`finite-truncation.pdf`](doc/finite-truncation.pdf), and
  [`pi3-s2-postnikov.pdf`](doc/pi3-s2-postnikov.pdf) for π₃(S²) = ℤ.
- [`serre-s2.pdf`](doc/serre-s2.pdf): Serre's nonvanishing theorem for
  the 2-sphere, from the universal property of S²: the mathematical
  argument, then what is represented in Unit.
- [`pi3-s2.pdf`](doc/pi3-s2.pdf): π₃(S²) = ℤ by a Postnikov universal
  property: the main ideas of the formal proof, in the same form as
  `pi4-s3.pdf`.
- [`postnikov-morphisms-overview.pdf`](doc/postnikov-morphisms-overview.pdf):
  arbitrary pointed maps between Postnikov triples, the isomorphism of
  homotopy precategories, and both sphere arguments redone on the triple
  side (David Wärn's strategy): the mathematical argument, with at the end
  what is formalised. The detailed proof, with the declaration
  correspondence:
  [`postnikov-morphisms.pdf`](doc/postnikov-morphisms.pdf).
- [`zmt-proof.pdf`](doc/zmt-proof.pdf): Zariski's main theorem by
  finite section lifting, and its formalisation;
  [`etale-local-proof.pdf`](doc/etale-local-proof.pdf): the local
  structure of étale algebras, with ZMT proved;
  [`etale-flat.pdf`](doc/etale-flat.pdf): flatness of a standard étale
  algebra in two variables (an argument of Claude Quitté).
- [`etale-field-product-proof.pdf`](doc/etale-field-product-proof.pdf):
  a finitely presented, formally unramified algebra over a discrete field
  is a finite product of separable monogenic algebras, with a
  correspondence to `sag/etale-field-product`;
  [`etale-field-reduction.pdf`](doc/etale-field-reduction.pdf) reduces
  the field case of the local structure of étale algebras to it.
- [`etale-classical-global.pdf`](doc/etale-classical-global.pdf): a separate
  classical segment turns primewise standard neighbourhoods into a finite
  cover, with excluded middle and prime-ideal existence as explicit
  parameters. Descent from the localised base remains separate.
- [`etale-dynamical-global.pdf`](doc/etale-dynamical-global.pdf): the
  constructive finite-tree-to-cover theorem, a constructed first-unit
  coefficient scan, and complementary monic standard charts, in
  `sag/etale-dynamical-global`. Constructing the complete tree from the
  original local hypotheses and descending its charts remain separate.
- [`qcqs.pdf`](doc/qcqs.pdf): the affine spectrum as a locally ringed
  lattice, gluing, affineness, the doubled line and the projective line;
  [`functorial-schemes.pdf`](doc/functorial-schemes.pdf): the essential
  image of the functor of points.
- [`doubled-line-not-separated.pdf`](doc/doubled-line-not-separated.pdf):
  a constructive proof that the line with doubled origin over a ring with
  `1 ≠ 0` is not separated, using locally ringed lattices: generation of
  sections on the overlap would force `1/X` to be a polynomial.
- [`etale-classical-global.pdf`](doc/etale-classical-global.pdf): the
  classical passage from primewise neighbourhoods to a finite cover, and
  its formal boundary (the segment of excluded middle and prime
  existence).
- [`hcat-segal.pdf`](doc/hcat-segal.pdf): the Segal condition for all n,
  composition, and fully faithful functors from the Sattler–Wärn axioms,
  with the coherences each result uses and the correspondence to
  `sag/hcat`.
- [`free-colimit.pdf`](doc/free-colimit.pdf): free groups and free
  abelian groups as filtered colimits, with the size of the unit; informal
  proofs, then what is formalised in `sag/freegroup`.
- [`PRIMREC.md`](doc/PRIMREC.md), [`RECORDS.md`](doc/RECORDS.md): design notes
  on recursion through eliminators and on records versus modules.

The `.tex` sources are next to the PDFs.

## The model (`core/`)

`core/All.seg` imports the files in dependency order. Function
extensionality and univalence of the metatheory are the two parameters of one
segment, `Model`; `ModelUA` instantiates the whole development from
univalence alone (function extensionality is derived in `FunExtUA.seg`).
`core/DESIGN.md` maps the files to the sections of the model, and of
`doc/postnikov-limit.pdf` (layer L9b).
All mathematical results in the D and D_n development (layers L9 and L9b,
including its supporting constructions and proofs) are due to Christian
Sattler; this attribution also appears in the individual source files.

## Synthetic algebraic geometry (`sag/`)

Each directory has an `All.seg` whose segment takes univalence and
replacement (images and their surjectivity) as parameters; function
extensionality, propositional truncation and set quotients are derived. The
axioms of synthetic algebraic geometry (Loc, SQC) enter as hypotheses where
used. Each directory has a `README.txt`.

- `replacement`: replacement, truncation, univalent completion.
- `sag`, `sag-uniform`: Lemma 2.2.4 (algebraic closure up to double
  negation), from Loc and uniform SQC.
- `bounded`, `presentations`: finitely presented algebras by presentations
  and a universal property, uniform SQC, Proposition 2.2.2, Theorem 3.3.3
  (functions Spec A → ℕ are bounded), the algebra of Example 6.1.9.
- `polynomial`, `projective`: A[X] with its universal property; the
  projective line, Example 6.1.9 and Lemma 6.2.1.
- `torsor`: Lemma 7.4.2 (cocycles and torsors), Theorem 7.4.7 (2-cocycles
  and gerbes), Theorem 7.4.8 (Čech H² of a 2-acyclic finite cover is H², as
  abelian groups, natural under refinement).
- `affine`, `tensor`: Section 3 (the affine axioms, Proposition 3.3.4,
  tensor products, pullbacks, boundedness).
- `closed`, `opens`: Sections 4.1 and 4.2 (closed and open subtypes).
- `schemes`, `gluing`: Section 5 (schemes; gluing, Section 5.3).
- `cokernel7`, `qc-schemes`, `bridge7`: Section 7.1 (kernels and
  cokernels of weakly quasi-coherent modules, schemes) and Theorem 7.3.6.
- `pn`, `laurent`, `picard`: projective space P^n; line bundles on P^n are
  Line × Z (Theorem 7.3), Aut(P^n) = PGL_{n+1}; the Picard group of P^1.
- `horrocks`: rank-one affine Horrocks over any commutative ring, with
  two proofs of the local case: by division (`DivisorStep`) and by
  determinants (`DeterminantHorrocks`); see the three Horrocks notes in
  `doc/`.
- `exterior`: the exterior algebra Λ(Aⁿ) by its universal property, and
  the determinant defined from it: det(AB) = det A det B, adj(A) A =
  det A · I, the characteristic polynomial (monic of degree n), the
  determinant trick, integrality, Cayley–Hamilton; exterior coordinates,
  duality, contraction, det Aᵀ = det A and the Plücker–Sylvester relation
  of *Preuve conceptuelle d'une relation de Plücker–Sylvester* (pcc2)
  (`exterior/DESIGN.md`).
- `chatelet`: Châtelet's theorem from SAG and sheafification, with descent
  of finite freeness and split bases proved, together with the required
  algebraic and geometric prerequisites; also finite projectivity iff
  finite presentation and flatness over any commutative ring.

## Finite free resolutions and grade (`sag/cffr`, `sag/koszul`, `sag/wiebe`)

Coquand–Quitté, *Constructive finite free resolutions*, with the true
grade of Coquand–Tête relative to a finitely generated ideal J, in the
same setting as `sag/`.
Each directory has a `README.md` mapping statements to declarations.

- `cffr`: §2 (regularity, the local–global Lemma 2.3, McCoy's Theorems
  2.4–2.5 with minors as exterior coordinates), Theorem 3.1 (McCoy for
  polynomials), Lemma 4.3, Theorem 6.8 (ranks and grades along a
  resolution), Corollaries 7.5 and 7.6, and §8: Lemmas 8.1–8.6, Theorem
  8.7 (the Cayley determinant is a gcd), Corollary 8.8 (Hilbert–Burch),
  Theorem 8.9 and Corollary 8.10.
- `koszul`: complexes and long exact sequences, the Koszul complex and the
  Koszul grade (Lemmas 6.1–6.5, Theorem 6.4), the true grade (ctete §1:
  Lemmas 1–7, Theorem 9; cffr Proposition 6.6, Lemma 6.7, localisation),
  true grade ⇒ Koszul grade, Vasconcelos (Theorem 2.6, Corollary 2.7),
  Theorems 7.1–7.3 (Peskine–Szpiro) and Corollary 7.4 (Rees).
- `wiebe`: Wiebe's theorem (ctete Theorem 11, Corollary 12) relative to J;
  see `doc/wiebe.pdf`.

## π₄(S³) = ℤ/2 (`sag/pi3-s2-postnikov`)

The main theorem of this development is π₄(S³) ≅ ℤ/2, the first torsion in
the homotopy groups of spheres (the first stable stem). Unlike π₃(S²) = ℤ,
which is proved on the way, it needs the cup square on K(ℤ,2) reduced mod 2
and a 2-torsion argument (Statement T, `TwoTorsion`).

In the setting of `sag/em` (univalence and replacement as parameters; function
extensionality, truncations and Eilenberg–MacLane spaces derived). The sphere
is not a parameter of the development: the universal property of S² (resp.
S³) is the parameter telescope of a module. Two theorems are checked:

- `Presentation.Final.pi3-S2 : GIso[pi3 S2 base, ab-grp Zab]`, π₃(S²) = ℤ
  from the S² axiom;
- `Pi4Sphere.Pi4S3[S3, base, surf, ump3].pi4-S3 : GIso[pi4 S3 base, ab-grp Z2ab]`,
  π₄(S³) = ℤ/2 from the S³ axiom (π₄X is π₃(ΩX) by definition). A second
  assembly, `Pi4Direct.Pi4S3[S3, base, surf, ump3].pi4-S3`, uses David Wärn's
  delooping embedding (but not his intended classification of arbitrary maps
  between triples, see [`pi4-s3-embedding.pdf`](doc/pi4-s3-embedding.pdf)): the universal property at ‖S³‖₄ comes
  from statement M for every pointed 2-connected 4-type (`MarkDirect`), proved
  from the restricted 2-torsion lemma (`TwoTorsion`), without a Postnikov
  presentation of ‖S³‖₄ ([`delooping-direct.pdf`](doc/delooping-direct.pdf)).

Arbitrary pointed maps between pointed simply connected 3-types are
classified by maps of Postnikov triples
([`postnikov-morphisms-overview.pdf`](doc/postnikov-morphisms-overview.pdf),
[`postnikov-morphisms.pdf`](doc/postnikov-morphisms.pdf)):
`TripleMapsEquiv.Maps2.realise-map-equiv` shows that the canonical fibre map
(`FibMap.fm`) is an equivalence from
Mor((A,B,k),(A',B',k')) = Σ a b, (K(a,2);k' = k;K(b,4)) onto
Map_*(Fib k, Fib k'), for all triples. With the object classification this
gives an isomorphism of homotopy precategories (`TripleHomotopy.Cat`:
an equivalence of object types, bijections on hom-sets, identities and
composition preserved). The sphere universal properties are then identified on the triple
side, following David Wärn's strategy and looping embedding:
`Pi3TripleUniversal.Final.pi3-S2` and
`Pi4TripleUniversal.Final4.pi4-S3` compute the hom-sets out of (ℤ,ℤ,κ) and
(ℤ,ℤ/2,κ̄) directly from Mor, using (H4), Statement T and (H3). They do not
use the specialised mapping theorems, which are included for reference.

The candidate Postnikov stage is BR, the delooping of the fibre R of the cup
square reduced mod 2; a marked class s : [S³, BR]_* is shown to have the
universal property s* : [BR, Y]_* ≅ [S³, Y]_* for BR and for ‖S³‖₄, which
gives π₄(S³) ≅ π₄(BR) ≅ π₃(R) ≅ ℤ/2. Check with
`./segc sag/pi3-s2-postnikov all`; `README.txt` there maps files to the
notes, and the `.opens` files record, declaration by declaration, the
definitions the checker unfolds. See [`pi3-s2.pdf`](doc/pi3-s2.pdf) and [`pi4-s3.pdf`](doc/pi4-s3.pdf).

## Zariski's main theorem and étale algebras

Over an arbitrary commutative ring, in the setting of `sag/` (Theory
parameters `univ`, `images`, `surjections`); no axiom of synthetic
algebraic geometry and no hypothesis on the base ring.

- `zmt-general`: Zariski's main theorem in the form of
  Alonzo–Coquand–Lombardi, in every dimension
  (`FinalZMTGeneral.Theorem...result`): if E = R[x₁,…,xₙ] and E/IE is
  merely finite over R/I, there is merely s with s − 1 ∈ IE such that
  B = R[s, sx₁,…,sxₙ] is finite over R and the canonical map
  B[1/s] → E[1/s] is an isomorphism. The theorem on formal functions is
  replaced by a finite lifting argument in a Čech complex, driven by the
  constructive noetherianity of a polynomial ring over ℤ (`noetherian`,
  `artin-rees`); the tracks `zmt-*` contain the steps (18 779
  declarations). See [`zmt-proof.pdf`](doc/zmt-proof.pdf).
- `etale-local`, `etale-local-zmt`: an étale algebra over a residually
  discrete local ring is standard étale near a prime above the maximal
  ideal (Theorem local of *Local structure of étale algebras*), with ZMT
  proved (`TheoremLocalZMT`, 21 057 declarations).
- `etale-flat`: A[X,Y][1/J]/(F,G) is flat over any commutative ring A,
  J the Jacobian of F, G. `etale-flat-unramified`: a finitely presented,
  flat and unramified algebra is standard étale near the given prime, by a
  flatness transfer theorem in place of the special-fibre comparison and
  Nakayama's lemma (7076 declarations).
- `etale-field-product` (with the tracks `etale-field-*`): the field case.
  A finitely presented, formally unramified algebra S over a discrete
  nonzero field k is merely a finite product of separable monogenic
  algebras k[T]/(f), with an actual algebra isomorphism
  (`UnramifiedFieldProduct...theorem`, 18 757 declarations). No prime,
  basis, primitive element, factorisation or ZMT principle is an input.
  If k is large, the diagonal idempotent gives a global generator and a
  divided difference with trace duality inverts f'; if k is small, a
  finite coefficient field and a splitting by idempotents give the
  factors. The factors are not claimed to be fields.
- `etale-direct`: over any commutative base, a finitely presented, flat,
  formally unramified algebra is étale in the square-zero lifting sense
  (`FlatUnramifiedEtale.Presented.theorem`). The diagonal certificate
  constructs a Jacobian left inverse and a surjection from a multivariable
  étale algebra; flatness transfer and flat-quotient lifting finish the
  proof. No ZMT, field hypothesis or local-to-global cover is used.
  5834 declarations, 0 failed; see
  [`etale-direct-analysis.pdf`](doc/etale-direct-analysis.pdf).
- `etale-monic-local`: the shortened ending of the local proof. From an
  integral element y and polynomial fraction generation by y and 1/G(y),
  finite presentation and formal unramifiedness construct a simple monic
  relation. Formal smoothness (or flatness, by `etale-direct`) then gives
  a monic standard presentation of E[1/G(y)], using the existing
  idempotent-kernel theorem. The derivative relation and both finite
  kernels are constructed. 6795 declarations, 0 failed; see
  [`README.txt`](sag/etale-monic-local/README.txt) and the
  [`mathematical note`](doc/etale-monic-cover-analysis.pdf).

The local theorems take the field-case data as explicit inputs;
`etale-field-product` is not connected to them.

## Quasi-compact quasi-separated schemes (`sag/qcqs`)

Schemes over an arbitrary commutative ring as locally ringed distributive
lattices, after Zeuner's thesis, without Loc, SQC or choice. Each object
is given by its universal property, in the style of universal algebra;
category theory comes last and is kept minimal (`sag/categories`,
`sag/fpalg`).

- Localisation characterised by its universal property, the Zariski
  lattice as the universal support, the structure sheaf on an arbitrary
  lattice element, finite gluing; Spec and its universal property for
  local morphisms, Γ(Spec A) = A; affineness and the affine criterion,
  principal affine opens as Spec(A_g).
- Examples: the line with doubled origin (qcqs, not affine, its points
  classified by idempotents modulo the coordinate) and the projective
  line, glued along X ↦ X⁻¹ (qcqs, only constant global functions, not
  affine over a nonzero base).
- The functor of points (after Zeuner–Hutzler): fully faithful, with its
  essential image (functors that are Zariski sheaves with a finite affine
  atlas), giving an equivalence of the univalent categories of qcqs
  schemes as locally ringed lattices and as functors, also relative to a
  base ring (`RelativeCategories.equivalence`); descent.
- Serre's equivalence: modules over `A` and quasi-coherent sheaves on
  `Spec A` form equal univalent categories; the abelian and symmetric
  monoidal structures are transported to `QCoh(Spec A)` (on the
  `core-abstraction` branch, `SerreQCohEquivalence`).

See [`qcqs.pdf`](doc/qcqs.pdf), [`functorial-schemes.pdf`](doc/functorial-schemes.pdf)
and `sag/qcqs/DESIGN.md`.

## Higher categories from the Sattler–Wärn axioms (`sag/hcat`)

In univalent type theory (Theory parameters `univ`, `images`,
`surjections`), a wild category `Cat` of categories and functors is
postulated with a terminal category, pullbacks, exponentials, the walking
arrow I, the Segal axiom, Rezk completeness and the axiom that I detects
equivalences. These are the parameters of three nested segments of
`All.seg`, one for each level of coherence: `Wild` (associativity and
unit paths), `Structure` (the universal properties), `Coh2` (pentagon and
triangle). This begins as a port of an Agda proof of Wärn's Lemma 26
(Δⁿ⁺¹ is Δⁿ with an edge glued) and continues with:

- `SegalAll.segal-all`: the Segal condition for every n, i.e. a functor
  Δⁿ → C is a chain of n composable morphisms;
- composition of morphisms as the centre of a contractible type of
  fillers, with unit and associativity laws (`CompLaws`,
  `Associativity`), preserved by functors;
- Wärn's results 33–39 (`FullyFaithful`): fully faithful functors reflect
  invertibility, are embeddings on objects, and are isomorphisms when
  surjective on objects, with the converse.

All of it uses only the coherences of level 2 (the pentagon and the
triangle); the layout of `All.seg` shows which level each theorem needs.
1674 declarations, checked by `./segc sag/hcat all`; see
[`hcat-segal.pdf`](doc/hcat-segal.pdf) and `sag/hcat/README.txt`.

## Synthetic Stone duality (`sag/stone`, `sag/stoneseq`, `sag/cca`, `sag/em`, `sag/ccacoh`)

Formalisations of two papers of Cherubini, Coquand, Geerligs and
Moeneclaey, in the same setting as `sag/` (univalence and replacement as
parameters, the axioms of Stone duality as hypotheses), with the
directories placed beside the SAG ones.

*A Foundation for Synthetic Stone Duality*:

- `stone`: countably presented Boolean algebras and their spectra, the
  axioms, open and closed propositions, Stone spaces (Lemmas 3.1, 3.2,
  Corollary 3.7, Theorem 3.11 and its corollaries), compact Hausdorff
  spaces and Theorem 4.18 (closed equality) (`stone/DESIGN.md`).
- `stoneseq`: sequential colimits and limits, overtly discrete types
  (Lemmas 2.3–2.7), countable and dependent choice, Lemmas 5.5–5.10,
  Corollary 5.11 and Theorem 5.16 (H¹(X, Z) = 0 iff Ȟ¹(X, S, Z) = 0, and
  Ȟ¹(X, S, Z) ≅ ‖X → BZ‖₀) (`stoneseq/README.md`).

*Cohomology in Synthetic Stone Duality*, with Eilenberg–MacLane spaces
after Wärn:

- `em` (plain HoTT): K(A, n) for all n, deloopings of maps, fibre sequences
  and their long exact sequences, non-abelian H¹ and Appendix A, the Čech
  groups and Appendix B (Lemmas B.0.5–B.0.7 in the degrees used;
  B.0.7, cited but not in the paper, supplied).
- `cca`: Scott continuity for Stone and compact Hausdorff spaces
  (§2.1–2.4), the interval as a quotient of 2^N, Lemma 3.4.1, Theorem 3.4.3
  (Hⁿ(I, A) = 0 for n ≥ 1), Lemma 3.4.4, the ordered Čech complex and
  Lemma C.0.6.
- `ccacoh`: §3.1, §3.2 (Hⁿ(S, A) = 0 for S Stone) and Theorem 3.3.2 as
  stated: Hⁿ(X, B) ≅ Ȟⁿ(X, S, B) as groups, naturally in B
  (`ccacoh/Thm332A`).

Not formalised: the real numbers and Brouwer's fixed-point theorem
(Foundation §4.4, §5.4–5.5), and Proposition 3.4.5 of the second paper
(it needs n-truncations of arbitrary types). Design, gaps of the papers and
the statements shared between directories: `stone/DESIGN.md`, the
`HANDOFF-*` files, `STONE-INTERFACE.md`, `CCA-DESIGN.md`,
`CCA-INTERFACE.md`.

## Classical reasoning with segments (`sag/choice-prime`, `sag/etale-choice-global`)

Nothing in the checker is constructive or classical: a principle such as
excluded middle or choice is the parameter of a segment, and the segment
shows exactly which results depend on it. Three developments illustrate
this.

- `etale-classical-global`: the passage from primewise standard étale
  neighbourhoods to a finite cover Σ sᵢaᵢ = 1, by compactness. Its
  classical premises are the two parameters of one segment,

      module Cl (lem : [l] (P : U l) -> isProp P -> P + ¬P)
                (prime-existence : [l] (A : CRing) -> isSet A.R ->
                   every proper ideal of A lies in a prime ideal) { ... }

  and the constructive files are imported outside it, so they do not
  acquire either premise. See
  [`etale-classical-global.pdf`](doc/etale-classical-global.pdf).
- `choice-prime`: both premises from the axiom of choice for families of
  sets over a set, the parameter `ac` of a segment `Ch`. Excluded middle
  by Diaconescu's argument (`Diaconescu`); with it every proposition is
  ⊤ or ⊥, hence small (`Resizing`); the Bourbaki–Witt theorem for subsets,
  generic and without rings (`BourbakiWitt`); then Krull's lemma: choice
  picks a strictly larger proper ideal whenever one exists, the top of the
  tower is a maximal ideal above I, and a maximal ideal is prime
  (`Krull`). No resizing axiom and no Zorn's lemma are assumed.
- `etale-choice-global`: the two together. Inside `Ch`,

      module Global = Classical.Cl[lem, prime-existence] ;

  instantiates the classical segment with the derived premises, without
  copying or rechecking its files, and `ChoiceGlobal` restates its
  endpoints with choice as the only premise beyond univalence and
  replacement (4610 declarations, 1.5 s). Every file is a link to one of
  the two developments.

Choice in this form, Π x ‖Y x‖ → ‖Π x Y x‖ for sets, and excluded middle
for propositions are compatible with univalence.

## Free structures, searchable sets, dialogue trees (`sag/freegroup`, `sag/searchable`, `sag/dialogue`)

- `freegroup`: a stage is a finite set El c (c a code: 0, 1, +) with a map
  to X; F(X) is the quotient of the elements of the free structures on the
  stages by the links between stages. The colimit and its properties are
  proved for any free structures on the finite stages satisfying the
  properties listed in the record `FinFree` (`Interface.seg`); there are two
  such choices: reduced words (free groups; associativity by letting letters
  act on reduced words, after van der Waerden) and
  ℤ^c (free abelian groups, with push-forward as sums over fibres).
  Equality in F(E) is witnessed by one identification of the formal
  variables, so for a locally small set E it is small, and the fibres of
  the unit are small; for A(E) also as a finite disjunction of
  conjunctions of equalities in E. Univalence and replacement as
  parameters; `Theorems.seg` lists the statements. See
  [`free-colimit.pdf`](doc/free-colimit.pdf) and the
  [correspondence](sag/freegroup/CORRESPONDENCE.md).
- `searchable`: after Escardó (*Infinite sets that satisfy the principle of
  omniscience in any variety of constructive mathematics*, JSL 2013): ℕ∞
  is searchable, hence omniscient, and equality of functions ℕ∞ → 2 is
  decidable; Σ and products of searchable types; uniformly continuous
  predicates on the Cantor space; WLPO iff a discontinuous function
  ℕ∞ → 2 exists. Function extensionality is the only parameter.
- `dialogue`: a complete translation of Escardó's
  [DialogueTreesHeight](https://github.com/martinescardo/DialogueTreesHeight)
  with the effectful forcing of TypeTopology. The mathematics is
  Escardó's; the organisation differs: one fundamental lemma for logical
  relations between models of System T (records `Model` and `Rel`), and
  four models joined by three relations, the pointwise and dialogue
  models (correctness of the dialogue interpretation), the majorants
  (height ≤ majorant) and the graded tuples (majorant < ε₀), where the
  Agda proves three inductions on terms. `Theorems.seg`: `restated`
  (height < ε₀), `attained`, `cofinal`, `least`. Function extensionality
  is the only parameter; `README.txt` maps the files to the Agda modules.

## Language overview

### Modules and records

The module system is based on the segments of Automath: a module is a list
of declarations (units), its parameters are the declarations without a
body, and an instance only binds the parameters, without copying the body.
Besides modules there are record types, types of tuples with named fields.
A record type is written like a module, but it is a type, and a module is
not.

### Recursion

Recursion is only through the eliminators of data types. A function out of
a data type is defined by cases on the constructors; in the case of a
constructor with arguments of the type being defined, the values of the
function on these arguments are available as extra variables:

    plus (n : N) : N -> N = split { zero -> n ; suc m | r -> suc r } ;

Here `r` stands for `plus n m`. A definition is not in scope in its own body,
so this is the only form of recursion: primitive recursion at higher types,
as in Hilbert's *On the infinite* (1925) and Gödel's system T.

### Conversion, and what checking opens

Conversion is uniform. Two values are first compared by their names:
strictly, or as the same definition at convertible arguments, without
unfolding anything. Otherwise definitions are opened one at a time at the
head: when both heads are blocked by definitions, the one declared later is
opened (by sequential scope it is the only one whose unfolding can reach the
other), and strict equality is tried after each step. Writing back an
omitted argument as a term recognises the names in scope without computing.
There is no other choice of what to unfold, so the cost of a check reflects
the structure of the proof. A record's constructor `mkM`, generated as
`mkM params fields = new M[params, fields]`, is notation for `new`: applied
to its arguments it is an element at once, and it is never opened.

    seg File.seg --opened          # per declaration: comparisons settled by names,
                                   # by arguments, by components; definitions opened
    seg File.seg --opens F         # F has lines  name: d1 d2 ..  (the definitions
                                   # the informal proof cites); reports the others

`examples/frege.seg` with `examples/frege.opens` is a small example: Frege's
first lemmas on the transitive closure of a relation.

## The Lean implementation (`Unit/`, `Main.lean`)

The checker is also implemented in Lean 4, as the library `Unit` and the
executable `seg` (`lake build`; the binary is `.lake/build/bin/seg`, with the
same command line: `seg File.seg [+id] [-id] [--none] [-v] [--only M]`,
`seg File.seg --quote-test f`, and `--budget S` for the budget in seconds).
The type theory is deeply embedded: the core syntax (`Unit/Syntax.lean`),
values and environments (`Unit/Value.lean`), evaluation (`Unit/Eval.lean`),
conversion (`Unit/Conv.lean`), checking (`Unit/Check.lean`), read-back
(`Unit/Quote.lean`), hidden arguments (`Unit/Fill.lean`) and units and
directives (`Unit/Units.lean`) port the corresponding sections of
`src/Seg.hs`, and `Unit/Level.lean` ports `src/Level.hs`.

The concrete syntax is a set of Lean parser categories (`seg_expr`,
`seg_tel`, `seg_unit`, .. in `Unit/Grammar.lean`), with the precedences of
the recursive descent parser of `src/SegParse.hs`. The lexer
(`Unit/Lexer.lean`) produces exactly the tokens of the Haskell lexer and
renders them for the Lean tokenizer (identifiers as `«x»`, keywords as
`⟪kw⟫`), so that identifiers such as `in-ring` or `open'` and keywords never
clash with Lean's. The executable loads the grammar at run time
(`importModules`) and runs the category parser; `Unit/Parse.lean` turns the
syntax trees into the raw syntax (`Unit/Raw.lean`), and `Unit/Resolve.lean`
ports the resolver and the positivity check (`src/Term.hs`).

Where Haskell is lazy, the port is strict: an error value `Val.err` stands
for a Haskell `error` thunk and is reported as an internal error only when
it is inspected; the module entries of a group are `Thunk`s in its
environment frame, computed once.

With a view to verifying it, the port has no `partial def`s and no
`while` loops, so every function is total and its definition is visible to
the kernel. There are two kinds of termination argument:

- **Structural or well-founded recursion.** This covers the lexer and the
  parser. The parser recurses on fuel equal to the depth of the syntax tree,
  which always suffices. It also covers the resolver, the pretty printer and
  the traversals of syntax. Their measures are structural or `sizeOf`.
- **Fuel.** Evaluation, conversion, read-back, checking and filling may
  genuinely diverge. Each of these functions takes an explicit
  `fuel : Nat`. Running out gives an error value: `Val.err`, a failed check,
  or "not convertible". The entry points supply `defaultFuel` (2^62 − 1),
  which a real run never exhausts.
- **Evaluation spends fuel only where it must.** `eval` recurses on the
  expression, with the lexicographic measure (fuel, size, rank). Fuel is
  spent only when evaluation leaves its expression:
  - entering a closure body,
  - unfolding a definition,
  - taking a branch of a split or computing a recursive result,
  - computing a module entry,
  - computing a derived member of a record.

  Lookups in environments are structural and use no fuel. For conversion,
  read-back, checking and filling, fuel still counts recursion depth.

The time budget (`overBudget`) remains a separate runtime guard. In the logic
it is the constant `false`.

    lake build
    ./run-tests-lean.sh | diff tests.expected -    # the regression tests, as for Haskell
    ./failing/run.sh | diff failing/expected -     # the modes of failure
    python3 tests/audit/run.py --checker .lake/build/bin/seg --out /tmp/audit
    python3 tests/adversarial/run.py                # adversarial tests, with their reasons
    tests/props/run.sh                              # property-based (metamorphic) tests

`tests/adversarial/` has 229 hand-written soundness and typing-rule tests.
They cover attempted proofs of `Empty`, principles absent from Unit,
substitution, identity types, indexed families, universes, modules and
records, and their interactions. Each negative test is rejected at a named
declaration for a named reason, and has an accepted control.
`tests/adversarial/README.md` explains the method and records the findings.
The generated audit (`tests/audit/`) also checks each expected rejection for
its reason.

`segprop` (`PropTest.lean`, `Unit/Props.lean`) tests general properties of
the checker over every accepted declaration of a development:

- **Read-back:** a quoted body or type checks again and is convertible with
  the original.
- **Conversion laws:** reflexivity, symmetry and transitivity.
- **Alpha-equivalence:** renaming every binder changes no verdict.
- **Weakening:** inserting unused parameters and definitions changes no
  verdict.
- **Substitution:** `f c` has the type `B[c/x]`.
- **Determinism:** evaluation is deterministic, and weak head normalisation
  is idempotent.

`tests/props/run.sh` runs it over the examples and the `domain/`
developments; `SEGPROP_CORE=1` adds `core/`. CI runs all of these.

`failing/` has one small file per mode of failure, with its expected output
in `failing/expected`: lexical errors, parse errors, imports, scope errors
(unbound and redeclared names, levels used as terms, constructor arity,
placement of splits, record bodies, modules used as types or without
arguments, hidden arguments, targets of indexed families), positivity,
type errors (mismatch, universes, level constraints, splits, `refl`,
application, projections, data universes, locks), hidden arguments that
cannot be inferred or are determined twice, records and module instances,
directives (`#conv`, `#fails`, `#normal`, `#type`), an internal error and an
overrun. The Lean checker accepts every development of the repository
(`core/`, all `sag/*/All.seg`, `sag-model/`, `russell-initiality/`,
`symmetry/`, `novikov/`, `lazy/`, `setzer/`, `dilators/`, `domain/`).

## The small kernel (`UnitKernel/`)

The library `UnitKernel` states the rules of the foundations of Unit as
mutually inductive judgements, independently of the checker:
`ValidContext`, `ValidSegment`, `IsType`, `HasType`, `TyEq` and `DefEq`, with
level entailment for a join-semilattice with an inflationary successor
(`LvLe`). It covers universes, Π, Σ, identity types with `J`, products over
levels and constraints, `let`, strictly positive indexed data types with
splits, modules (instances are substitutions, and members keep their
identity) and records with fixed fields and derived members. Terms use de
Bruijn indices, and typing is in the style of Curry, as in the checker.

It is the specification for two goals that are not yet proved: that the
checker accepts only derivable judgements, and that the pure theory is
consistent (`Unit.Kernel.Consistent`: no element of the empty data type after
a valid context without hypotheses or constraints).
`UnitKernel/Examples.lean` checks the rules on small derivations, such as the
typing of a split and its computation rule.

## Building and checking

The checker is written in Haskell (GHC; the packages `base`, `containers` and
`directory`). The executable is called `seg`.

    cabal build
    ./run-tests.sh | diff tests.expected -   # the examples in examples/
    ./segc core all                # check the model (about 50 s)
    ./segc core changed            # after an edit: the changed files and their dependents
    ./segc sag/torsor all          # one of the sag/ developments (each under 10 s)
    ./segc sag/chatelet all        # Chatelet, descent, and finite projectivity
    ./segc sag/dialogue all        # DialogueTreesHeight (0.3 s)
    ./segc novikov all             # Novikov's consistency proof (0.02 s)
    (cd symmetry && python3 check.py --universe-tests)   # the Symmetry book (about 5 s)

`segc` starts a checking server that loads the development once and keeps
the results; `./segc core stop` stops it. Every declaration has a budget of
10 seconds. `tests.expected` records the current output: the failures of
`unfilled.seg` are intended (unfilled hidden arguments must fail on use);
`byDeps` in `locks.seg` fails because instances are not identified
through the dependencies of a definition.

The [adversarial checker audit](tests/audit/README.txt) records the
2026-11-01 duplicate-record-field soundness fix and partial/incremental
checking fixes. Its runners generate 345 language tests and compare five
driver scenarios with fresh full checks; sources and diagnostics are
retained in their JSON reports. Run them with
`python3 tests/audit/run.py --out /tmp/unit-audit-language` and
`python3 tests/audit/driver.py --out /tmp/unit-audit-driver`.
