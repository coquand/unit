# Telescope embeddings in Unit

The [normalisation model over embeddings](embedding/README.md) is
checked by running `python3 embedding/check.py` from `unit/cocan`.
Its [entry point](embedding/All.seg) goes through the section,
reification, decidable equality and injectivity of Π.

This page explains the underlying category and the standalone product
construction. Run `seg CheckEmbeddings.seg` to check these lemmas
together with the [prefix model](All.seg), in which the maps between
telescopes are only the iterated projections. Both models use the same
parameters for univalence, images and surjectivity, with the standard
Unit checker and no strict propositions.

This development follows the category of telescopes in §2.1 of
Thierry Coquand's [*Reduction free normalization for a proof-irrelevant
type of propositions*](https://doi.org/10.46298/LMCS-19%283%3A5%292023)
(LMCS, 2023), referred to here as `cocan1`.
We can keep the arrow into the base and restrict an entire
computability structure by precomposition. Each action requires a
commuting triangle. Only the proof that it commutes is irrelevant.

## Which arrows?

For an embedding h from Y to X, h.1 sends indices in X to indices in Y.
The newest variable has index zero. Composition `o Z Y X g h` denotes
h after g, with index action i ↦ g.1 (h.1 i).

* [EmbBase](EmbBase.seg) stores the index map, the substitution in M,
  and ordinary propositional truncation of a derivation relating them.
  Identity, projection, lifting and composition compute on both fields.
  For the convenience of using functions on Nat we prescribe the tail
  h.1 (length X + i) = length Y + i. The map is strictly increasing.
* [EmbVars](EmbVars.seg) proves that substitution acts on variables by
  this map. The extension law in M then determines the substitution
  uniquely from the indices. No faithfulness assumption on M is needed.
  [EmbSmall](EmbSmall.seg) uses this uniqueness to code the hom sets
  in V without an encoding of arbitrary model substitutions.
* [EmbLaws](EmbLaws.seg) proves the category laws, terminality, lifting
  laws, the projection square and the inclusion of prefix weakenings.
  [EmbSteps](EmbSteps.seg) verifies the presentation of §2.1 of cocan1.
  Every embedding admits a derivation by empty target, skip and keep.
  The converse construction recovers the arrow. Use
  `Induction.induction` for proposition-valued properties of embeddings.
* [EmbFinite](EmbFinite.seg) decides equality by checking the indices
  in scope. Distinct parallel maps remain distinct after precomposition.
  [EmbSyntax](EmbSyntax.seg) packages the precategory and proves
  cancellation for renaming raw de Bruijn terms of `TSyntax`. This
  last theorem concerns that syntax only.

## Why the slice works

A type point over (X,A) consists of (Y,B), an embedding r from Y to X
and a path B = A[r]. A step over g from Z to Y must exhibit the triangle
t = r ∘ g. [EmbSlice](EmbSlice.seg) checks this on index maps. The
extensionality theorem upgrades it to equality of embeddings when needed.

In [EmbStructure](EmbStructure.seg), maps of slices act on the point
and preserve triangles. The local term, its representative and the type
of its witness stay in place. Consequently `res-id` and `res-o` are
both `refl`, including the action laws. For concrete embeddings
`restrict-id` and `Restrict.law` use a single congruence on the map of
slices. Agreement on indices in both proofs is by reflexivity.

[EmbArgs](EmbArgs.seg) makes the base arrow part of an argument x at Z.
To apply a function at r from Y to X, [EmbPi](EmbPi.seg) asks for a
factorization g from Z to Y with base(x) = r ∘ g. Restricting the
function changes only the factorization. The result remains in B(Z,x),
so the proof of naturality needs no transport of values. The product
has a small code. Its restriction laws and naturality of evaluation
hold by ordinary equalities. [EmbIso](EmbIso.seg) proves β and η for
the equivalence between stable bodies and natural sections of this
product. These results work for an arbitrary small family B with an
action along argument steps.

Two checks exercise the places where thinness might have mattered.

1. [EmbExample](EmbExample.seg) takes the two embeddings from a
   two-Boolean telescope to a one-Boolean telescope. The constant true
   and its witness are identical in both inputs. A stable body with
   representable codomain returns the base arrow. After abstraction
   and application, `separates` proves that its two outputs differ.
2. [EmbGeneric](EmbGeneric.seg) represents index i by `gsb gq (gwk i)`.
   It renames i by the given embedding and uses prefix weakening only
   to denote the resulting single variable. [EmbBinder](EmbBinder.seg)
   proves the step between reflected generic arguments along the lifted
   embedding. The body equation `ReadBody.Body.Under.law` follows by
   applying stability to this step, as in the binder calculation of
   Lemma 2.1.

## From the slice to normalisation

In the [glued model](embedding/GluedSorts.seg), context actions
compose along commuting triangles. The [product](embedding/PiFibre.seg)
specialises the slice construction to a codomain determined by
application in the model. Its members retain the equation with that
application. [Representable](embedding/Representable.seg) checks
that the distinction between parallel embeddings survives in the
glued model itself.

See the [proof guide](embedding/README.md) for the universe and Boolean
constructions, the precise reification theorem and its scope.
The [prefix model](All.seg) gives a second proof, for comparison.
