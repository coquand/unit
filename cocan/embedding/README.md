# Normalisation over telescope embeddings

[Mathematical account (PDF)](../../doc/cocan1-embeddings.pdf)

[All.seg](All.seg) constructs the glued model over **all order-preserving
telescope embeddings** and applies initiality to it. The theory is the
bounded Ehrhard calculus of explicit substitutions, with
dependent products, two Tarski universes and dependent elimination for
the two-element type. The proof takes univalence and replacement as
parameters. It does not require strict propositions.

The directory [cocan](../) also contains a [prefix model](../All.seg), a
normalisation proof in which the maps between telescopes are only
the iterated projections.

## Checking the proof

From `unit/cocan`, run

```sh
python3 embedding/check.py
```

[check.py](check.py) looks for the standard Unit executable on PATH or
in a local Cabal build. Set `SEG` to select a particular executable.
Unit resolves imports in one directory. The script makes a temporary
directory of symbolic links, taking each module from this directory
when present and otherwise from [cocan](../). It then runs `seg All.seg`
on that collection. It does not generate proof terms or alter the sources.

There are two other entry points. Run `seg All.seg` directly
in `cocan` for the prefix model, or `seg CheckEmbeddings.seg` for that
model together with the [standalone embedding lemmas](../EMBEDDINGS.md).

## The result

In `Cocan.Norm`, the section of the projection from the glued model
gives a representative of every type and term of the term model.

| Source | Checked result |
| --- | --- |
| [GModelInst](../GModelInst.seg) | `gModel` supplies every field of the Ehrhard model at the two universe levels. |
| [Section](../Section.seg) | Initiality gives the section. Uniqueness identifies its composite with projection with the identity. |
| [Reify](../Reify.seg) | `thm41-ty` and `thm41-tm` prove that the expressions returned by reification denote the given type and term. |
| [Decide](../Decide.seg) | `decTy` and `decEl` decide equality of types and of terms at a given type, with soundness and completeness proofs. |
| [PiInjective](PiInjective.seg) | `reify-pi` computes the representative of a dependent product. `cor44` gives injectivity of Π, including its dependent codomain. |
| [Long](Long.seg) | Reification is idempotent on denoting inputs. `reify-lam` computes the annotated abstraction, and `reify-function` gives the outer λ for every function by η. |

The first four files are shared with the prefix proof. Their imports
here refer to the embedding model. This makes the change of base
independent of the final argument from initiality.

**Scope.** As in the prefix model, [EmbPoints](EmbPoints.seg)
defines a representative by an expression and its denotation.
An independent inductive grammar of long normal and neutral forms and a
proof that reification commutes with syntactic renaming of all annotated
expressions are further results of *cocan1* outside this construction.
The proof of naturality of **reflection** is part of the model.

## Where the embeddings matter

An embedding `h : Y → X` tells us which variable in Y represents each
variable in X. For example, take X with one Boolean and Y with two.
The two projections give the same substitution into the empty context.
Can the glued model distinguish them?

[Representable](Representable.seg) puts the family Hom(–, X) over the
empty context. Restrict its generic point along h. The second component
of the result recovers h, as proved by `At.faithful`. In the Boolean
example, `same` identifies the underlying substitutions and `distinct`
separates the two glued points. This test uses the very same `gres`
as the proof of normalisation.

1. [Seed](Seed.seg) imports the [embedding category](../EMBEDDINGS.md).
   [EmbTel](EmbTel.seg) proves that each endomorphism is the identity
   using strict increase and the prescribed tail of the index map.
   This permits the identity law for the action at a fixed telescope.
   General parallel embeddings can differ. The iterated
   projections are useful for writing the variable at the renamed index
   as [q under a weakening](../EmbGeneric.seg).
2. [GluedSorts](GluedSorts.seg) makes the triangle explicit in
   `CActO`. A point over a type remembers its arrow into the base.
   A step in the slice must commute with that arrow. In `stot-eq` and
   `etot-eq`, the two maps of slices have a common action on indices.
   This is what makes the comparison valid for parallel arrows.
3. [PiFibre](PiFibre.seg) stores the embedding with each argument.
   A value consists of a member of the codomain fibre and a proof that
   its term is the required application. [PiAction](PiAction.seg)
   restricts a table by composing the argument's embedding.
   [Quotation](PiIface2.seg) applies the function to the reflected
   variable, while [reflection](PiIface3.seg) uses application.
   The [β](PiIso5.seg) and [η](PiIso6.seg) laws are proved in the
   glued model.
4. [PiFibreLift](PiFibreLift.seg) proves smallness of the product
   for lifted structures. [PicNat](PicNat.seg) and [LfPic](LfPic.seg)
   handle substitution and lifting of product codes.
   [N2Struct](N2Struct.seg), [IfLaws](IfLaws.seg) and
   [IfNatG](IfNatG.seg) give the Boolean structure, computation
   and substitution for the dependent eliminator.
