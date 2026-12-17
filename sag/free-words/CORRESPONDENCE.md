# Section 7: paper item -> Unit name -> file -> TypeTopology name

Abbreviations: `W = Words[l].Words[A]`, `FR = FreeGroup[l].FreeGroup[A]`,
`RD = Reduction[l].Reduction[A,ls]` (A : U l+).

| Paper | Unit name | File | TypeTopology |
|---|---|---|---|
| Def 7.1 group | `Groups[l].Group` (fields `C`, `mul`, `axioms`; accessors `set assoc e unitl unitr inv invr invl`) | Groups.seg | `Group`, `group-axioms` |
| claim group-data-unique | `group-axioms-prop` | Groups.seg | `group-axioms-is-prop` |
| Def 7.1 homomorphism | `Homs[l,k].Homs[G,H].isHom`, `isHom-prop` | Homs.seg | `is-hom` |
| homs preserve unit / inverses | `Homs.Hom[f,h].unit`, `.inverse` | Homs.seg | `homs-preserve-unit`, `homs-preserve-invs` |
| Def 7.1 ≅ | `Homs[l,k].Homs[G,H].Iso` | Homs.seg | `_≅_` |
| Def 7.2 | `Good[l,j].GoodFree[A]` | Good.seg | `good-freely-generated-group-exists` |
| Lemma 7.3 | `Eta0[l,j].Eta0[A].embedding` | Eta0.seg | `η-is-embedding` |
| Lemma 7.3' | `Eta0.decidable` | Eta0.seg | `η-is-decidable` |
| Lemma 7.3'' | `Eta0.any-size` (via `dec-prop-small`) | Eta0.seg | `η-has-any-size` |
| words, ▷ | `W.FA`, `W.eta0`, `W.red`, `W.Step` | Words.seg | `FA`, `η`, `_▷_` |
| Lemma 7.4 | `W.church-rosser-lemma` | Words.seg | `Lemma[Church-Rosser]` |
| Thm 7.5 | `W.church-rosser` | Words.seg | `Theorem[Church-Rosser]` |
| Lemma 7.6 (general) | `Closure[l].Closure[T,R].ChurchRosser[cr].from-conv` | Closure.seg | `Relations.ChurchRosser.from-∿` |
| Lemma 7.6 (instance) | `W.CR.from-conv` | Words.seg | `Lemma-7-6` |
| Lemma 7.7 | `W.irreducible`, `W.eta0-conv` | Words.seg | `η-irreducible`, `η-identifies-∿-related-points` |
| claim words-pre-group | `W.app-conv`, `W.finv-right`, `W.finv-left`, `W.finv-conv` | Words.seg | `◦-cong-∿`, `finv-right-∿`, `finv-left-∿`, `finv-cong-∿` |
| claim free-group-structure | `FR.group`, `FR.eta`, `FR.mul-beta`, `FR.inv-beta` | FreeGroup.seg | `𝓕`, `ηᴳʳᵖ`, `·-natural`, `inv/-natural` |
| ∾ | `FR.Rel` | FreeGroup.seg | `_∾_` |
| Lemma 7.8 | `FR.eta-embedding` | FreeGroup.seg | `η-free-group-is-embedding` |
| Lemma 7.9 | `Universal[l,k].Universal[A,G,f].universality` | Universal.seg | `extension-to-free-group-uniqueness` |
| Thm 7.10 | `Theorem710[l].FreeGroupExists[A].good` | Theorem710.seg | `Lemma[free-groups-from-general-set-quotients]` |
| claim small-identity-on-words | `RD.EqX`, `RD.from-EqX`, `RD.to-EqX`, `RD.EqFA`, `RD.from-EqFA`, `RD.to-EqFA` | Reduction.seg | `_＝[X]_`, `from-＝[X]`, `to-＝[X]`, `_＝[FA]_`, … |
| Def 7.12 | `RD.redex`, `RD.reduct`, `RD.Chain`, `RD.chain-reduct` | Reduction.seg | `redex`, `reduct`, `redex-chain`, `chain-reduct` |
| (▶ ↔ ▷) | `RD.step-of-redex`, `RD.redex-of-step` | Reduction.seg | `▶-gives-▷`, `▷-gives-▶` |
| Lemma 7.13 | `RD.chain-it` | Reduction.seg | `chain-lemma→` |
| Lemma 7.13' | `RD.it-chain` | Reduction.seg | `chain-lemma←` |
| Lemma 7.14 | `RD.generator : FA -> U l` | Reduction.seg | `generator-is-small` |
| Lemma 7.14' | `RD.Generated : FA -> U l` | Reduction.seg | `∥∥-is-small` |
| Lemma 7.15 | `RD.fibrel-prop` | Reduction.seg | `Lemma-7-15` |
| Lemma 7.15' | `RD.fibrel-generated` | Reduction.seg | `Lemma-7-15'` |
| Prop 7.16 | `RD.eta-small` | Reduction.seg | `ηᴳʳᵖ-is-tiny` |
| Thm 7.17 | `RD.good`, `FreeMain[l].free-group-good` | Reduction.seg, FreeMain.seg | `Theorem₁[large-free-groups-from-set-quotients]` |
| Lemma 7.18 / 7.18' / 7.18'' | `RD.doteq-conv`, `RD.conv-doteq`, `RD.rel-equiv-doteq` | Reduction.seg | `≏-gives-∿`, `∿-gives-≏`, `∿-is-equivalent-to-∥≏∥` |
| Thm 7.19 | `RD.good` (same as 7.17: the quotient is already in U l+) | Reduction.seg | `Theorem₂[free-groups-of-large-locally-small-types]` |
| Thm 7.19' | `GroupCopy[j,k].GroupCopy[G,Y,e].group`, `.iso` | GroupCopy.seg | `group-copy` |
| size contravariance (Lemma 2.3) | `Size[l].Contravariance[A].size-contravariance` | Size.seg | `size-contravariance` |
| Thm 7.20 | `FreeMain[l].large-group` | FreeMain.seg | `large-group-with-no-small-copy` |

Not done: Corollary 7.11, Theorem 7.21, Corollary 7.22, Remark 7.23 (out of scope;
7.21 needs the ordinals of worker A as the set A).
