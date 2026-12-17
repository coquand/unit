# Section 4 of the paper, in Unit

Paper: *There are more groups in the next universe* (Bezem, Coquand,
Dybjer, Escardó). TypeTopology companion: `Groups.MoreGroupsArticle`.
Names are given at level `l`; `F[l]` is the file `F.seg`.

| Paper | Unit | File | TypeTopology |
|---|---|---|---|
| Def 4.1 (well-order) | `Notions[X,R].IsWellOrder` (`PropValued`, `WellFounded`, `Extensional`, `Transitive`) | WellOrder | `is-well-order` |
| Def 4.1 (ordinal) | `Ordinal`, `car`, `lt`, `wo` | OrdinalType | `Ordinal`, `⟨_⟩` |
| claim underlying-type-is-set | `car-set` (from `Notions.set`) | OrdinalType, WellOrder | `underlying-type-is-set` |
| claim being-well-order-is-prop | `Notions[X,R].wo-prop` | WellOrder | `being-well-order-is-prop` |
| Def 4.2 (ordinal equivalence) | `Univalence.oeq`; across universes `HetEquiv[l,k].oeq` | Univalence, HetEquiv | `_≃ₒ_` |
| Def 4.3 (simulation) | `Maps[X,R,Y,S].IsSimulation` | OrderMaps | `is-simulation` |
| claim simulations-compose | `SimComp.comp`, `le-trans` | OrderMaps, Simulations | `⊴-trans` |
| claim simulations-compose (2) | `Maps.oe-sim` | OrderMaps | `order-equivs-are-simulations` |
| Lemma 4.4 | `AtMostOne[a,b].agree` | Simulations | `at-most-one-simulation` |
| Lemma 4.4' | `oe-prop` | Univalence | `≃ₒ-is-prop-valued` |
| Lemma 4.5 | `idtoeqo-equiv` (inverse `ua-ord`) | Univalence | `UAₒ` |
| Lemma 4.5' | `ordinal-set` | Univalence | `the-type-of-ordinals-is-a-set` |
| Lemma 4.5'' | `ordinal-locally-small` | Univalence | `the-type-of-ordinals-is-locally-small` |
| claim lower-set-inclusion | `down`, `Down[a,x].incl`, `Down[a,x].incl-sim` | LowerSet | `segment-inclusion`, `segment-inclusion-is-simulation` |
| Lemma 4.6 | `iterated` | LowerSet | `iterated-↓` |
| Lemma 4.7 | `down-lc` | LowerSet | `↓-lc` |
| Theorem 4.8 | `OO`, its order `lhd` | OrdinalOfOrdinals | `OO`, `⊲-is-well-order` |
| Lemma 4.9 | `lhd-small`, `lhd-resize` | OrdinalOfOrdinals | `⊲-is-equivalent-to-⊲⁻` |
| Lemma 4.10 | `AsLowerSet[a].oe` | OrdinalOfOrdinals | `ordinals-in-OO-are-lowersets-of-OO` |
| Theorem 4.11 | `burali-forti` | BuraliForti | `Burali-Forti` |
| Lemma 4.12 | `Transfer[X,b,e,r].ordinal`, `.oe` | Transfer | `transfer-structure` |
| Lemma 4.12' | `Transfer.oe-map` (refl) | Transfer | (refl) |
| Theorem 4.13 | `ordinal-large` | Large | `the-type-of-ordinals-is-large` |

Differences from TypeTopology:

- **Ordinal univalence (Lemma 4.5).** There is no structure identity principle. The map `ua-ord` comes from induction on equivalences, and the orders become equal by propositional univalence. Local Hedberg with the proposition-valued relation `oeq` then gives that `Ordinal` is a set. The equivalence follows because both sides are propositions with maps both ways.
- **Theorem 4.8 is not lifted.** There is no `Lift` of ordinals. Burali–Forti uses irreflexivity of the order of the ordinals of `U l+`, which is Theorem 4.8 one universe up. Lemma 4.10 and Lemma 4.12 state their order equivalences across universes with `HetEquiv`.
- **Order equivalence.** As in TypeTopology, it is an equivalence that preserves the order, whose inverse (`sec` of the bi-invertible map) also preserves the order. Being an equivalence is a proposition by `sag/em/EquivProp`.
