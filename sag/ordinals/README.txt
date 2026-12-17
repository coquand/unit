Ordinals in Unit: Section 4 of "There are more groups in the next
universe" (Bezem, Coquand, Dybjer, Escardo), items 4.1 to 4.13, after
TypeTopology's Ordinals.* (Notions, Type, Maps, Equivalence,
OrdinalOfOrdinals, BuraliForti, WellOrderTransport).

Theory parameters: univalence and replacement (images, surjections), as in
sag/; function extensionality and propositional univalence are derived
(FunExtUA, Axioms).  No new axioms.  Replacement is not used by the
ordinals themselves; it is only part of the Theory segment.

Levels.  The ordinals of U l form Ordinal : U l+.  The ordinal of ordinals
OO : Ordinal of U l+ (Theorem 4.8); Burali-Forti uses Theorem 4.8 one
universe up (irreflexivity of the order of ordinals of U l+).  Orders of
U l are read in a higher universe by eta-expansion (Unit's cumulativity
is for types, not under products); HetEquiv compares ordinals of two
universes.

Files (import order)
  Acc           accessibility (indexed family Acc), inv, eta, Acc x a proposition
  AccInd        induction on Acc into a family at any level j
  WellOrder     Definition 4.1: PropValued, WellFounded, Extensional,
                Transitive, IsWellOrder; irreflexivity; the carrier is a
                set; being a well-order is a proposition
  OrdinalType   Ordinal, car, lt, wo; car-set
  OrderMaps     order preserving maps, initial segments, simulations
                (Def 4.3), order equivalences OE (Def 4.2); identity,
                inverse, composite; order equivalences are simulations;
                simulations compose
  Simulations   Lemma 4.4 (AtMostOne.agree); le, le-trans
  Univalence    oeq (Def 4.2), oe-prop (Lemma 4.4'), idtoeqo, ua-ord,
                idtoeqo-equiv (Lemma 4.5), ordinal-set, ordinal-locally-small
  LowerSet      down a x, the inclusion simulation, iterated (Lemma 4.6),
                down-lc (Lemma 4.7)
  HetEquiv      oeq between ordinals of U l and U k
  OrdinalOfOrdinals  lhd, OO (Theorem 4.8), lhd-small / lhd-resize
                (Lemma 4.9), AsLowerSet.oe (Lemma 4.10)
  BuraliForti   burali-forti (Theorem 4.11)
  Transfer      Resizable, Transfer.ordinal / .oe (Lemma 4.12), oe-map (4.12')
  Large         ordinal-large (Theorem 4.13)
  OrdinalsMain  the interface: Ordinal, ordinal-set, ordinal-locally-small,
                ordinal-large
  linked: Base Prelude Paths Axioms FunExtUA (core), Replacement Truncation
  SmallProp (replacement), Quotient (projective), EquivProp (em)

Main statements
  Univalence[l].idtoeqo-equiv a b   (a = b) -> (a =o b) is an equivalence
  OrdinalOfOrdinals[l].OO           the ordinal of ordinals of U l
  BuraliForti[l].burali-forti       no a : Ordinal with a =o OO
  Large[l].ordinal-large            Ordinal is not l-small

Check (from unit/):   ./segc sag/ordinals all
  25 modules, 476 declarations, 0 failed, 0.05 s.
