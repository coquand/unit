sag/free-words: Section 7 of "There are more groups in the next universe"
(the free group by words, reduction and Church-Rosser), in Unit.

Following TypeTopology's Groups.Free, Groups.Type, Groups.Large,
Relations.ChurchRosser, Relations.SRTclosure and UF.Size, translated rather
than transliterated.  Independent of sag/freegroup (the colimit
development).  No new axioms: everything rests on the Theory parameters
univ / images / surjections of All.seg (fe and propUA are derived there).

Check:  ./segc sag/free-words all     (from unit/)

Overview
--------
A word over A is a list of letters pos a / neg a (no decidable equality on
A is assumed).  One-step reduction s |> t deletes a factor x x^-1.  The
Church-Rosser lemma for |> is proved by induction on the two prefixes; a
general Church-Rosser module turns it into "~-related words have a common
|>* reduct".  The free group is FA/∾, where ∾ is the truncation of ~, and
the quotient comes from replacement (sag/projective/Quotient), so it lies
in the universe of A: for A : U l+ the free group is in U l+ directly.
For A : U l+ locally small, a redex-chain description in U l of the fibres
of eta shows that eta is an l-small map; size contravariance then gives
the large group of Theorem 7.20.

Files (in import order)
-----
Lists.seg       Plus, List, Dec; append and its laws; heads, tails
Closure.seg     n-fold iteration of a relation, reflexive-transitive and
                equivalence closures, maps of closures, the general
                Church-Rosser lemma (Relations.ChurchRosser)
Words.seg       letters, words, eta0, |>, Lemma 7.4, Theorem 7.5, Lemma 7.6
                instance, Lemma 7.7, congruence of append and finv
Groups.seg      Definition 7.1: groups; the axioms are a proposition
Homs.seg        Definition 7.1: homomorphisms (preserve unit and inverse),
                isomorphisms, between groups of two universes
Size.seg        fibres, embeddings, size contravariance
FreeGroup.seg   FA/∾ with its group structure, eta, Lemma 7.8
Universal.seg   Lemma 7.9 (targets in any universe U k)
Eta0.seg        Lemma 7.3: eta0 embedding, decidable fibres, any size
Good.seg        Definition 7.2: record GoodFree
Theorem710.seg  Theorem 7.10
Reduction.seg   small identity on words, Definition 7.12, Lemmas 7.13-7.15,
                Proposition 7.16, Theorem 7.17 (= 7.19 here), Lemma 7.18
GroupCopy.seg   Theorem 7.19' (group structure transported along Y = <G>)
FreeMain.seg    interface and Theorem 7.20

Main statements
---------------
Levels: Groups[l].Group : U l+ is a group with carrier in U l.

  Words[l].Words[A].church-rosser (s t0 t1 : FA) (d0 : Step[s,t0])
      (d1 : Step[s,t1]) : C.Meet t0 t1                          (Thm 7.5)
  Eta0[l,j].Eta0[A].embedding / decidable / any-size           (Lemma 7.3)
  Universal[l,k].Universal[A,G,f].universality
      : isContr ((h : Q -> G.C) * (isHom h * ((a : A) -> h (eta a) = f a)))
                                                                (Lemma 7.9)
  Theorem710[l].FreeGroupExists[A].good : Good[l,l].GoodFree[A] (Thm 7.10)
  Reduction[l].Reduction[A,ls].good : Good[l+,l].GoodFree[A]   (Thm 7.17)
      for A : U l+, ls : Replacement[l,l+].LocallySmall A
  GroupCopy[j,k].GroupCopy[G,Y,e].iso : Homs[j,k].Homs[group,G].Iso (7.19')

  FreeMain[l]:
    Iso (G : Groups[l].Group) (F : Groups[l+].Group) : U l+
    free-group (A : U l+) : Groups[l+].Group
    free-group-good (A : U l+) (ls : Replacement[l,l+].LocallySmall A)
      : Good[l+,l].GoodFree[A]
    large-group (A : U l+) (setA : isSet A)
      (ls : Replacement[l,l+].LocallySmall A)
      (large : Replacement[l,l+].Small A -> Empty)
      : (F : Groups[l+].Group) * ((G : Groups[l].Group) -> Iso G F -> Empty)
                                                               (Thm 7.20)

Simplifications relative to TypeTopology
----------------------------------------
- Letters are a data type pos a | neg a instead of 2 x A.
- One-step reduction is a record Step (u, v, x, src, tgt).
- One lemma (MapIter / ConvMap: a map sending steps to steps preserves
  chains) replaces the separate iteration lemmas for append and finv.
- Quotients come from replacement, so the free group on A : U l+ is in
  U l+ without resizing: Theorems 7.17 and 7.19 have the same proof
  (Reduction.good), and Lemma 7.18 is proved but not needed for them.
- The generator predicate says "a chain from s ends at a one-letter
  positive word" (IsEta), so it needs no small identity on words, and the
  auxiliary relation ▶ of TypeTopology is not needed: a step is the
  contraction of a redex and conversely (step-of-redex, redex-of-step).
- Lemma 7.3 by encode-decode: the fibre over eta0 b is a retract of a
  singleton.
- Universality is a level-polymorphic field ([k]) of the record GoodFree.
