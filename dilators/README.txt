Dilators, constructively (Girard, Proof Theory and Logical Complexity, ch. 8-9)
================================================================================

dilator.seg   pre-dilators on the category of finite ordinals with strictly
              increasing maps (written as words over {o, i}); the normal form
              theorem (least supports, the trace); denotations at a decidable
              linear order and their order; well-foundedness by accessibility
              for Id, 1, D + E, D . E and the polynomial dilators; 2^X and the
              pre-dilator 2^D, up to epsilon_0 and the Howard ordinal;
              morphisms, connected components (9.1.5-9.1.7) and kinds
              (9.1.10-9.1.11).
ordinal.seg   Wainer: the slow growing hierarchy collapses the Hardy hierarchy
              one level down (function extensionality as a module parameter,
              for the last statement only).
jfunctor.seg  the functor J of Paeppinghaus (Aguilera-Freund-Weiermann, APAL
              2026, section 4) on the trees of level Omega: J by structural
              recursion (so total; Prop. 4.4 by definition), the order of
              Brouwer trees, Lemma 4.5 (monotonicity, J(D+E,g) = J(E,J(D,g)))
              and Lemma 4.6 (d, e under 0 < g).  No axioms.
separation.seg  the priority coordinate i(sigma) of a trace point (Girard
              8.4.10-8.4.11, Definition 3.9 of the APAL paper): existence,
              the comparison theorem, uniqueness; Lemma 3.10 (two trace
              points of a connected dilator).  Imports dilator.seg.

flower.seg    flowers (Girard 9.2): the definition at the finite level
              (D1 sends initial segments to initial segments), Id, 1 and
              1 + F; 9.2.2 (denotations do not depend on the last
              parameter), 9.2.4 (i) (x < F(n) iff its support is inside
              n), and 9.2.5 in both directions (a flower has sigma(0) =
              n - 1; conversely, for a monotone connected F without
              constant trace points, sigma(0) = n - 1 everywhere gives a
              flower, by Lemma 3.10), and 9.2.6 (i) (F = F(0) + F' with
              F'(0) = 0 and F' a flower).  Imports separation.seg.  Plan for 9.2-9.6 and 9.A: PLAN-LAMBDA.md.

The note doc/dilators-constructive.pdf follows these files.

Check from the repository root:
  (cd dilators && "$(cabal list-bin exe:seg)" dilator.seg)   1344 declarations
  (cd dilators && "$(cabal list-bin exe:seg)" ordinal.seg)     51 declarations
  (cd dilators && "$(cabal list-bin exe:seg)" jfunctor.seg)    65 declarations
  (cd dilators && "$(cabal list-bin exe:seg)" separation.seg)  1561 declarations (with dilator.seg)
  (cd dilators && "$(cabal list-bin exe:seg)" flower.seg)     1753 declarations (with dilator.seg, separation.seg)
