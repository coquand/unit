classical-sst in Unit (sag/classical-sst)
================================================

Source: github.com/ulrikbuchholtz/classical-sst (AnTT, 122 files, ~19.7k
lines): semi-simplicial types with type-valued fillers from choice, and
the universe as a complete semi-Segal SST.  Its two axioms are
Prim.Axiom.ac (choice for set-indexed families of sets) and sst.Classical.sc
(every small type is merely covered by a small set).

Mathematical account: ../../doc/sst-universe.pdf (source in the same directory).
The paths under sst-negative/ in the historical notes refer to earlier
prototypes. All the files needed for checking are in this repository.

Check (from unit/):   ./segc sag/classical-sst all
Result (22 December 2026): 135 modules, 0 failed, 24 s (declaration count: see audit).
Audit (from sag/classical-sst/): with seg = $(cd ../.. && cabal list-bin exe:seg),
  cat *.opens > /tmp/all.opens ; $seg All.seg --opens /tmp/all.opens
every listed declaration opens exactly its list: 5065 entries (supply 40,
moves 93, proposition21 406, finite 50, iteration 147, comparison 264,
refinement 620, columns 479, universe 229, second 522, columns2 519,
horn 538, display 1158). All 8175 declarations passed (43 s for the
audit run, 28 s for --opened).  The six further lines matching ':' in the
.opens files are comments.  The tool skips an entry
naming no declaration, so after renaming check that the number of OPENS
lines equals the number of entries.  refresh_opens.py LOG (LOG from
$seg All.seg --opened) keeps the passing entries, regenerates the failing
ones, drops the stale ones and adds new declarations for given prefixes
(prefix=file.opens) or renames (old=new); read every regenerated list
against the text before keeping it.  (It regenerates the two entries
ColumnsStep...Display.Full.path/theorem at every run, its suffix match being
ambiguous there; the audit itself accepts them.)

Theory: univalence and the two parts of replacement, fe and propUA derived,
as in every sag/ directory.  Segment Cl has the two axioms of classical-sst
as parameters, at every level:

  ac : [l] Hyp[l].Ac     sc : [l] Hyp[l].SC

and derives lem (Diaconescu) and actype (choice with arbitrary values).

The universe as a complete semi-Segal category
-----------------------------------------------
The main declaration is Theory.Cl.Main[l].universe-category in Main.seg.
Its type is Segal.Run.Cat for the classical Columns run at level l+.
It consists of a compatible sequence X of finite classifiers, the proof
that seg n is an equivalence on X at height n+2 for every n, and the
proof that the type of neutral arrows into each vertex is contractible.
Main.universe-category-base identifies the first projection with
Main.columns-universe by reflexivity. Both laws concern this one SST.

In the same module, columns-interpretation identifies the edges A -> B
of the universe with functions from A to B. Over f, h, g the triangles
are paths g o f = h under those same identifications. At the next level
columns-higher-hom proves that the hom from Top to U l cannot be a set.
The types themselves are a retract of that hom, and the two loops of
Bool given by identity and negation act differently on true.

There is no extra hypothesis of a supply, a comparison of masks or a
horn filler in Main. ClassicalSupply.theorem supplies the operation.
The general proof in ColumnsUniverse.seg takes excluded middle and the
operation as parameters. Main instantiates both in Cl. It uses neither
a sequential colimit nor a suspension. The classifier is the ordinal
version of Columns described below. The separate comparison with
standard Reedy telescopes reaches BoundaryTo2. There is no identification
with AnTT's Tag encoding or its colimit types in this development.

How to read the proof of the Segal law
---------------------------------------
1. UniverseRows, DisplayMasks, DisplayElements. Group the displayed
   tower into pairs of extensions. At stage 2q+1 the next two families
   are the universe relation and its elements. DisplayElements.actual
   identifies the paired recursion with Universe.universe. The elements
   of a boundary decompose into the older elements and one slot per
   ordinal face. Face.lower describes the older part of restriction.
   Face.One.square compares a slot after restriction with the slot at
   the composite face, including transport along Face.lower.

2. VertexSlots, FirstReads, DisplaySmall. FirstReads.comparison relates
   the actual first read to evaluation at vertex 0. FirstReads.preserves
   handles any face preserving that vertex. DisplaySmall.At.fibre gives
   a code in U l for each fibre, using finite products of small types.

3. DisplayTags, DisplayPairs, DisplayEdges, DisplayInduction. Keep the
   faces through the distinguished vertex, either 0 or 1. Evaluation of
   their displays at vertex 0 is an equivalence (checkpoints). In the
   induction step, adjoining the distinguished vertex pairs each omitted
   lower face with one retained upper face. Every other face needed by
   this upper cell is fixed. The previous checkpoint and functionality
   contract each pair, and the pairs can be removed independently.

4. FacetFibre and UniverseFill. Fix a horn opposite 1. Over a first read,
   its displayed values are contractible by the checkpoint. The fibre
   for the upper cell splits into those values and one value of the
   missing relation. FreshFacet.FreshPair then contracts the missing
   relation and upper relation together. This gives Stage.theorem.

5. FacetTest, FacetTransfer, MaskTransport, MaskStep, MaskLabels.
   Number the slots by ordinal maps before transporting the horn
   condition along the configuration path. The path changes the ordinal
   map only by the two size equations (MaskLabels.law). This avoids
   comparing two enumerations of the complement of the missing facet.
   For the upper family, reuse ColumnsTriangles.StepRead at variable
   height. The retained slots in ordinary rows are precisely the slots
   through 01 together with d0.

6. ColumnsUniverse.horns applies the transfer and the path between the
   two recursions. Horn.semi-segal gives all-heights by decalage.
   Segal.Low reads the edges and triangles from height 2 of X, so
   ColumnsE2.columns-complete applies directly. Main packages the result.

The detailed development notes below retain earlier plans and intermediate
checks. The status and counts above refer to the current files.

Files:
  Connected   sst.Base.Truncation + sst.Base.Connected: the set truncation
              as the quotient by "merely equal" (no HIT), components are
              connected, maps from a connected type into a set are constant.
  Hyp         sst.Hyp: Ac, ACtype, SC; Ac + SC -> ACtype, ACtype -> SC,
              ACtype -> Ac, lem gives decidable equality on sets.
  Toolkit ... Descent: the HIT-free descent criterion (Theorem 5.1 of
              negative.tex), see the last two sections.
  links       core (Base Prelude Paths Axioms FunExtUA), replacement
              (Replacement Truncation TruncationCombinators), projective
              (Quotient), godement (Logic Sets Maps Equivalence Discrete
              Diaconescu), pn (Equivalences), em (PiEquiv).

Why the original supply needed a new proof
---------------------------------------------
classical-sst uses two higher inductive types that are not truncations,
and Unit has neither:
  - suspensions (sst.Base.Acyclic: IsAcyclic A = isContr (Susp A));
  - sequential colimits (sst.Base.Sequential), used as DATA: the parameter
    type of the name supply is Sat_X = colim (Comp kappa_X, N.-), and the
    telescopes S(D s) of BlockSupply are colimits too.
Files using them: Base/{Absorbing, Acyclic, Blocks, ColimitFacts,
ColimitFamilies, Criterion, FiniteJoins, FiniteJoinsDec, Flattening,
Interchange, Orbit, Sequential, SuspColim}, BlockSupply/{Placement,
Telescope}, Choice/Saturation.

The rest of the library (Placement/*, Comparison/*, Cat/*) uses only
Placement.Supply.Operation, whose definition needs no HIT: adequacy of the
placement types, "paths descend off P", is stated by contractible fibres of
constant maps.  The recursion and the universe category use this operation as a
parameter. The classical instance is constructed below via descent.

Can the colimits be replaced by limits (Shulman's splitting)? No.
-----------------------------------------------------------------
Shulman (Idempotents in intensional type theory): a quasi-idempotent
(f, I : f o f ~ f, J : ap f (I c) = I (f c)) splits, and the splitting is
the limit (a : N -> C) * ((n : N) -> f (a (n+1)) = a n), built from Pi,
Sigma and Id only.  Conversely a split idempotent is quasi-idempotent.
The transitions here are idempotent up to a path: f = N. on C = Comp kappa_X
with pi : N.N.A = N.A (Sat_X), and f = - + B on the stages of S(d), with
B + B = B (nu).  But f has NO quasi-idempotence structure, for any I:

  Paths in Lab X are label-preserving bijections, and ap f sends h to
  1_N x h.  Let c in C, with A = |c| inhabited (X inhabited), c' = f c.
  - Naturality of I along a loop h of c' (an automorphism of N x A over X):
      I_c' o (1 x 1 x h) = (1 x h) o I_c'.
  - J at c: I_c' = 1 x I_c.  Hence I_c o (1 x h) o I_c^-1 = h for every
    automorphism h of N x A.
  - So k |-> I_c^-1 o k o I_c inverts 1 x - : every automorphism of
    N x (N x A) over X would be 1 x h for some h.  The transposition
    tau x 1 (swap 0 and 1 in the first factor) is not: applied to (0, m)
    it gives (1, m), while 1 x h gives (0, h m).
  The same argument with the swap of the two B summands of (A + B) + B
  rules out - + B.

So these idempotents do not split and the colimit is not a retract of C.
On fundamental groups it is the stabilisation Aut(A) -> Aut(N x A) -> ...
along g |-> 1 x g, and its acyclicity (the absorbing telescope) is a fact
about that stable group.  So the limit cannot replace the colimit.

The colimits ARE used negatively in another sense: only through maps out
(rec into Lab X, elim into propositions, maps into path types for
adequacy), never inspected.  One could ask for a universal cocone as an interface parameter.
Here the construction works directly with compatible sections and
proves their descent, with no universal cocone assumption.

The descent criterion without colimits: Section 4 of negative.tex
-----------------------------------------------------------------
The preceding note on choices of names (negative.tex) replaces sequential colimits by
inverse limits of maps out of the stages, and the joins by the finite
approximations J_r(P;Y).  Its Lemmas 4.1 and 4.2 are checked here, with no
new axioms (Theory parameters: univalence and replacement; fe derived) and
no HIT.  Index: J P n Y is J_{n+1}(P;Y) of the note.

  Toolkit        fib, WC, sigma-map, pair-path (sPath is an equivalence),
                 homotopy induction (HtpyInd, HtpyInd2), happly lemmas.
  Ext            one step J_r -> J_{r+1} for an arbitrary family of maps;
                 StepEquiv: the extension of an equivalence is one (eqind
                 and homotopy induction); Extension.Htpy: a homotopy of
                 maps which is coherent at the constants extends, with the
                 same coherence one level up.
  Approximation  tower, J, c; post (with post-const); Functor (post of a
                 composite); Products (Lemma 4.1, products indexed by a
                 type: u |-> \ k -> post (ev k) u is an equivalence); Split
                 (equation (4.1): J P (plus n (suc m)) Y ~ sum_a J P m
                 (fib c_n a), first component the prefix); restrict along
                 g : P' -> P, and Restrict.commute: post commutes with
                 restriction (prefix commutes by definition).
  Lifts          Lift P n Y D a (lifts of a through D) and lconst;
                 Display: J P n (sum D) ~ sum_a Lift P n Y D a, with first
                 component post pr (over); FamilyProducts: lifting through
                 prod_k D k is lifting through each D k (equivP), and the
                 pullback form lifts-equiv.
  Factorization  Lemma 4.2: factorization P Y n u : Factors P Y n (prefix u),
                 i.e. W, a weakly constant h : W -> Y, v : J P n W and
                 post h v = prefix u.

Homotopy pullbacks are covered in the form the note uses afterwards
(lifts through a product of families, lifts-equiv).  The comparison
J(A x_Z B) -> J A x_{J Z} J B for arbitrary maps A -> Z <- B would add
post of an equivalence; it is not written.

Theorem 5.1 of negative.tex: the descent criterion
--------------------------------------------------
Checked, with no new axioms (Theory parameters univ, images, surjections;
fe and propUA derived) and no HIT.  The general argument does not use the
classical segment Cl (ac, sc): Descent imports nothing from it.

Statement (Descent.Criterion.Path.theorem).  Let X : Nat -> U with
m i : X i -> X (i+1), a point x0 : X 0, star (i+1) = m i (star i), every
X i connected, and at every step one of the patterns (i) or (ii) of free
homotopies (Loops.Pattern).  For every path type Y = (z = z') the constant
map Y -> LimX X m Y = Lim_i (X i -> Y), bonding by precomposition, is an
equivalence.  Descent.Mere.theorem: the same when the point and the
patterns are only given merely (a truncation of Data), with X i connected
in the point-free form.

Files, in dependency order:
  Groupoid       path algebra: assoc, inverses, ap of composites and of
                 constants, conjugation conj and its laws, ap-null.
  Contr          retracts and equivalences of contractible types, sing-l,
                 HtpyIndL, the fundamental theorem of identity types (Fund),
                 fib-equiv-l, three (two out of three), equiv-contr,
                 isContr-prop.
  Limits         Lim S s V d over a shift; Sys: paths in Lim are limits of
                 paths; Fibres: fibres of a map of limits are limits of
                 fibres (the pullback rule); Orbits: Lemma 3.2.
  Towers         TLim over (Nat, suc); Rebond, Constant (L, ev0, const,
                 ev0-equiv), Interleave: the subsequence half of Lemma 3.1.
  Blocks         blocks D j k of a tower; PathTower (paths between two
                 points form a tower with blocks of the same length);
                 Lemma31: null blocks give a contractible limit.
  ReadLift       sst-negative/extra/ReadLift.seg, verbatim: the direction
                 of equality lifting used for Lemma 5.3.
  LiftMaps       lifts through maps of families; Htpy2; ConstLift; Edge:
                 the compatibility of the two null homotopies of Lemma 5.3.
  Loops          Ptd, Om, the patterns, Reduced binary maps, Evaluation:
                 M j, D j, Good, good0, step: Lemma 5.2.
  Null           Approximations.null: Lemma 5.3.
  TwoArguments   Lemma 4.3 (ported from sst-negative/Approx.seg).
  Ranks          prefixes and halving chains for the ranks.
  Realization    Lemma 5.4 (Lifted.realize: Real ... for each pattern).
  Descent        Theorem 5.1 (Step A: constants; Step B: evaluation) and
                 the mere form.

Corrections to the argument of negative.tex
-------------------------------------------
  Lemma 3.1   proved in the contractible form: if every composite of
              length >= b k from index k is null (with b monotone), the
              limit is contractible.  The proof contracts the limit and
              all its path towers (paths between two points again have null
              blocks); this needs transport of block indices.  The
              subsequence half is replaced by interleaving (Towers.
              Interleave): no reindexing of towers is needed.
  Lemma 3.2   proved as a retract of the product of the orbit limits.
  Lemma 5.2   M 0 must be pointed maps (Map_*), not all maps; only
              one-level loops are used; the corner coherence and lambda at
              M 1 are not needed.  Good is stated for every pointed Z, and
              the step uses a reduced binary map.
  Lemma 5.3   the product over nu in Q1 is superfluous.  The compatibility
              of the two null homotopies is LiftMaps.Edge: path induction
              on the agreement reduces it to a lift over a constant, where
              one of the two families is constant (ConstLift).
  Lemma 5.4   the 2N+1 halvings are done at once (halve (2N)); the point
              of V is post (comp sp) v; the lifted homotopies all come from
              one path (WCpath), and the point of A projects to * only up
              to a path.
  Theorem 5.1 the right translation in the fibre is replaced by path
              induction on y : z = z': R (z', y) : G (z', y) -> F, with
              rho u = R (ev u) (u, refl).  Only rho o pr1 = id is used; no
              naturality of rho.  The blocks are taken of length >= r k + 1,
              and the ranks are r 0 = 0, r (i+1) = it (r i) (2 r i + 1).
              The composite Y -> ... -> Y reduces to the first value of a
              constant, so two out of three gives the theorem.

Section 6 of negative.tex: the two layers and Lemma 6.1
-------------------------------------------------------
Checked, with no new axioms and no HIT.  Excluded middle enters only as
the parameter lem of Marks and Lemma61 (Cl.lem provides it); the
surjectivity of the labels of d is the hypothesis sur.  The labels X are
an arbitrary type throughout (pins are paths in X, never truncated).

Files, in dependency order:
  Tail, Pins     sst-negative/extra, verbatim.
  Hotel          N is a set with decidable equality; N + N ~ N (halves),
                 N x N ~ N (Cantor pairing), N \ {k} ~ N (punch).
  Labelled       Lab X = sum_A isSet A x (A -> X); labelled bijections are
                 paths (lpath, by eqind); A + B, N A; comm, assoc,
                 absorb (N A + N A = N A), shift (N A = A + N A), square
                 (N N A = N A); components Comp B = sum_A ||A = B||.
  SystemMaps     levelwise equivalences of systems give equivalences of
                 limits (fibres are limits of contractible fibres); Pre:
                 precomposition along a map of towers with squares, an
                 equivalence when levelwise, and map-const.
  Layers         Outside.descent: Theorem 5.1 for C -s-> C -s-> .. with
                 pattern (ii), for any kappa with merely N kappa = kappa
                 (outside: kappa = N R).  Inside.descent: Theorem 5.1 for
                 C_B -m-> C_B -m-> .., m A = A + B, pattern (i) from
                 G (A, Z) = (A + N Z) + B, for any B with N B = B and
                 B + B = B (InsideAt: B = N d).
  Complement     Fin n, injections, the complement Rest of the names; Split
                 (D + I ~ A, decided by lem); invariance under labelled
                 bijections; Iterate (delete the last name first); Single
                 (deleting (k, a) from N d is punch k in column a);
                 Columns.claim (deleting finitely many names of N d gives
                 N d).
  Marks          Mark_y A, deletion; deletion : sum_A Mark_y A ~ Lab X
                 (reorder, Pins over each (A, j), carriers (A, j) ~ sets by
                 univalence, Pins.change); insertion and ins-del;
                 Component: deletion restricts to the components of
                 B = N d (delC-equiv), and adjoining B away from the marks
                 commutes with deletion (square-del).
  Lemma61        Lemma.Path.theorem: for Y = (z = z') the constant map
                 Y -> Lim_i (W -> Y), W = sum_{A : C_B} Mark_y (A + N B),
                 transition (A, j) |-> (A + B, slide o j), is an
                 equivalence.  Steps: uncurry over N x W; Tail restriction
                 to "all marks lie in A" (the sum of the waiting times
                 bounds them, allQ); curry; the marks lying in A are the
                 maps into A (Factor, change of base); deletion (Marks)
                 and Inside.descent.  Two out of three.

Differences from the text of negative.tex:
  * Lemma 6.1 is stated in the curried form Lim_i ((sum_A Mark_y (L A)) -> Y)
    with the explicit slide on marks; Slide.Inside.At.push identifies it
    with the transport of marks along the cocone path (next section).
  * Finite I is Fin n.  The waiting times are bounded by their sum.
  * Component membership.  Deletion: move A to B = N d and delete the names
    one at a time (Iterate + Single + invariance), as in the note.
    Insertion: from the deletion of one marked B (finite choice of lifts
    through d, copy indices index n i), ins-del and connectedness.
  * The outside layer is checked for any kappa in the component of N kappa;
    the choice of kappa is Representatives (next section).

Theorem 6.2 of negative.tex: the classical supply
-------------------------------------------------
Checked: Theory.Cl.ClassicalSupply.theorem.  For every type X : U l there
is one presentation w : T 2 Lab_X (labels in U l, stages and path targets
in U l+, codes in U l++) adequate for every finite list y : Fin n -> X:
for every path type Z the test of w (an inverse limit of the constant maps
Z -> (Mark_y A -> Z)) is an equivalence.  No new axioms (Theory parameters
univ, images, surjections; Cl parameters ac, sc, through lem and actype)
and no HIT.  Only ClassicalSupply is in Cl; the other files take lem and
ACtype as parameters.  From sst-negative (Cones, Fusion, Placement,
Supply; extra/Flat, Slide, Representatives, TwoLayers, ClassicalSupply),
adapted to seg/WRITING.md.

  Cones          layer B (diagram in U l with a cocone into B), accessors
                 stage/bond/leg/glue, T n B, sections and their accessors
                 point/coherence, Sec, over, extend1, renew.
  Fusion         push, fold; fusion: fold g w = fold h (renew f w s) from a
                 comparison at every certified leaf, with all edge data.
  Placement      Test[Z]: Under, const, trivial, good, cone, test; preserve;
                 Adequate.
  Supply         Two[B, Y, outside, inside]: the two-layer presentation
                 supply : T 2 Y; enough (outside descent + inside adequacy).
  Flat           Compare.flatten: sections of a layer ~ Lim_i (W -> Y), and
                 constant sections go to constants; Marked/Outside.Layer.
                 theorem: descent for the marked stages makes a layer good.
  Slide          Action: a labelled bijection gives a path of labelled sets
                 with its action on the marks of every list (equivalence
                 and homotopy induction); Inside: the inside layer at d
                 (leaves Lemma61.Leaves.L, paths from slide-equiv), its
                 action on marks is Lemma61.push, adequacy by Lemma 6.1.
  Representatives  Outside: kappa from the families of representatives
                 (ACtype twice, Rep connected, the class of N (R r) is
                 constant), the outside layer of covers, descent by
                 comparison with Layers.Outside for a mere r.
  TwoLayers      For[X, lem, ac]: presentation, List[n, y].theorem.
  ClassicalSupply  Presentation, AllLists, supply, adequate, theorem.

Changes made while integrating:
  * fe and univ are those of Theory (Fusion.Proof, Placement.preserve,
    Supply.Two.At had them as parameters); Supply.Layers is renamed
    Supply.Two (Layers is the file of Theorem 5.1 for the two layers).
  * Placement.Test.trivial = (Z, id) is the one name for the trivial test
    (it was written three times).
  * Lemma61.Leaves[X, B]: L A = A + N B and slide-respects do not depend
    on the list, and are now stated once outside Lemma (they were split
    definitions inside Lemma[n, y], so Slide compared an instance at the
    empty list with every instance by the three clauses of the split).
    slide-left, slide-unslide, slide-equiv are next to slide in Lemma61.
  * Marks.Component takes B, the layer and C from Layers.InsideAt (one
    name for N d), so Slide.Inside uses Layers.InsideAt directly.
  * supply.opens: the audit list, updated for these names.
  The sst-negative script check-supply.sh overlays its own copies on these
  sources and no longer applies; the check is the one above.

Proposition 2.1 of negative.tex: the move, the extension and the start
----------------------------------------------------------------------
Checked, with no new axioms and no HIT, generically in the grades (masks
and vertices with composition, act and the two associativity paths as
module parameters; the laws below as explicit hypotheses).

  SectionPaths, SectionTest, SectionProducts, MoveEntries, MoveContraction
                 sst-negative/moves, verbatim: sections over nested cocones
                 (ind, paths, the test as sections, products), and the move
                 contraction MoveContraction.Rows.Composition.theorem; its
                 Step reduces adequacy after two fresh layers to a leaf
                 comparison At.Comparison.
  SectionSums    a sum over a fixed P of families good at w is tested as
                 const P (Family.good); the product of tests commutes with
                 the cone (Layer.path).
  Bank           Grades[Mask, Vert, comp, act, assoc, act-assoc]: rows,
                 Bank[L, F]: one system of names as a Sigma-type with
                 accessors (names, label, restrict, rho, compose, vertex
                 lists, via), the composition certificate (start, prefix,
                 whole), State[n, w] instantiating MoveContraction.
  Renewal        the extension step (AnTT Placement/Step).  Hypotheses:
                 mask-set, by-vertices, enumerations Fin (count m) ~ Mask 0
                 (m+1), lem, and the fresh supply (the type of
                 ClassicalSupply.theorem).  Move[ad]: the new bank (Lnew,
                 Fnew from the table); Leaf[b, v].At[D].system: names with
                 slots, labelN, restrictN, rhoN (Slots: both sides are
                 transports of one value; equal by the certificate),
                 cN (slots over a set, assoc of masks); Place: placement+
                 (new placements = old placements with marks of the
                 target list; injectivity from by-vertices).
                 Extend.Compare.theorem: the leaf comparison (SectionSums
                 + fresh adequacy, change of family, Fusion with k = 0);
                 Extend.adequate: the extended state (depth n + 2) is
                 adequate for every new row.
  Start          the starting state (AnTT Placement/Vertex): vertex bank,
                 systems of injective lists (good lists are the injective
                 ones, by mono), Start.From.adequate from fresh adequacy.
                 Hypotheses: vert-set, mono, enumerations of Vert m.

  Iteration      (sst-negative/iteration) the run: at stage n row m is read
                 at index n m, so the shifted grades of Renewal hold by
                 conversion; State, Stage, Run (Begin from Start, Advance
                 from Renewal.Move.Extend), the program; depth-rule: the
                 presentation at stage n has 2(n+1) layers.
  FiniteMaps     (sst-negative/iteration) enumerations of dependent sums and
                 of decidable subtypes of Fin n -> Fin m.
  OrdinalFaces   (sst-negative/iteration) the concrete masks: monotone
                 injections of finite ordinals (row m has m+2 vertices);
                 composition, units and action by definition; enumerations
                 by lem; Columns.theorem from an Operation.
  ClassicalSST   (sst-negative/iteration; in Cl) Columns at lem and
                 ClassicalSupply.theorem: Cl.ClassicalSST.theorem, the
                 classifier program; base U, extension, edges X x X, the
                 triangle matching, the codiscrete example.

Proposition 2.1 is complete: Theory.Cl.ClassicalSST[l].theorem.  No new
axioms (Theory parameters univ, images, surjections; Cl parameters ac,
sc) and no HIT.

Changes made while integrating sst-negative/iteration: the type of the
fresh supply is Renewal.Operation, defined once before Renewal and used by
Renewal.Move.Extend, Start.From, Iteration.Grades.Run and
OrdinalFaces.Columns (Iteration declared a second copy; it was written
out twice before in Renewal and Start).  finite.opens and iteration.opens
are from sst-negative/iteration, updated for that name.  The ordinal masks
have no checked comparison with the AnTT Tag encoding.

BoundaryTo2: comparison with the standard Reedy telescopes
----------------------------------------------------------
Checked: Theory.Cl.ClassicalSST.boundary : Target.BoundaryTo2[theorem]
(AnTT sst.Target.BoundaryTo2).  No new axioms (Theory parameters univ,
images, surjections; Cl parameters ac, sc), no HIT, no UIP; fillers are
arbitrary type-valued families.  The comparison is generic in the supply
(Comparison.Run[lem, supplied]) and is applied to ClassicalSupply.theorem.

Statement.  R_0 = U, R_1 = sum_{X : R_0} (B_1 X -> U),
R_2 = sum_{Y : R_1} (B_2 Y -> U), with B_1 X = X x X,
B_2 (X, E) = three vertices and the edges 01, 02, 12,
B_3 ((X, E), T) = four vertices, six edges and four triangles (in the
AnTT order).  BoundaryTo2 gives e_0 : classifiers 0 = R_0 and
equivalences c_0, c_1, c_2 of the matching types M_0, M_1, M_2 with B_1,
B_2, B_3 over the induced equivalences e_1, e_2 (Target.next-comparison
and its projection square, which holds by definition).

The steps.
  c_0   Comparison.Edges.matching-zero (the vertex list of an edge is a
        pair), moved from ClassicalSST.
  c_1   the matching type M_1 is a sum over vertex lists Vert 1 -> X of a
        product over the three edge masks: the list is a triple
        (OrdinalTuples.row), the product a triple (OrdinalTuples.tuple,
        Comparison.Triangle), each value read at its pair (Edges.read).
  move  the restriction of the first step is chosen abstractly, as the
        centre of the contractible move type.  The literal move (the
        reflexive table, with the certificate given at each starting leaf
        by the set of names, Run.One.Leaf) is a move, so the centre is the
        literal move (Run.One.centre) and the restriction is the face:
        precomposition on the list and on the values (Run.One.restriction).
  c_2   the tetrahedron list is read as four vertices and six edges
        (Run.One.tetra-base); each of its four faces, read by c_1, is the
        corresponding triangle of the reading (faces012 .. faces123: the
        composite mask t e and the enumerated mask have the same ends,
        Agree and Ends.same); the triangle cells are carried along these
        paths (Run.One.Two.c2).

Files, in dependency order:
  OrdinalFaces   now built on the generic layer of monotone injections
                 Ord a b (Good, Monotone, ord-set, by-values, ord-id,
                 ord-comp); Mask d m = Ord (size d) (size m).
  SigmaPi        equivalences of sums and products over an equivalence
                 of bases, Plus-Pi and Top-Pi.
  OrdinalTuples  Pascal's rule Ord a b + Ord (a+1) b = Ord (a+1) (b+1)
                 (ord-split); products over Ord a b as nested tuples
                 (Tuple, tuple); Row.
  Target         R_0, R_1, R_2, B_1, B_2, B_3, next-comparison, Induced
                 and the record BoundaryTo2.
  Comparison     the masks of the triangle and of the tetrahedron, Edges,
                 Triangle, Tetra-Edges, Tetra-Faces, Agree, Ends, Run.
  Cones          two additions: over-map and renewed (a renewal of a
                 section is a section), used for the literal move.
  ClassicalSST   boundary.
26 + 54 + 27 + 168 declarations in the four new files.  comparison.opens
is the audit list for them and for the two Cones additions;
iteration.opens is updated for the new OrdinalFaces names.

The audit tool (unit/app/Main.hs, --opens) now matches declared names
against printed names: where-bound names such as FunExtUA.FE.fe/fx carry
a hidden suffix in their internal name and could not be declared before.

Refinement: forgetting displays without a parameter type
--------------------------------------------------------
Integrated from sst-negative/refinement (21 December 2026): Refine,
LayerPull, LayerLink, ProjectLayers, BankLink, SelectRows, SystemPath,
SkipRows, and renewal.patch (Renewal.ByTable for an arbitrary table,
slot-square named).  See sst-negative/refinement/README.md for the
mathematics: a link u ~> v is a relation closed under "pull a section of v
back to u, and the renewals by the same leaf construction are again
related"; links compose, and are built under common or extra layers
(LayerLink), through projections of leaves (ProjectLayers: Select, Omit,
Constant, MapFresh, adequate).  The three checks on the bank operations:
  BankLink.SameBank.With.theorem  renewal over the same bank at two depths;
  SelectRows.Compare.Part.At      keeping row 0 and rows 1+i(m): the
                                  projected renewal is the renewal of the
                                  projection, with the restricted table;
  SkipRows.Compare.Part.At        omitting a display step (no mask from
                                  row 0 into a selected row): the two fresh
                                  layers refine the old presentation.

Changes made while integrating (the two expensive conversions):
  * Renewal.Table[grades, L, F, E, ...] holds ByTable (new bank, Leaf,
    fresh systems); it has no depth n or presentation w.  Renewal[.., n, w,
    ..] has Tb = Table[..] and Move.  Bank.Ent and Bank.Cer are the rows and
    the composition certificate without n, w (MoveEntries.Rows.Composed;
    MoveContraction.Composition.E is the same instance).  Before, the two
    Renewal instances at depths m and n in BankLink had distinct fresh
    systems, and With.theorem opened the whole slot calculation (66
    definitions, 39,500 comparisons); now 13 definitions, 190 comparisons,
    all named in its text (the centre's table and Step.next).
  * Renewal.SlotSquare: the slot calculation of rho' as a lemma over its
    ingredients (value, e, c, label paths, certificate).  Leaf.At.Slots
    names the ingredients and applies it.  SelectRows...One.leaf (the
    fresh system on the selected rows is the fresh system of the selected
    bank) compares the two applications by arguments: 77 -> 67 definitions
    (the fields of the fresh system, the slot ingredients, the selection),
    47,000 -> 18,700 comparisons, 0.03 s.  The remaining openings are those
    of the text: the two systems are compared field by field.

Construction of Main.universe-category (development log)
======================================================
Stage 1 (done): Displayed.seg, the grades Delta_+ x [1] on the ordinal
masks.  Row g is the object of degree g+1: size g = half (g+1) + 1
vertices, par g = parity (g+1); Mask d m = (s : Ord (size d) (size m)) *
Le (par d) (par m) (Le a b = bool-code (implies a b), a proposition);
comp/act/assoc as for OrdinalFaces, assoc through by-face (the order part is
a proposition).  Enumeration by MapsFin.filter.  Displayed[lem, supplied]
runs Iteration.Grades.Run on them; matching-zero (one base vertex) and
matching-one (a pair of base vertices, no display masks) by refl.

Renewal split (for stage 2): Table[grades, L, F, E, lem] holds the new bank
and the fresh systems; it takes neither the depth and presentation, nor
mask-set, by-vertices, count, enum (they enter only the placements:
Placing[.., mask-set, by-vertices, lem].Place, used by Move.Extend.Compare).
So the renewed presentation is a function of grades, bank, table, family
and supply only, and path induction on grades and banks carries it.

Stage 2 (done): forgetting the displays (AnTT Cat.Columns, ColumnsStep,
ColumnsStart, ColumnsGrades).  Files:
  BankPaths       gradings as data (Grading, shift); banks over a grading;
                  bank isomorphisms out of a bank form a contractible type
                  (Contract), so they are paths (Path, Induction); transport
                  of a system is relabelling (Transport) and of a presentation
                  is projection by the relabelling (Present, Trees.along);
                  GradingSIP: isomorphisms of gradings (masks and vertices
                  sets) are paths.
  Configurations  Conf = grading with a bank; Pres, move (transport), LinkC
                  (a link along a path), cat (composition along p . q),
                  equal, back, along (a family along the image of a path),
                  Select (the rows kappa m), Renew (one renewal step as a
                  function of the configuration, the family and the move;
                  the new configuration depends on the table).
  ColumnsStep     keep (rows 0 and 2 m + 2, SelectRows.select-keep) and kd :
                  keep = double (by cases; the two are not convertible at a
                  variable); Skip (forgetting a display step on rows i m:
                  SkipRows + the bank isomorphism + Present); Step.At.Display
                  .Full.theorem: at the trivial path, kd . iso . SkipRows .
                  SelectRows (and its `agrees`, a path of configurations since
                  the renewed restrictions depend on the table) . BankLink
                  (whose `tables` is again a path of configurations);
                  Display.general: the same at any configuration path, by
                  path induction (the family moves along the path).
  ColumnsStart    sizes (half (2 m + 2) = m + 1) and orders of the selected
                  rows j m = 1 + keep m at stage 0; the grading isomorphism
                  to the ordinal grades and its path `grades`; the starting
                  presentation as a function of (grading, two propositions)
                  (Begin, Data, data-path).
  ForgetDisplays  Forget[lem, supplied]: Compared n X (n-th ordinary
                  classifier, path of configurations from the rows 0, 2, ..
                  of the displayed stage 2 n + 1, link along it); Initial
                  (the display step of stage 0 and the start along `grades`);
                  Step (one base and one display step against one ordinary
                  step); compare (recursion); base (the forgetful map on
                  classifiers); drop and extension (both by refl: the new
                  ordinary family is the base family moved along the path);
                  forget : DR.SST -> CR.SST.
  Start.Plain     the starting presentation without the vertex enumeration
                  (Start.Start keeps the adequacy proof).
The row projections, slot coordinates and face maps are carried by the
configuration path in (compare n X).2.1: the rows of the ordinary state
are those of the selected displayed rows moved along it, and the new family
is K.family of the base family.  Explicit statements (AnTT lists, slots,
faces) are to be added when stage 4 uses them.
Cost note: SkipRows must be applied generically (ColumnsStep.Skip);
applied to the concrete starting rows (Vert m -> X) the comparison of the
two relabelling maps took 5 s.  Step.compared is 1.0 s.


Stage 3 (done): the displayed universe (AnTT Cat.Universe).  Universe.seg,
module Run[lem, supplied] over the displayed run at level l+:
  BaseRow a (par a = false), base-mask (([k],0) -> ([k],1)), mask n a,
  D1 / lift1 / skel / along-skel (the 1-skeleton), Lb n w X c (the
  elements of a boundary: row-one lists restricting to c), At[n,w,X]
  { t0, Cc (the first vertex's elements), l0, read0, Ufam }, Elfam, El0,
  phase / fam / next-phase / Q / step / qs, universe, universe-drop
  (refl), universe-sst : DR.SST; vertices, El-vertex, edges, Cc-edge by
  conversion; columns-universe = ForgetDisplays.forget universe-sst, with
  point-drop refl.
Stage 4a (done): edges are functions.
  EquivProps   isEquiv-prop, ap-equiv (copied from hcat-segal, univalence).
  Families     props (fibrewise logical equivalence of propositions),
               Fibre / pr1-contr / contr-pr1, Centres (a family with
               contractible total is its centre; univalence at l),
               Graphs[A,B].theorem : functional families over A * B ~ A -> B,
               Along[A,B,L,psi,rho,h].functions: the same over L ~ A * B
               when rho is the first coordinate of psi up to h.
  UniverseEdges  Edges[lem,supplied]: cc-edge, read-edge, vertices-edge
               (conversion at stage 1), bd-equiv (an edge boundary is its
               pair of vertices), elements c : Lb c ~ c.1 src * c.1 tgt
               (step1 ap-equiv, step2 FiberFst, step3 masks [0] -> ([1],1)
               ~ two vertices, values), read (rho = first coordinate, by J),
               Edge A B = (universe 2).2 (boundary A B) (edge-family, refl),
               theorem A B : Equiv (Edge A B) (A -> B).
Stage 4b (development notes): triangles are homotopies (AnTT UniverseTriangles,
UniverseSlots).  Dependency found: the slot types of a triangle (El at the
faces x t = R 2 (t, refl) x of a stage-2 row) contain Ufam values moved by
Fnew along the entries of the stage-1 table (Renewal.Table.ByTable.Fnew:
subst along `entry`, a path in M 1 Y = rows 1 Y 0).  The edge function of
a moved edge is the original one conjugated by the vertex part (ap pr1)
of the entry, a loop in V2 -> U l, so one needs that vertex part to be
reflexive.  For the first move this is Comparison.Run.One (the centre of
the contractible move type is the literal move); for the second move
(table of the renewed stage-1 state) it is AnTT Comparison.CentreGeneric
(centre-lit : centre1 lit = wmove, vertex-path), over Coherence and
CoherenceGeneric.  Not a mathematical obstruction: the move type is
contractible, so it suffices to exhibit one move with reflexive vertex
part (the natural move wmove), certificates included.
Second move, files so far (all checked):
  RenewedK     renewed-k: Cones.renewed with k layers at each leaf.
  MoveAt       At[..renewal args..].Gen[mv, ad]: Renewal.Move with the centre
               replaced by an arbitrary old move mv (StepAt = Composition.Step
               at mv); Agrees: at mv = centre ad the step and its adequacy are
               the original ones by conversion.
  NaturalMove  First[lem,supplied,X,E]: the displayed first move is literal
               (centre = literal, as Comparison.Run.One).
               Second[lem,supplied,X,E]: MA = MoveAt at the first step, G1 =
               MA.Gen[literal, ad], Ex = G1.Extend[supplied]; Lnew/Fnew at the
               literal move, `face` (Fnew is the face by conversion); slot and
               wtab : Nat1.Rw.D.Table (the natural table: Sigma-path refl
               (funext slot), slot = ap of the value along le-prop, since the
               two composite masks have the same face by conversion).
  DONE for the second move (21 Dec, all checked, 96 modules):
   FreshCert   funext-refl, trans-refl, sp-refl, ap-comp, ap-const, sp-fst,
               Pointwise[I,P,Q,h].theorem (ap of a pointwise map on funext).
   NaturalMove.Second:
     StartLoops[Dl]   the starting system with arbitrary composition loops
                      kappa and certificates from phi : refl = kappa; the
                      actual ones are (cS, flat) by conversion.
     ReflLeaf[Dl].F1[D1]  at kappa = refl: Slots.theorem is refl and
                      slot-square is trans refl (funext refl) by conversion;
                      rz (rhoN = refl), Cer.key (wtab = ap labelN cN: both
                      are pair paths over refl, Names 0 is a set), Cer.cert,
                      conditions : fresh certificates of wtab.
     Transfer[Dl].actual  the same at (cS, flat), by Contr.HtpyIndL over the
                      uncurried index (k,d,m,s,l1,a).
     leaf-sec, sec    the section over Step.next (RenewedK.renewed-two over
                      renewed-k zero); wmove = (wtab, sec).
     centre2          centre of the second move type = wmove.
     VP, vp-lit, vp-actual  ap pr1 of every entry of the second table is
                      refl, for Cen (Fi.St.Co.centre Fi.ad), which is the
                      displayed run's second move (MoveAt.Agrees).
  TRIANGLES DONE (UniverseTriangles.seg):
   Triangles[lem,supplied].theorem c : (universe 4).2 c ~
     (a : A) -> Id C (g (f a)) (h a), for every triangle boundary c, where
     A B C = Tri[c].v x0, x1, x2 and f h g = the functions bfun of the
     three edges o01, o02, o12 of the base row (Tri[c].f, h, g).
   Route: Families.Along.graph; Families.Dep[A,B].DAlong.sections;
   UniverseEdges.Edges: EMaps, edge-fun, natural, centre-constant,
     edge-graph;
   FibrePairs (FibPair, FibEmb); top level of UniverseTriangles: dep-ap,
     V3t, Mask04, point4-equiv (vertex masks of [2] at row 1), CurryTop,
     contract-graph, Points[v] (Pi over 3 vertices = triple), o01 o02 o12
     and Edges3[P] (Pi over Ord 2 3 = triple, via OrdinalTuples.tuple);
   in Triangles: slot-shape (conversion), Slot[y,t2].theorem,
     table1-refl, Beta[y,t2,i] (the element read by a slot is the display),
     Alpha[y,t2] (its edge function is the base row's bfun: centre-constant
     at table2 row (3,(2,(t0,lo))), then a loop in a set),
     SlotGraph[y,t2].theorem, slots, move (J), elements c,
     drop-display, vertices, Graph/GraphAt, Tri[c] (e2 e3 e4 e45 e56,
     contract, psi : Lb c ~ (a : A) * Comm a), rho, First[x].theorem
     (first read = first coordinate of psi: J on restrict x = c, base by
     sec-eq of sigma-base and a loop in a set), theorem.
   Probes: cc-tri, read0-tri, delta-tri, g3-shape (conversions).
  Level2.seg (checked): prop-equiv, along; Tr2[A0,A1,A2] (Fill0/1/2,
   InnerSegal, Right/LeftNeutral, Neutral, Complete, all -prop);
   Transfer2[A0,A1,B1,A2,B2,e1,e2]: segal, neutral, complete (CK data move
   back along equivalences of edges and of triangles over them).
  FunLevel2.seg (checked): the function model M = Tr2[U l, Fun1, Fun2]
   (Fun2 A B C f h g = (g o f = h)): fun-segal, precomp, postcomp,
   neutral-equiv, equiv-neutral, neutral-is-equiv, fun-complete
   (univalence: (Y : U) * Id Y X contractible, idtoeqv fibrewise).
  ColumnsEdges.seg (checked): back c c' p (read a point of Row0 back
   along a configuration path), family-at (K.family p E y = E (back p y)),
   back-trans, back-ap; BankBack[g,m] (rows along O.path r: (r.1 m) sec),
   GradeBack[g,ms,vs,m] (vertices along SIP.path r: r.2.1 m), DataBack[m]
   (data-path moves vertices as the grading path; fun-back).
   Cols[lem,supplied]: c, c', p = Initial.path (by conversion), vt (the
   vertex transport along the grades) and vt-id (= id: vert-eq reduces),
   inner, outer, read : back c c' p y = (Sp.iso.1 0).sec (y o vt);
   A1 x y = K.family c c' p Ufam (endpoints (x,y)) (the Columns edges, in
   the form of Comparison.Run.One.E1), e1 x y : A1 x y ~ (x -> y).
  ColumnsTriangles.seg (checked): nat-loop, subst-ap-fn; Rows, Msk, Res,
   RRow c E (row zero after renewal), backR, fwdM, nat (read back commutes
   with restriction along moved masks, J), Phi c c' p E (renewed row zero
   read back: rows by backR, slots by family-at and nat).
   StepRead[ColumnsStep.Step params].AtRead[k,w,ad,E2] (generic, so the
   conversions stay cheap): out-back, move-back (Row0 does not depend on
   the table / move), kd-back (loop in Nat), iso-back (BankBack), Psi =
   (Sp.iso.1 0).sec (add the empty display products), target-back,
   centre-back, FullRead[k',v,adv,d].theorem (read back along Full.path
   is Psi), general c' p : read back along (Dp.general c' p ..).1 is
   Psi o Phi c' p (idJ on p, base FullRead).
   Tri[lem,supplied]: G = StepRead[..ForgetDisplays args..].AtRead[..],
   E2 = (point 2).2, q = (compare 1 U3).2.1, read2, tri-read r :
   E2 r = TriUfam (Psi (Phi c c' p Ufam r)).
   COST NOTE: at the concrete instance, Dp.target = out T1.table costs
   >10 s; keep such lemmas generic (StepRead) and instantiate.
   Read1 (checked): vt, vt-id, inner, outer, read for row 1 (vertices of a
   triangle row): backR c c' p 1 y = (Sp.iso.1 1).sec (y o vt).
  FRONTIER (technical, not mathematical): e2 needs a path in six-tuples
   (V, f, h, g) from the reading of Psi (Phi r) to (r.1, e1 f, e1 h, e1 g).
   Its function components are transports of edge-fun along paths in U of
   vertex types obtained by different routes (nat over p, family-at,
   Cs.read / Read1.read, matching-zero, vt-id).  U is not a set, so these
   must be shown equal as paths; in AnTT the Glue line (vproj) makes them
   definitional.  Two routes: (a) show every such vertex path is
   ap r.1 (sigma) with sigma a path in a vertex set (naturality of read
   with restrictions, by J in DataBack/BankBack/GradeBack), then sets
   identify them; (b) lift p to configurations with a vertex reader
   (Sigma-path of p with funext of ap y o vt-id) and read the level-2 data
   generically along the lifted path by J (AnTT's comparison line).
  ROUTE (a), chosen.  The coherence needed is, for Y : V3 -> U and an
   edge mask lo (t = fwdM lo the ordinal mask):
     C(lo,Y) : ap pr1 (nat c c' p lo Y) . (theta1 Y o act lo)
               = theta0 (Y o act t) . ap (Y o -) (funext sigma)
   where theta_m : (backR p m y).1 = y o vt_m (Cs.read / Read1.read) and
   sigma u : act t (vt0 u) = vt1 (act lo u) is a path in a vertex set.
   Prove it piecewise along p = isoC . ap conf grades: (G) over the Data
   path, rows (vert -> X), back = fun-back, nat and sigma by J: all refl
   at refl; (I) over O.path iso (Banked, fixed grading): pr1 of rows is
   untouched (iso = drop the empty products, Square refl), by
   BankPaths.Induction on isomorphisms; (T) nat and theta over transH.
   Then: e1 via theta0, triangle vertices via theta1, choose
   eps_i = coe along theta1-vertex paths, edge homotopies from C and
   Edges.natural, e2 by conjugation (Hom over pointwise equivalences),
   then Transfer2 + FunLevel2.
  ORIGINAL STAGE 5b PLAN (completed above, the destination Main.universe-category = (columns-universe,
   all-heights : IsSemiSegal, complete)).  AnTT route, two halves:
   (G) generic, any Columns SST X: Segal.antt seg n : Top (n+2) X -> Dec n X
       (edge 01 = R of the 1-skeleton at e01, face d0, path tgt = vtx0 by
       vrowD-face/vrowD-skel/d0-v0), IsSemiSegal X = all n, isEquiv (seg n);
       Horn.antt semi-segal : I1 X -> IsSemiSegal X (Cap/Attach/tail/front/
       project; base by join-equiv; project-step by HornRows.eliminate;
       finish by last + front-full).  Needs Simplices (Top, X0, vrow, face,
       D1, lift1, skel, skel1: Unit Iteration.index = AnTT up), HornRows
       (Fill/Unique/forget/pairs, slot/All/Both/Rest/split/via, Horn, I1,
       eliminate), HornTags (key, partition, facets, gap, hit, d1, C, K, T),
       Splits (dz, restrict-vertex, e01/e02/e12), NerveCore (proj-equiv,
       vertices-equiv), Nerve (SPg, refls3).
   (U) the universe: UniverseHorns.horns (fresh-slot theorem on the
       displayed point) with inputs DisplayReads.first-reads and
       DisplayTransfer.contractions, moved to Columns by ColumnsHorns.
       to-columns.  Needs Cat/Refinement, FreshSlots, DisplayMasks,
       DisplaySlots, DisplaySmall, DisplayTags, DisplayInduction,
       DisplayRows, DisplayProjection, FirstReads, Gap, FacetComplement,
       DisplayElements (~3600 AnTT lines, none ported yet).
   (G) progress: Decalage.seg DONE (delta0 = shift id, nu0 = inr tt,
       eps01 = cons (cons nil), nu1; Run: d0, v0g, D1, lift1, liftP1, skel,
       skel-face, skel1, vrowD, vrowD-face, vrowD-skel, d0-v0 (all by
       recursion on the stage, refl at zero), face, edge01, tgt, vtx0, Dec,
       seg-path, seg, IsSemiSegal, IsSemiSegal-prop).
       HornTags in Unit masks (Mask d m = Ord (d+2) (m+2), position 0 =
       inr): a (d+1)-face t : Ord (d+2) (m+3) of [m+2] is, by ord-split
       twice, keep = cons (cons i) (i : Ord d (m+1), contains 0 and 1; for
       d = 0 the unique cons (cons nil) = eps01), omit = cons (shift h)
       (h : Ord (d+1) (m+1)), or tail = shift g (g : Ord (d+2) (m+2)).
       Both d m := Ord d (m+1) (AnTT uses Unit at d = 0).  Mask equalities
       that AnTT proves by tag-path refl are by-vertices with a two-level
       split on the vertex.
   (G) DONE (22 December 2026): Horn.Run.semi-segal : (X : CR.SST) ->
       HR.I1 X -> DR.IsSemiSegal X, for every Columns SST.  Files:
       Decalage (seg, Dec, IsSemiSegal; SPg = seg-path at a row, SPg-zero
       refl), HornMasks (Split by ord-split twice; Big/no-ord pigeonhole,
       diag: Ord a a contractible, single-diag; Partition0 with the tail
       through comp delta0; Kc/key/gap/d1/Cc by stage recursion; partition,
       facets, hit, in-tail, in-key), HornRows (proj-equiv, pi-contr,
       apd-sym, pair-path; Fills: FillP/Fill/Unique/unique-from/recover/
       forget-equiv/forget; Pairs; Run: Slots (slot/All/Both/Rest/splitR/
       via = subst-equiv along CR.Advance[..].Next.entry, the table entry
       that Fnew transports along; frame/Gaps/cut), Cell (fixed/variable/
       read/fixed-read/variable-read), Elim (eliminate), Horn, I1),
       Horn (vsplit, fin1, vertices2, Joint/hjoin/edge-end/joint-equiv/
       join-equiv by Contr.three, exchange; Run: HCap/HAttach/tail/cap/
       front/HTarget/project/base/step/project-step/last/front-full (refl
       at stage zero)/finish/checkpoints/semi-segal).  AnTT's moves-contr
       is not needed: Unit's restriction at stage n+1 is a literal subst
       along the table entry.  Remaining for the destination: (U) I1 for
       the universe's Columns SST (Universe.columns-universe).
   (U) PLAN (22 December 2026).  AnTT files in dependency order, with the
       names the destination uses (computed from the import graph):
         Refinement 54 (empty)                       ~ Displayed.no-mask
         DisplayMasks 302 (Addr dim here older G kit v vertex witness ...)
         DisplayRows 243 (W drop drop-base drop-display res slot-map ...)
         DisplaySlots 159 (A D E G J K L N S indexed vertical ...)
         DisplayElements 246 (Elements Row point actual restrict face ...)
         UniverseProps 630 (functional-families contr-families-along
           functional-graph lift-equiv)  ~ Families.Centres/Graphs/Along
         DisplaySmall 200 (First Relation fibre read initial)
         VertexSlots 109, DisplayProjection 64, FirstReads 91 (comparison)
         FreshFacet 118 (Functional first-read fresh-facet): generic core,
           depends only on UniverseProps; port FIRST (plain type theory)
         ColumnsHorns 62 (Partition cut labels DisplayHorns; to-columns =
           Unit transport along ForgetDisplays.Compared, as in stage 5a)
         FreshSlots 198 (H Reads boundary contract)
         DisplayTags 202, FacetComplement 92, UniverseHorns 92 (horns),
         Gap 49, DisplayPairs 150, DisplayEdges 195, DisplayExtension 69,
         DisplayInduction 199 (checkpoints), DisplayReads 111 (reads),
         DisplayTransfer 106 (contractions).
       (U) progress: FreshFacet.seg DONE (generic, levels: bases U l+,
       relations U l): FAlong (contractible families onto small S, centre
       = phi (centre), graph by Contr.Fund + EquivProps.ap-equiv, back by
       ua), FMaps (Fib, Functional, functional-families), Centres2
       (centres, graph, fresh-relation), at-centre, FreshPair.theorem
       (= AnTT fresh-pair).  The op-specific fresh-facet is FreshPair with
       d = first-read (Universe.At.Ufam c is FMaps[Lb c, Cc c, first-read
       c].Functional by conversion).  Next: DisplayRows, DisplaySlots,
       DisplayMasks, DisplayElements, DisplaySmall, ... (list above).
       Functorial.seg DONE: Functorial[grades, L, F, n, w, ad].C k d m s t x
       : F (comp s t) x = F t (F s x) at ANY target row k (AnTT
       Projection.C), from MoveContraction.Rows on rows (k,m,d,s,t) with
       K = L k; the stage's adequacy certifies them by conversion (ad2 =
       ad).  Next in DisplayRows: W, res (uses C), drop, drop-res (needs
       AnTT drop-C: ap pr1 of C at the next stage = C, by contractibility
       of the projected tables), drop-base, drop-display, slot-map, ...
       NEXT (DisplayRows in Unit).  Make it generic over a stage's
       grades, L, F, the row-zero table entry (Fnew transports along it)
       and C (Functorial.C); next-stage rows Lnew/Fnew as in
       Renewal.ByTable.  Needed lemmas, all used downstream (DisplaySlots,
       DisplayElements, VertexSlots):
         W v b = (x : L m) * Id (L a) (F v x) b;  res (uses C);  drop;
         drop-base (comp v bijective on row-zero masks: unique slots);
         drop-display (no row-zero masks into the base: slots free);
         at-base DONE (Functorial.at-base: Bank's table entry = C at row
           zero; restrict Functorial's move to k = 0 rows, certificate by
           conversion, sec-map over Cones[l+], Contr.contr-prop of the
           bank's Move);
         drop-C : ap pr1 (C at the next stage) = C.  PLAN (Unit): one
           more MoveContraction[l+].Rows instance, at the NEXT stage (its
           tree D.Step.next, adequacy D.adequate, rows (k,m,d,s,t) of the
           shifted grades) with K' = L (suc k), src' x = F (comp s t) x.1,
           tgt' x = F t (F s x.1), and Composition[start', prefix',
           whole'] with start' = pr1 of the new label of the restricted
           name, prefix' = ap pr1 (new rho), whole' = ap pr1 (new whole).
           Two certified moves: (a) ap pr1 o C_next, certificate = ap pr1
           of C_next's certificate (AnTT Projection.project: ap of trans
           is trans of aps); (b) C_cur at x.1, certificate needed at the
           leaves of the new tree only: these are Renewal Leaf[b,v].At[D]
           systems, whose labelN/restrictN have the old label/restrict as
           first component by conversion and rhoN = Sigma-path (rho, ..)
           (ap pr1 reads rho); so the certificate is the old Functorial
           certificate at (b, u.1), moved to the new tree by
           RenewedK.renewed-k (old tree -> fresh b v) and Cones.renewed
           over the label layers (as in Comparison/NaturalMove).  Then
           contractibility of this Move gives (a) = (b).
           drop-C DONE (22 December 2026): DropC.Drop[...,ad,supplied]
           .drop-C, exactly the plan above (RenewedPair.renewed-k2 carries
           the current certificates to the fresh leaves; AtLeaf.cert
           recertifies along e-prefix/e-whole).  Functorial is
           instantiated at the next stage as FnN (shifted grades, Lnew,
           Fnew, Step.depth, Step.next, Ex.adequate).
         DisplayRows.seg DONE (22 December 2026): top level project,
           undo, evaluate, subst-apd, inverse; Rows[same parameters as
           DropC.Drop]: W, res, Slots, WN, resN (next stage), drop,
           DropRes[..].theorem (= AnTT drop-res; first component refl,
           .second by project + drop-C), read-slot (from at-base), lift,
           lift-equiv (pre-equiv o pi-over subst-equiv), DropBase[a,m,v,b,
           e].theorem (forward = drop; FibrePairs.FibPair + homotopy),
           DropDisplay[a,m,v,b,empty].theorem (forward = (drop z, z.1.2)
           by refl; FibEmb), OneSlot[..].relation-path / one-slot,
           SlotMap[..].slot-map / slot-square (PathP over drop-res as
           subst along DropRes.theorem).  For the Columns run instantiate
           Rows with Iteration's Advance parameters (state a, a.adequate).
         NEXT: DisplaySlots (AnTT Cat/DisplaySlots.antt), then the files
           listed under (U) PLAN in order.

         read-slot, relation-path, one-slot, slot-map, slot-square.
       Destination: I1 (columns-universe) = to-columns (horns first-reads
       contractions); then Main = (columns-universe, Horn.Run.semi-segal
       .. I1, complete) with complete from ColumnsE2.columns-complete.
   Order: (G) first (independent of the universe, checkable on its own),
   then (U).  Level 2 of the destination (InnerSegal, Complete) is done.
  STAGE 5a DONE (22 December 2026): ColumnsE2.Run.columns-segal and
   columns-complete: the level-2 data of the Columns universe (vertices
   U l, edges Lv.A1 x y, triangles Lv.A2 = E2 o c1^-1) is inner Segal and
   complete in the sense of Level2.Tr2 (CK Def 3.5), by Transfer2 along
   Cs.e1 (edges ~ functions) and ColumnsE2.Run.e2 (triangles ~ homotopies
   g o f = h, over e1) from FunLevel2 (fun-segal, fun-complete =
   univalence).  e2 = e2r o c1, e2r r = idtoeqv tri-read ; UT.theorem ;
   lift (FunLevel2.conj ... E01/E02/E12 theorem).  Each edge homotopy:
   EH (NT, CC.EdgeHtpy, phit-move, EFt.theorem), its vertex equation W
   (J on tau over WGen: Star = Comp.coh at a vertex, natR, square, zcore
   on the vertex set), lf-first/second (the matching path is refl at the
   ends).  tau01/02/12 : fw lo = e01/e02/e12 by by-vertices from
   Comp.slot and vt-id, conc by refl on the two vertices.
  DONE (route (a)): ColumnsLevel2.seg (Lev: E1, A1, A2 = E2 o c1^-1, Rr,
   b, cb); FunLevel2.conj (triangles over pointwise equivalences =
   homotopies of the conjugated functions); ColumnsCoherence.seg: lemL,
   lemR, mask-coh, CohG (not used further), CohI (bank iso, eps in the
   associativity of Cs.outer), Comp (th m z Q y generalises Cs.read and
   Read1.read: read0-is by refl; coh z Q lo Y s : Lhs = Rhs by J on Q with
   base CohI.coh; s : Slot is any vertex path, Slot is a prop).
   Facts by conversion at the instance: (iso.1 m).1 = pr1, (sec Z).1 = Z,
   sec-eq = refl, iso.2 = refl, Res on displayed rows precomposes .1.
  ASSEMBLY PLAN (remaining for e2): per edge (lo, t) of the triangle:
   phi = edge-fun B0 X, B0 = back (Res' (fwd lo) Y), X = coe family-at r.2;
   fT = subst EMaps (ap pr1 nat) phi (Edges.natural); e1 f' = subst EMaps
   beta phi, beta = ap pr1 Pi . vq, Pi = ap (Res' - Y) tau . ap back sigma
   . read ends (family-at natural in y, J on sigma, tau);
   tau : fwd lo = e01 by by-vertices (s, vt-id, concrete act);
   EdgeHtpy (J): coe g1 (subst alpha phi a) = subst beta phi (coe g0 a)
   given happly alpha i . g_i = happly beta i; omega_i from Comp.coh +
   naturality of th0 in y + happly-ap + vertex-set (all remaining pieces
   are ap Y of vertex paths; move vt-id0 before splitting i).
   Then conj with eps_i = idtoeqv (happly Pv x_i), Pv = ap pr1 th1 .
   funext (ap Y o vt-id1); e2' r : E2 r ~ Fun2 (e1 f) (e1 h) (e1 g) at
   c1 r; e2 at beta by c1 sec-eq; Transfer2 + FunLevel2.
  NEXT (stage 5a, e2): for beta = (x,y,z,f,h,g) put r = c1^-1 beta and
   cb = Psi (Phi r); show Tri[cb] reading (vertices, f, h, g) = (x, y, z,
   e1 f, e1 h, e1 g) as a path in six-tuples (vertex function path from
   readR at m = 1 (Cs.read generalised to any m) + loops in vertex sets;
   functions by Edges.natural and fwdM of the masks = e01 e02 e12), then
   e2 = TriUfam ~ Hom by Triangles.theorem and transport; Transfer2 with
   FunLevel2 then gives InnerSegal and Complete of the Columns universe.
  Earlier plan (stage 5a): the level-2 data of columns-universe and the
   equivalences e1 (edges ~ functions), e2 (triangles ~ homotopies), then
   Transfer2 gives InnerSegal and Complete.  Columns E1 = K.family p Ufam
   with p = Initial.path = transH isoC (apH B.conf grades); the Columns
   E2 = K.family (general c' p).1 (triangle Ufam), and general is idJ on p
   with base Full.path = (kdC . isoC . to-centre) . sym tables.  Plan:
   (i) coe of Row0 along transH = composite (J); along apH B.conf grades
   = precomposition with the vertex transport, which is vert-eq by
   Fund.gen (vert-eq, mask-eq reduce to id / pr1 on numerals since the
   size paths reduce to refl); along isoC = dropping the empty display
   products (Skip's iso); along kdC, to-centre, tables: identity (Row0
   does not depend on the table; kd at 0 is a loop in Nat).
   (ii) the reading square: R_disp o coe^-1 ~ R_col into six-tuples of
   functions, R_disp c = (Tri[c].v x0 x1 x2, Tri[c].f h g), R_col via
   Comparison.Run.One.c1 and e1; then e2 by transport of the homotopy
   family along it.  (iii) stage 5b: semi-Segal at every height (AnTT
   Horn, HornRows, HornTags, ColumnsHorns, UniverseHorns, DisplayReads,
   DisplayTransfer, Segal.seg's seg/Dec), then Cat = (columns-universe,
   all-heights, complete).
  PairPaths (checked): At[A,B].sp-trans, sp-eq; Map[..].sp-ap (pair paths
  under composition, equality by components, image by a fibred map).
  Plan for (a), found 21 Dec:
   - At a starting leaf the two ends of every cS are equal by conversion
     (mono of a composite mask is the composite of the monos), so cS is a
     loop in a set; the literal certificate is ap (ap labelS) flat.
   - Generalise: sysK kappa = S.system with the composition paths kappa,
     certK kappa phi = ap (ap labelS) (phi ..) for phi : refl = kappa ..;
     sysK S.cS and certK S.cS flat are the actual ones by conversion, and
     the pairs (kappa, phi) form a product of singletons, contractible.  So
     it suffices to prove the fresh certificate at kappa = refl, phi = refl
     (the type of fresh labels D1 does not depend on kappa).
   - There restrictN's slots are u.2 (comp s lo), and Slots.theorem
     (SlotSquare) is refl by conversion; rhoN = sp refl (refl . funext
     (\ _ -> refl)); cN = sp refl (Over.theorem) whose slot paths are
     ap (\ t -> (u.2 t).1) (assoc ..), and Dg.assoc = ap (\ o -> (f, o))
     (le-prop ..) by conversion, the same path as in wtab's slot.
