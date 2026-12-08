# Cups for Serre: plan for CupPower, BottomClass, LoopCup, ProjectiveCup, PrimeClass

Scope: Serre for S^3 under `Sphere3Axiom.Sphere3[S3, base, surf, ump3]` (Hopf later), in the
loop form of DESIGN.md section 8, with no truncation (section 7).  Design only; no .seg written.
Decisions needed from Thierry Coquand are marked [D1]..[D8] and collected in section 7.

## 0. Backwards from the contradiction

Fix a prime p = r + 2.  Stages (other agent) give an explicit pointed g : Lmap (p-1) S3 with
`not (p | value g)`.  Lemma 1 at o sends g o to a vertical loop, i.e. to

    alpha : Omega^(2p) (S3, base)                       (as in Extension.Null)

and the theorem is `not (alpha = refl)`.  Assume alpha = refl.  Then g o = refl (LoopAct.act-null),
so `Ext.Extend` gives h : Lmap p S3 with include h = g.  Everything from here on is a proof of
bottom, hence of a proposition [D2].  The contradiction is about ONE map

    Phi_h = P_p o w_h : K(Z,2) -> K(Z/p, 2p)

where w_h : K(Z,2) -> K(Z,2) is the class of h (section 2) and P_p is the p-th power (section 1):

    (NV)  Phi_h is not constant, because deg w_h = value g is prime to p       (section 4)
    (LC)  Phi_h is constant, because P_p o u is constant on Omega S^3           (section 3)
          and Lemma 2 (CPMaps.Lemma2.restrict-equiv at K(Z/p,2p), n = p) is injective.

What this needs, and nothing more:
- one operation, multiplication by the INTEGRAL class x, c2 : K(Z,2) ->* Map_*(K(Z/p,d), K(Z/p,d+2))
  (CupX.Cup[Zp, d].c2, exists), iterated to P_k;
- first-order (Omega^2) laws of c2: cup-norm (exists), translation and Omega^2-stability (new);
- p-torsion of powers in Omega^2 K(Z/p, m) (Doubling generalised);
- Thom division twisted by psi_m (ThomCup.Divide generalised);
- dependent elimination of S^3 for the based path family;
- a bridge from loop-form maps to Map n (Omega Y) (loop-commute) and the class/value.

Not needed (results of the backwards simplification): no F_p x F_p cup product, no cup ring
(associativity, commutativity, distributivity in x), no binomial theorem, no Kunneth, no
Gysin sequence or field cancellation (ProjectiveCup.cancelClass), no H^*(S^2), no class sets.
The CP^1 bottom equivalence cp and `psiStar 1 u = u^q` (DESIGN.md "NEXT") are also not needed
for the values: see V3 [D6].

Notation.  Zp : Ab is Z/p; one : Zp.A.  K m = KK[Zp].K m, Kz m = KK[Zab].K m, KZ2 = Kz 2 = Thom.KZ2
with base o.  M d = PtMap (K d) pt (K (d+2)) pt, pointed by pt0; it is 2-truncated (CupX.tM).
c2 d = Cup[Zp, d].c2, iota d = Cup[Zp, d].iota : K d ~pt Omega^2 K (d+2).  ap2 F a = ap (ap F) a;
loop2 = SphereAxiom.loop2.  e2 : Omega Kz 3 ~pt KZ2 (Lev[Z,Z].eA two, as SourceS3).
sigma3 : S3 ->pt Kz 3 and c3 = loop^3 sigma3 surf (SourceS3, sigma3-ev).
u = e2 o loop sigma3 : Omega S3 -> KZ2, the integral loop class.

## 1. (a) The p-th power: only "multiplication by x"

[D1] Work with INTEGRAL degree-two classes and the coefficient Z/p only in the target:

    P : (k : Nat) -> KZ2 -> K (dbl k)
    P zero x     = one
    P (suc k) x  = ((c2 (dbl k)).1 x).1 (P k x)             -- "x . P_k(x)"; types agree since
                                                             -- dbl (suc k) = suc (suc (dbl k))

P (suc k) is pointed by (c2 (dbl k)).2 and the pointing of (c2 o).  For a class y : Z -> KZ2 on
any Z, y^p := P p o y; naturality in Z is definitional (postcomposition), so CupPower.cupPower-natural
disappears.  The alternative (u^p on K(F_p,2) with an F_p-cup) needs a second cup construction
(delooping from K(F_p,1), no circle property) and its compatibility with x; rejected.

Laws (all for d even; statements as Unit types, proofs in one line each):

- L0 cup-norm (exists: CupX.cup-norm, ThomCup.side-c).  In the form used below:
  `ap2 (\ y -> c2.1 y) gamma0 = iotaHat d` in O2 (M d) pt0, where iotaHat d is the 2-loop at pt0
  that `PtMapLoops.ev` twice sends to iota d, and gamma0 = loop^2 e1^-1-generator of O2 KZ2 o.
- L1 translation.  For a in K m (m >= 2), W a : O2 (K m) pt -> O2 (K m) a, W a = ap2 (mu a) with
  mu a : (K m, pt) ~pt (K m, a) the homogeneous structure (mu a = e o (e^-1 a . -) o e^-1, as in
  cross-term.pdf Cor. c:mu).  W a is a group map (ap-trans), W pt = id.  Same on M d (2-loops at m)
  through PtMapLoops at an arbitrary base point (CupSquare.PtMapLoops is at pt0 only: generalise,
  J on the pointing).
- L2 Omega^2-stability.  For y : KZ2, w : K d:
      Id (O2 (K (d+4)) pt) ((loop2 (c2 (d+2) y)).1 ((iota d).1 w)) ((iota (d+2)).1 ((c2 d y).1 w)).
  Proof.  Both sides, as functions of y, are pointed maps KZ2 ->pt Map_*(K d, O2 (K (d+4))), a
  2-type; such maps are determined by their Omega^2 value at gamma0 (UNIQ2: SourceS3.LoopEquiv at
  c = 1 plus Circle.pointed-equiv).  Both values are ap2 (iota (d+2)) o iota d: the right side by
  the chain rule and L0, the left side by L0 after exchanging the two Omega^2 directions
  (SWAP: for F : A -> B -> C and 2-loops a, b,
       ap2 (\ x -> ap2 (F x) b) a = ap2 (\ z -> ap2 (\ x -> F x z) a) b   in Omega^4,
  proved by J after generalising a : refl = r, b : refl = s, as EH.interchange).
- L3 linearity in the coefficient.  For y : KZ2, beta : K d, w a 2-loop at pt:
      ap2 (c2 d y).1 (W beta w) = W ((c2 d y).1 beta) ((loop2 (c2 d y)).1 w).
  Follows from additivity (c2 d y)(beta + beta') = (c2 d y) beta + (c2 d y) beta' (unit coherence at
  beta' = pt; conjugation of 2-loops is trivial, conj2).  Additivity: the cross term of c2 d y is a
  bipointed map K d x K d -> K (d+2).  d >= 4: the type of such maps is contractible (Lemma4 twice:
  K d /\ K d is (2d-1)-connected).  d = 2: it is a set, so `cross (c2 y) = 0` is a proposition in y,
  true at y = o (c2 o = pt0), hence everywhere (conn-elim).  d = 0 is not needed (L3 is used for
  d = 2, 4, .., 2p-2).
- L4 p-torsion.  pow p = const on Omega K(Zp, m+1) for all m (and so on O2 (K (m+2)) via loop e).
  Proof: Doubling.Dbl with 2 replaced by r (Lemma 6 for pow r: pow r = conj_m K(r., m)), then
  p. = 0 in Hom(Zp, Zp) and Doubling.Zero.K0.  At p = 2 this is Doubling.Sq0.

Size: P and pointings 40; L0 restated 60; L1 120; SWAP 80, L2 150; L3 200; L4 150.  About 800.
Risk: L2 (the exchange of Omega^2 directions; the sign is +1 because it swaps two pairs of
coordinates, but the proof must produce it); locks (c1, c2, e_m are opaque: state everything
through cup-norm, c2-loop, loopK).

## 2. (b) The class of a loop-form map, value, initial value

The class u acts on the loop form through three maps.
- post n v : J n A X -> J n A X' for v : X ->pt X', with post n v (c n x) = c n (v x) (a path,
  by induction on n); acting on loops (LoopAct.act) gives v# : Lmap n X -> Lmap n X'.
- LC (loop-commute), new:  Omega (J n A X, c n x0) ~ J n A (Omega (X, x0)), with
  LC (ap (c n) l) = c n l, natural in X (post), in A (Pre, hence psiStar) and commuting with include.
  Induction on n: Sigma/Pi path characterisation and funext, the step through `step`.
- Lemma 2 at KZ2 (2-truncated, so every n >= 1): restrict n : (KZ2 -> KZ2) ~ Map n KZ2.

    class n (g : Lmap n S3) : KZ2 -> KZ2 = restrict^-1 (\ b -> post n e2 (LC (sigma3# g b)))
    deg (w : KZ2 -> KZ2) : Int       = band of ap2 w' gamma0, w' = w translated to be pointed (L1)
    value n g : Int                  = deg (class n g)

So "u o h" is class h: no conversion of maps into Omega Y is ever formed.  Properties:
- V1 value (include g) = value g: restrict (n+1) f includes to restrict n f by definition
  (include o c (n+1) = c n); LC and post commute with include.
- V2 value (g . g') = value g + value g', value (g^k) = k value g, value (g^-1) = - value g:
  LC sends ap (c n) l to c n l, so class turns loop composition into the pointwise product in
  KZ2 = Omega Kz 3; deg is additive (ap2 of a pointwise product: Powers.ap-comp2 one level up; band-hom).
- V3 value (psiStar g) = q . value g: class (psiStar g) = class g o psi_q (naturality of LC, post and
  restrict in the circle variable; Pre of c is c by definition), and deg (w o psi_q) = q deg w
  (Psi.deg2, ap-pow).  Hence, with V1-V2,
      value (Ext.diff n G) = (q^(n+1) - q) . value G,
  which is all Stages needs.  [D6]: the planned CP^1 equivalence cp and `psiStar 1 u = u^q`
  (DESIGN.md, "NEXT") become unnecessary for the values.
- V4 initial.  g0 = Ext.Extend[0, \ b -> refl, H] with H : refl = refl in Lo 0 = Omega(Omega K(Z,2) -> S3)
  the 2-loop whose circle data (Circle0.circ0) is (refl, surf): "the suspension map CP^1 -> Omega S^3".
  BC: class 1 g0 = id, up to orientation.  Proof: post e2 (LC (sigma3# g0 b)) and c 1 b differ by the
  path a |-> e2-pointing . a on both join coordinates; the coherence reduces (circle property on
  Omega K(Z,2) ~ K(Z,1)) to ap2 (e2 o loop sigma3) surf = gamma0, i.e. loop^2 e2 c3 = loop e1^-1 g
  (SourceS3 definition of c3, loop2-comp, pt-inv).  Choose g0 or g0^-1 so that value g0 = 1; then all
  values are natural numbers (q^d - q >= 0), so Psi over Nat suffices.

Values are used only inside proofs of negations (Stages' invariant `not (p | value g)` and section 0),
so pointing choices in deg may use conn-elim [D2]; I recommend the explicit translate w' anyway.

Size: post 100; LC 250; class/deg 120; V1-V3 200; V4 (BC) 180.  About 850.
Risk: LC's step coherence (it must be a map under X, like JoinSpheres' step-ueq; do it once,
generically in A and X); BC depends on the orientation of Lemma 1 and of the circle data, but only
`value g0 = +-1` matters.

## 3. (c) LoopCup: P_p o u = const on Omega S^3, untruncated

    loop-cup : (q : Id S3 base base) -> Id (K (dbl p)) (f q) (f (refl base)),   f = P p o u

Upstream glues a section over the suspension S^3 = Sigma S^2 from a translation identity
Phi(x + f*u) = Phi(x) in the cohomology ring.  Here both halves are first order (Omega^2):

A. S3Elim (new; dependent elimination for the based path family).
       S3Elim (K : U l) (f : Id S3 base base -> K)
         (inv : (q : Id S3 base base) -> Id (O2 K (f q)) (ap2 (\ r -> f (trans q r)) surf) (refl (refl (f q)))) :
         (q : Id S3 base base) -> Id K (f q) (f (refl base))
   (surf : O3 S3 base is literally a 2-loop at refl in Id S3 base base; trans q refl = q.)
   Proof.  E = (z : S3) * ((Id S3 base z) -> K), fst : E -> S3.
   A1 generic: Omega ((x : S) * B x, (s0, b0)) ~ (l : Omega S) * (tr l b0 = b0), first component
      ap fst; applied three times it gives Omega^3 E ~ (s : Omega^3 S3) * B3 s with first component
      ap^3 fst (ap-ap at each level).
   A2 specific: an element of B3 surf from inv (transport in z |-> (base = z) -> K is precomposition
      with (- . l^-1); three levels of J and funext).
   A3 ump3 on E gives s : S3 -> E with ev3 s = ((base, f), w); ev3 (fst o s) = (base, ap^3 fst w)
      = (base, surf) = ev3 id, so fst o s = id (ump3 injective); transport gives a section sec with
      sec base = f o (- . l) for some loop l.
   A4 (z : S3) * (base = z) is contractible, so sec base is constant, hence f.
   [D3] alternative: strengthen the S^3 axiom to its dependent form (one line, but a new axiom).

B. Invariance of the p-th power (new; the first-order computation).  On Omega Kz 3 (connected),
   with Phat k = P k o e2 and gamma = ap2 (loop sigma3).1 surf = c3:
       inv-P (y : Id (Kz 3) pt pt) : Id (O2 (K (dbl p)) (Phat p y)) (ap2 (\ z -> Phat p (trans y z)) gamma) refl
   B1 first-order formula, by induction on k:
       ap2 (\ z -> Phat (suc k) (trans y z)) gamma = pow (suc k) (W (Phat (suc k) y) ((iota (dbl k)).1 (Phat k y)))
      Step: Phat (k+1) z = (c2 (e2 z)) (Phat k z); two-variable chain rule at the base point
      (Powers.ap-comp2 one level up) splits the left side into
      (i)  ap2 ev_(Phat k y) (ap2 (c2 o e2 o (y . -)) gamma): the inner 2-loop lies in O2 (M d) (c2 y),
           a SET, so its value is fixed by conn-elim on y (Omega Kz 3 is connected) from y = refl,
           where it is L0; it is W (c2 y) iotaHat, and ev of it is W (P (k+1) y) (iota (P k y));
      (ii) ap2 (c2 y) of the induction hypothesis: ap-pow, L3 (translation), L2 (stability), and
           c2 y (P (k-1) y) = P k y by definition, giving W (P (k+1) y) (iota (P k y))^k.
      The product is the (k+1)-st power (L1: W is a group map; EH for the order).
   B2 at k + 1 = p: W a (b^p) = W a refl = refl by L4.
C. Assembly: inv for f from B: u (q . r) = u q . u r (loop-mult of sigma3, ap-trans of e2), so
   f o (q . -) and Phat p o (u q . -) o (loop sigma3) are homotopic; ap2 of homotopic maps differ by
   conjugation (LoopHomotopy), trivial in Omega^2 (ThomCup.conj2).  Then S3Elim.

Size: A 450 (A1 150, A2 200, A3-A4 100); B 450; C 80.  About 1000.
Risk: A2 (three levels of transport; do it in the generic A1 form so that only the last unfolding is
specific); B(i) needs W on M d (L1 at a non-base point of M d).  Under [D2] nothing here needs to be
mere: every reduction to y = refl is into a set.

## 4. (d) Nonvanishing on CP^p: Thom division twisted by psi_m

Replace ProjectiveGysin/ProjectiveCup by an iterated equivalence.

    Divide-w (m : Nat) (not (p | m)) (d : Nat) :
      isEquiv (KZ2 -> K d) (PtMap KZ2 o (K (d+2)) pt) (\ beta -> (\ x -> (c2 d (psi m x)).1 (beta x), _))

Proof.  Thom.Thom.Divide with phi b k = thom (mu k o psi_m) b (mu as ThomCup.Divide.mu).  at-o:
smap-o (phi o k) = pow m (iota k): ThomCup sides (a)-(d) with loop (mu k o psi_m) = loop (mu k) o
loop psi_m (loop-comp), Psi.deg (g |-> g^m on the circle), ap-pow-distr, LoopAct.conj-pow.  pow m is
an equivalence on O2 (K (d+2)) because m m' = 1 + p t (inverse mod p) and pow p = refl (L4).

    nonvanishing (m : Nat) (not (p | m)) : not ((x : KZ2) -> Id (K (dbl p)) (P p (psi m x)) (pt (dbl p)))

P (k+1) o psi_m is, by definition, Divide-w applied to P k o psi_m; Divide-w (const pt) = pt0 (pointing
of c2 x).  Descending p times from `P p o psi_m = const` (pointed version: [D2], the loops of K (dbl p)
are connected) gives const one = const pt, i.e. one = 0 in Zp.
For (NV): class h is merely pointed, then equal to psi m with m = deg (H4Bilinear.H2.k2-surj and
Hom(Z,Z) = times m), m = value h = value g by V1.

Size: Divide-w 200 (copy of ThomCup with one extra loop-comp), pow-m equivalence 80, descent 80,
class h = psi m 80.  About 450.  Risk: low (pattern exists).

## 5. (e) PrimeClass and Serre for S^3

    prime-class (p prime, p = r + 2) : (alpha : Loops[S3].Om (dbl p - 1) base) * not (alpha = Loops[S3].om _ base)
    serre-S3 (N : Nat) : (k : Nat) * lt N k * (alpha : Omega^k (S3, base)) * not (alpha = refl)

Proof of prime-class: g = Stages at p - 1; alpha from Lemma 1 at o (vertical part of act L (g o),
LoopAct.vert); assume alpha = refl: act-null, Ext.Extend, h with include h = g.
- LoopCup: f = P p o u is pointwise constant, so post p f (LC h b) = c p (f refl) (post of a constant);
  by naturality of LC and post this is post p (P p) (restrict (class h)) = restrict (P p o class h);
  restrict injective (Lemma 2 at K (dbl p), n = p) gives P p o class h = const.
- (NV) contradicts it (section 4, V1, Stages' invariant).
serre-S3: a prime p > N, k = 2p (number theory track, [D8]).

Size: 250 plus the number theory.

## 6. Order of work, total, risks

Order: L4, L1 (small, independent) -> section 4 (gives x^p != 0, checks the Divide-w pattern early)
-> section 2 (post, LC, class, V1-V3; Stages can then use values) -> V4/BC -> L3, L2 -> section 3B
-> section 3A -> section 5.  Section 3A is independent of everything else and can run in parallel.

Total: about 3300 lines of .seg (plus number theory, 400-600).  An informal note (doc/serre-cups.tex)
for sections 1-3, refereed before code, is recommended [D7]: L2, 3A and 3B are new mathematics in
this style.

Main risks, in order: 3A (transport computation over S^3; fallback [D3]); L2 (exchange of Omega^2
directions); LC (coherence of the step); BC (orientation, harmless).

## 7. Decisions needed (with recommendation)

- [D1] Integral x and the coefficient Z/p only in the target (P_k = x^k . 1 through CupX), instead of
  an F_p cup product on K(F_p,2).  Recommend: yes.
- [D2] Inside a proof of a negation (everything after "assume alpha = refl", and Stages' value
  invariant), conn-elim into propositions is used freely (pointing class h, "constant implies pointed
  null").  No truncated type is formed; this is "non-vanishing as negations" of DESIGN.md section 7.
  Recommend: allow.
- [D3] S^3 dependent elimination for the based path family: derive it from ump3 (3A, about 450 lines)
  or strengthen the S^3 axiom to its dependent form.  Recommend: derive (keeps one non-dependent
  axiom, and the same lemma is needed for fib sigma in the Hopf step).
- [D4] value in Z (degree of the class as a self-map of K(Z,2)), with the invariant not (p | value),
  instead of F_p.  Recommend: Z.
- [D5] Keep the loop form and bridge with LC, rather than switching the main line to Map n (Omega Y).
  Recommend: keep loop form + LC.
- [D6] Values through Lemma 2 (class h : K(Z,2) -> K(Z,2)) at every stage, so Stages does not need the
  CP^1 equivalence cp nor `psiStar 1 u = u^q`.  Recommend: yes; tell the Stages agent before it builds cp.
- [D7] Write doc/serre-cups.tex (informal proofs of L2, LC, 3A, 3B) before code.  Recommend: yes.
- [D8] Number theory (Z/p as Ab with p . = 0 and 1 != 0, inverse mod p, at most d roots of X^d - X,
  a prime above N): port upstream Primes/Residues/PolynomialRoots into sag/serre or reuse an existing
  sag module.  Recommend: small port in sag/serre, Z/p on Fin-like normal forms as Z2.seg.
