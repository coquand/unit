# sag/serre-cups: P_k, L1, L4 and projective nonvanishing (CUPS.md sections 1 and 4)

Plan: sag/serre/CUPS.md.  Files of sag/serre are symlinked here (the closure of what is
used; sag/serre itself is not edited).  Check: `./segc sag/serre-cups all` (from unit):
83 modules, 0 failed, 0.54 s; the six files below take 0.00-0.05 s each.
No new axioms: Theory parameters as in sag/serre (univ, images, surjections; fe, propUA
derived).  No truncated type is formed, and connectedness elimination is used only where
ThomCup/Thom already use it (Thom.Divide.every); the descent needs no [D2].

## What is checked (exact names)

- **L4** `PowerTorsion`:
  - `PowK[G, r].pow-conj m : powP r = conj_m K(r., m)` in Map_*(Omega K(G,m+1), Omega K(G,m+1))
    (Doubling.Dbl with 2 replaced by r; `Mult[G].times`, `timesH`).
  - `PowK[G, r].Null[tor].pow-null m u : u^r = refl` for u in Omega K(G, m+1), given
    `tor : (x : G.A) -> times r x = 0`; `Null[tor].Two[d].pow2-null a : a^r = refl` on Omega^2 K(G, d+2).
  - `ZpTorsion[n].zp-pow2-null d a : a^p = refl` on Omega^2 K(Z/p, d+2), p = n+1, Z/p = Residues.Mod[n].ab.
  - `PowEquiv[Z, z, n, large, tor].Unit[m, y, inv].pow-equiv : isEquiv (u |-> u^m)` on Omega (Z, z)
    when u^p = refl and m y = 1 mod p (`pow-mod`: u^k = u^(k mod p)).
- **Inverse mod p** `ModInverse`: `Inverse[n, prime].inverse x nx : (y : Res) * (x y = 1)` for x /= 0
  (least element of the ideal of multiples of x, as PrimeField.NZD); `not-div-nonzero n q nd`:
  not (p | q) gives reduce q /= 0.
- **P_k** `CupPower.CupPower[n]` (D1): `P : (k : Nat) -> KZ2 -> K(Z/p, dbl k)`,
  `P zero x = one`, `P (suc k) x = ((CupX.Cup[Z/p, dbl k].c2).1 x).1 (P k x)`;
  `P-suc` (refl), `P-pt k : P (suc k) o = pt`.
- **L1** `Translate`: for e : Omega(Z, z0) ~pt (X, x0): `Translate[Z,z0,X,x0,e].mu a x = e (e^-1 a . e^-1 x)`,
  `muP a : (X, x0) ->pt (X, a)`, `W a = loop^2 (muP a) : Omega^2 (X, x0) -> Omega^2 (X, a)`,
  `W-mult a u v : W a (u . v) = W a u . W a v`, `W-refl a`, `mu-x0 : muP x0 = ptid` (ptEqInd),
  `W-x0 ... w : W x0 w = w`, `loop-ptid`; instance `KTranslate[G, m].Tr` on K(G, m).
- **Section 4** `TwistedDivide`, `Nonvanishing`:
  - `SmapThom[Y, y0].smap-thom G : smap-o (thom G o) = loop^2 G gam0` for every pointed
    G : K(Z,2) ->pt Y, `gam0 = loop e1^-1 g0`.
  - `DivideW[n, large, q, y, inv, d]`: `norm-w k : smap-o (phi-w o k) = (iota k)^q`;
    `divide-w : (KZ2 -> K(Z/p,d)) ~ Map_*(KZ2, K(Z/p,d+2))`;
    `divide-xdot-w beta : divide-w beta = xdot-w beta = (x |-> c2 (psi_q x) (beta x), _)`.
  - `const-pt`: a pointed map that is pointwise the base point is the constant pointed map
    (explicit homotopy; no truncation).
  - `Nonvanishing[n, prime, q, nq]`: `descend k : Null (k+1) -> Null k`, `no-null k : Null k -> Empty`,
    `nonconstant k : not ((c : K(Z/p, 2k+2)) * ((x : KZ2) -> P (k+1) (psi_q x) = c))`,
    `nonvanishing` (k + 1 = p), where `Null k = (x : KZ2) -> P k (psi_q x) = pt` and
    `nq : reduce q /= 0`.
  - `nonvanishing-div n prime q (nd : not (Div (suc n) q)) : not ((c : K(Z/p, 2p)) * ((x : KZ2) -> P p (psi_q x) = c))`.
    This is CUPS.md (NV) for psi_q (Psi.Psi[q].psi), q a natural number.

## Changes with respect to CUPS.md

1. Section 4 needs the inverse of q mod p ("m m' = 1 + p t"); it was listed under [D8]
   (number theory) but not available in sag/serre-arith.  Proved here (ModInverse, 70 lines).
2. The descent needs no [D2]: from `P p o psi = const` (pointwise) the pointed version is
   obtained by an explicit homotopy (`const-pt`), and `P (k+1) o = pt` holds by `P-pt`.
   The theorem is in fact proved for every power k+1 >= 1, not only k+1 = p.
3. norm-w is not a copy of ThomCup's sides (a)-(d): one generic lemma `smap-thom`
   (side (a) for an arbitrary pointed G, then loop-ap and loop-comp) reduces it to
   Psi.deg2, Psi.loop-pow and ThomCup.Divide.norm.
4. L1 is stated generically for a pointed equivalence Omega Z ~pt X, which covers K(G, m)
   (instance KTranslate) and, given a pointed equivalence Omega Map_*(K d, K(d+3)) ~pt M d,
   the space M d; that equivalence (PtMapLoops at pt0 composed with postcomposition by e^-1)
   is not built yet.  W-x0 is the "W pt = id" of CUPS; translation at non-base points of M d
   as used in 3B(i) is left to the section 3 work.

## Sections 3-5 of doc/serre-cups.pdf (2026-12-05, three parallel workers, merged)

Check: `./segc sag/serre-cups all`: 126 modules, 0 failed, 4.4 s; new modules <= 0.7 s each
(PowerFormula 0.65 s).  More sag/serre files are now symlinked (SourceS3 and its closure,
Extension, LoopAct, Stages, ...); the SourceS3 block is imported BEFORE Psi in All.seg
(MapFib declares a local Psi).  The file module for post_n is JoinPost (Post clashes with
HomotopyClasses' module Post).

- **Section 3 (laws)**: `Transpose.Transp.LB.transpose` (Lemma T, sign -1, for evaluation);
  `Exchange.Exch.exch` ((e:X), four uses of T, sign +1; `flat`, `flat-inj`); general bipointed
  T/X not formalised.  `Uniq2.Uniq2[N, n0, tN].uniq2`, `val-equiv`.  **L2** `Stability.Stab[Gr,d].L2`,
  Z/p instance `L2Zp[n,d].L2`.  **L3** `Additivity.Add[Gr,d'].L3-pt` (pointed) and `.L3`
  (d = d'+2, no case split: S(F) is a proposition for every d >= 2, conn-elim on K(Z,2)),
  instance `L3Zp[n,d'].L3`.
- **Section 4 (loop form)**: `JoinPost.Post[A,X,X',v].post`, post (1) refl, (2) `PostComp.post-comp`,
  (3) `PostConst.post-const` (direct, by J).  `LoopCommute.Step.S`, `LoopCommute.LC` with
  `(LC n).2 l : LC_n (ap c_n l) = c_n l`; compat (a) `LC-include` (refl).  `ClassValue`:
  `deg`, `Class[Y,y0,u].cls`, `value`, **V1** `V1`, `value-V1`, `value-bot`; `deg-id = 1`,
  `deg-psi q = q`, `DegPsi.deg-comp : deg (w o psi_q) = q deg w`, `Winv-tr`.
- **Section 5 (LoopCup)**: `TranslateMore` (L1(2) `Trans2.W-tr`, `apt-W`; L1(3) on M_d by the
  pointwise sum, `Ptw.ev-mu`, `ev-W`; `WM-zero`), `IotaHat.Hat.norm` (L0 at a point),
  `e2-c3`, `ChainRule.Chain.chain`, **B1** `PowerFormula.Power[n,l2,l3,y].b1`, **B2** `.b2`,
  **LoopCup** `LoopCup.LoopCupS3[n, S3, base, surf, ump3, s3elim].loopcup q : f q = f refl`,
  f = P_p o e2 o Omega sigma3, with L2/L3 discharged (CupLaws.L3 is stated with ap^2,
  Additivity's with Omega^2 (F, refl): bridged by `loop2-refl`).  Hypotheses: Theory
  parameters, the S^3 axiom, and S3Elim (segment parameter, used once).

## Values, first stage, assembly (2026-12-05 evening, three parallel workers, merged)

Check: `./segc sag/serre-cups all`: 136 modules, 0 failed, 4.8 s cold; every new module <= 0.31 s.
**`SerreS3Final.SerreS3Final[S3, base, surf, ump3, s3elim].serre-S3 N : (k : Nat) * N < k+1 *
Nontrivial-at k`** (alpha in Loops[S3].Om k base = Omega^(k+1), not (alpha = refl)): Serre for
S^3, hypotheses the Theory parameters, the S^3 axiom and S3Elim only.

- **Stages needs no V2 and no class-level V3.** Stages.Induction's parameters are `value` and
  `valuePower` on Lmap 1 only.  `StagesPointed.Induction` (new; sag/serre not edited): value in Z,
  valuePower asked only for POINTED u (Stages applies it to bot m G, bot-pt), and a stage records
  value (bot G) = pos v with v /= 0 mod p (so all values are natural; NV only meets pos m).
- **(VP)** by V3 at level 1 instead of V2: `LCNatural.LCNat[A, A', X, f, x0].lc-nat n g :
  LC_n (act (pre_n f) g) = pre_n f (LC_n g)` (all n; bottom lemmas for paths x = y so that the
  coherences are J); `ValuePower.PostPre.post-pre1`; `V3.cls-psi G : cls 0 (psiStar 1 G) =
  cls 0 G . psi_k` (every G); `value-power Y y0 u k G pt` from BottomDegree (psiStar_k u = u^k,
  pointed u) and DegPsi.deg-comp.
- **(BC)** `FirstStage[S3, base, surf, ump3]`: `g0`, `g0-pt`, `g0-value : value 0 g0 = pos 1`, with
  circle data (refl, surf) (no inversion needed).  `FirstStageLemmas` (Delta D f, yon = J on p,
  coh1 = coherence of a path c_1 x = (h, k, H) in J 1, PW = LC_1/post_1 pointwise, GenQ/claimQ,
  Funext2), `FirstStageGen.Gen[Y, y0, u, h2]` (`tr`: null-at b p = (ap^2 pre_p H0)^-1 by J on
  general p; THEOREM `main`: Winv (w o) (ap2 w gam0) = Winv (u refl) (ap^2 u (D h2)), w = cls 0 g0),
  `FirstStage` (D h2 = surf, IotaHat.gam0 = TwistedDivide.gam0, sigma3-ev, e2-c3, band2-gam0).
- **NV** `NV.NV[n, prime, w, m, dw, nm, z].nv` (UNIQ2 + nonvanishing; pointing by conn-elim
  into not not (x = o), D2).  **Prime class** `PrimeClass.PrimeClass[..10 params].prime-class`
  (note section 7; the four Stages inputs as parameters, u = LoopCupS3[zero, ..].LC.u, which does
  not depend on p); `SerreS3.SerreS3` (primeAbove N, k+1 = 2p); `SerreS3Final` instantiates
  the four inputs with FirstStage and ValuePower (FirstStage.u and LoopCup's u are the same term).

## S3Elim from the S^3 axiom (2026-12-05 night)

Check: `./segc sag/serre-cups all`: 137 modules, 0 failed, 5.2 s cold; `Sojakova` 84 declarations,
<= 0.02 s each.  **`SerreS3Final.SerreS3Final[S3, base, surf, ump3].serre-S3 N`**: Serre for S^3,
hypotheses the Theory parameters and the S^3 axiom only (s3elim is no longer a parameter; it is
`Sojakova.Elim[S3, base, surf, ump3].s3elim`).  doc/serre-cups.tex: Definition h:selim (the statement)
and Proposition p:selim (its proof, replacing Remark r:sojakova).

- `Sojakova.Decode[A, a0, K, f]`: P z = (a0 = z) -> K, E = Sigma P, e0 = (a0, f), T p = (r |-> f (r . p))
  pointed by refl (r . refl = r by definition of trans, then eta); `dec` (pair path, J on p),
  `D : Fib T ->pt Omega E`, `dec-fst`, `compat : D ; loop fst = fpr` (homotopy refl at the base point).
- `Sojakova.Funext2Inj[B, Y, phi].inj`: a 2-loop beta of B -> Y at phi with ap^2 ev_b beta = refl for
  all b is refl (happly and ap happly are equivalences; `val` computes the value at b).
- `Sojakova.Elim.Run[K, f, hyp]`: `hT` (ap^2 T surf = refl from hyp, apt-comp), `x2`, `x1` (omega-fib
  twice, LoopIso.loop-pe-equiv), `w = loop^2 D x1`, `proj : loop^3 fst w = surf`; `s` (pointed-up at E,
  locked after `s-eq`), `sfst : s ; fst = id` (pointed-up at S3, `ev-id` by loop-ptid), `eps`, `Sg`
  (constant on the singleton), `snd-tr` (J on the pointing of s), `const : f q = f refl`.
- Only the families z |-> ((base = z) -> K) are eliminated into; no general dependent eliminator.

## Open / next

- (done 2026-12-05) Hopf: HopfS3 (S^3 axiom for the fibre H of t : S^2 -> K(Z,2), ump3) and
  HopfS2.SerreS2.serre-S2 (Serre for S^2 from the Theory parameters and the S^2 axiom; no new
  axioms).  Files Hopf{Gen,Lift,Loops,Fix,Chain,Ext,ExtNat,S3,S2}.seg; see doc/serre-cups.tex
  Remark r:hopfcode.
- (done 2026-12-06) Duplicates removed: e2/e2i/gam0/c3 are SourceS3's (now top level; IotaHat
  and its users open SourceS3; the locked Lev.eA two serves); sigma3/Ls/u live once in
  LoopCup.LoopClass (SourceS3.sigma3; LoopCup, FirstStage, PrimeClass, SerreS3 use it);
  PrimeClass.Attach and Extension.Null share Extension.Maps.Vertical; HopfGen.two-three was
  Whitehead.cancel-equiv; HopfS2.loop-trunc moved to TruncationProps next to loop-conn.
- (done 2026-12-06) `--opened` audit of Hopf*.seg: alias chains (b0/L/gam/H re-declared in
  HopfChain, HopfS3, HopfS2; L/r0/kx/ky/VX/VY/post in ExtNat, L in FixNat) replaced by the
  instances' names: 22489 -> 18625 openings, every declaration <= 0.04 s.  Left: FixConv.L vs
  Ext.L (one notion, declared in two modules with different parameters: ~600 openings in
  ExtNat.last); cnv-nat-base, Phi-nat, ump3, p3 open lemma proofs (trans-refl-l, trans-cancel,
  sym-sym, transport-fib, eqind) to see that both sides are refl at refl; Null.image-psi opens
  Degree.Lm/umap/lemma1/sph (Degree's Lm n is Lemma 1 at o, by definition).
- compat (c) in X, V2 (products), compat (e): not needed for the theorem.
