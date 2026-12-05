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

## Open / next

- **BC (first stage, value g0 = +-1): the note's route (compat (e) at n = 1) does not work.**
  (e) is about the fibre over o, which sees only w o and a 1-path, not ap^2 w gam0 (on the
  S^3 side at most the value mod 2, via Hopf).  Proposed route: J on p : o = b in cls-eq,
  then compute ap^2 w gam0 from g0 = Extend[0, \b. refl, H_surf] through the circle data
  (refl, surf), sigma3, e2 (`Winv-tr` handles the conjugations); est. 300-500 lines.
  doc/serre-cups.tex Remark r:values must be corrected.
- V2 (needs compat (d), products) and hence `valuePower`; class half of V3 (needs compat (c)
  in A); compat (c) in X (~300 lines, nothing uses it yet).  Stages is not yet fed.
- Duplicates: IotaHat.e2/c3/gam0 and LoopCup.sigma3/sigma3-ev repeat SourceS3's notions but
  are not convertible with them (SourceS3.e2 = Lev.eA two, IotaHat.e2 = KK.e two); unify.
- Section 6 of the note (assembly: prime class, serre-S3) and the bridge class h = psi_m (NV).
- S3Elim from ump3 (Remark r:sojakova).
