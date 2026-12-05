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

## Open / next

- The bridge to (NV) for the class of h: `class h = psi_m` with m = deg (class h)
  (H4Bilinear.H2.k2-surj, Hom(Z,Z) = times m) needs section 2 (class, deg, V1); not started.
  With it, `nonvanishing-div` applies at q = value g (Stages' invariant `not (p | value g)`).
- L1 on M d (the pointed equivalence above), L2, L3, LC, S3Elim (sections 1-3): not started
  (L2, LC, 3A, 3B are the hard points of doc/serre-cups.tex).
