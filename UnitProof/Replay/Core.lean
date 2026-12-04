module

public import UnitProof.Replay.Level

/-!
# Replaying the main judgements: the core

UnitProof/Replay/Core.lean -- certificates for `IsType`, `HasType`, `TyEq`
and `DefEq`, and their replay. A certificate names the rule at each node and
carries the indices that the goal does not determine. Where a rule goes under
a hypothesis or a definition whose type the premises do not show to be a
type, the certificate also carries that evidence, so that the extended
context is known to be valid.

Replay is goal-directed and proof-carrying: `Cert.replayHasType Γ hv c t A`
either fails or returns a proof of `HasType Γ t A`. It is therefore sound by
construction; no separate soundness proof is needed.

This file covers the rules of universes, products, sums, identity types,
levels, constraint products, local definitions, references without instance
steps, conversion and cumulativity. A certificate for any other rule (data
types, records, module instances) fails to replay, which loses completeness
but never soundness; those rules are added separately.

## Main definitions

* `Unit.Kernel.Cert`: certificates.
* `Unit.Kernel.Cert.replayIsType`, `Unit.Kernel.Cert.replayHasType`,
  `Unit.Kernel.Cert.replayTyEq`, `Unit.Kernel.Cert.replayDefEq`: replay.
-/

@[expose] public section

namespace Unit.Kernel

/-- a proof that two terms are equal, when `Tm.eqb` says so -/
def teq (x y : Tm) : Option (PLift (x = y)) :=
  if h : Tm.eqb x y = true then some ⟨Tm.eqb_sound _ _ h⟩ else none

/-- a proof that two levels are equal -/
def leq (x y : Lvl) : Option (PLift (x = y)) :=
  if h : x = y then some ⟨h⟩ else none

/-- a proof that a level is well formed -/
def lwf (Γ : Ctx) (l : Lvl) : Option (PLift (LvWF Γ l)) :=
  if h : LvWF Γ l then some ⟨h⟩ else none

/-- a proof that a constraint is well formed -/
def cwf (Γ : Ctx) (c : Cstr) : Option (PLift (CstrWF Γ c)) :=
  if h : CstrWF Γ c then some ⟨h⟩ else none

/-- the type of a slot with no instance steps, with the proof -/
def refType (Γ : Ctx) (i : Nat) : Option (Σ' A : Tm, PLift (∃ e, resolve Γ i [] = some e ∧ e.typeOf = some A)) :=
  match _hr : resolve Γ i [] with
  | some e =>
    match he : e.typeOf with
    | some A => some ⟨A, ⟨⟨e, rfl, he⟩⟩⟩
    | none => none
  | none => none

/-- the body of a definition at a slot with no instance steps, with the proof -/
def refDefn (Γ : Ctx) (i : Nat) : Option (Σ' A t : Tm, PLift (resolve Γ i [] = some (.defn A t))) :=
  match _hr : resolve Γ i [] with
  | some (.defn A t) => some ⟨A, t, ⟨rfl⟩⟩
  | _ => none

/-- A certificate for a judgement of the kernel: the rule at the root, the
indices the goal does not determine, and the certificates of the premises. -/
inductive Cert where
  -- `IsType`
  /-- a small type, in `U l` -/
  | tyUniv (l : Lvl) (c : Cert)
  /-- a product of types -/
  | tyPi (cA cB : Cert)
  /-- a sum of types -/
  | tySig (cA cB : Cert)
  /-- a level product -/
  | tyLpi (c : Cert)
  /-- a constraint product -/
  | tyCpi (c : Cert)
  /-- a type under a local definition: its type is a type, its body has it -/
  | tyLet (cA ct cB : Cert)
  -- `HasType`
  /-- a slot of the context, without instance steps -/
  | ref
  /-- a universe -/
  | univ
  /-- a product of small types -/
  | pi (l m : Lvl) (cA cB : Cert)
  /-- an abstraction -/
  | lam (cA cb : Cert)
  /-- an application, at the product `pi A B` -/
  | app (A B : Tm) (cf ca : Cert)
  /-- a sum of small types -/
  | sig (l m : Lvl) (cA cB : Cert)
  /-- a pair; `cA` shows that the first component's type is a type -/
  | pair (cA cB ca cb : Cert)
  /-- the first projection, from the sum `sig _ B` -/
  | fst (B : Tm) (c : Cert)
  /-- the second projection, from the sum `sig A B` -/
  | snd (A B : Tm) (c : Cert)
  /-- an identity type -/
  | id (cA cx cy : Cert)
  /-- reflexivity, with the type in `U l` -/
  | refl (l : Lvl) (cA ca : Cert)
  /-- path induction, with the type in `U l` and the motive in `U m` -/
  | J (l m : Lvl) (cA cx cC cd cy cp : Cert)
  /-- a level abstraction -/
  | llam (c : Cert)
  /-- a level application, at the level product `lpi A` -/
  | lapp (A : Tm) (c : Cert)
  /-- an element of a constraint product -/
  | cpiIntro (c : Cert)
  /-- using an element of the constraint product `cpi k A` -/
  | cpiElim (k : Cstr) (A : Tm) (c : Cert) (h : HoldsCert)
  /-- a local definition whose body has the type `B`; `cA` shows that the
  type of the definition is a type -/
  | letE (B : Tm) (cA ct cb : Cert)
  /-- cumulativity from `U l` -/
  | cumul (l : Lvl) (c : Cert) (h : LeCert)
  /-- conversion from the type `A` -/
  | conv (A : Tm) (c ce : Cert)
  -- `TyEq`
  /-- equal small types, in `U l` -/
  | eqUniv (l : Lvl) (c : Cert)
  /-- reflexivity -/
  | eqRefl (c : Cert)
  /-- symmetry -/
  | eqSymm (c : Cert)
  /-- transitivity through `B` -/
  | eqTrans (B : Tm) (c1 c2 : Cert)
  /-- products; `cA` shows that the left domain is a type -/
  | eqPi (cA c1 c2 : Cert)
  /-- sums; `cA` shows that the left first component is a type -/
  | eqSig (cA c1 c2 : Cert)
  /-- level products -/
  | eqLpi (c : Cert)
  /-- constraint products -/
  | eqCpi (c : Cert)
  /-- a type under a local definition; `cA` shows that its type is a type -/
  | eqZeta (cA ct cB : Cert)
  -- `DefEq`
  /-- reflexivity -/
  | dRefl (c : Cert)
  /-- symmetry -/
  | dSymm (c : Cert)
  /-- transitivity through `b` -/
  | dTrans (b : Tm) (c1 c2 : Cert)
  /-- conversion from the type `A` -/
  | dConv (A : Tm) (c ce : Cert)
  /-- cumulativity from `U l` -/
  | dCumul (l : Lvl) (c : Cert) (h : LeCert)
  /-- universes at equal levels -/
  | dUniv (h : HoldsCert)
  /-- products, the domains in `U l` and the codomains in `U m`; `cA` shows
  that the left domain is a type -/
  | dPi (l m : Lvl) (cA c1 c2 : Cert)
  /-- abstractions -/
  | dLam (cA cb : Cert)
  /-- applications, at the product `pi A B` -/
  | dApp (A B : Tm) (cf ca : Cert)
  /-- sums, as for products -/
  | dSig (l m : Lvl) (cA c1 c2 : Cert)
  /-- pairs; `cA` shows that the first component's type is a type -/
  | dPair (cA cB ca cb : Cert)
  /-- first projections, from the sum `sig _ B` -/
  | dFst (B : Tm) (c : Cert)
  /-- second projections, from the sum `sig A B` -/
  | dSnd (A B : Tm) (c : Cert)
  /-- identity types -/
  | dId (cA cx cy : Cert)
  /-- reflexivity, with the type in `U l` -/
  | dRefl' (l : Lvl) (cA ca : Cert)
  /-- path induction, with the type in `U l` and the motive in `U m` -/
  | dJ (l m : Lvl) (cA cx cC cd cy cp : Cert)
  /-- level abstractions -/
  | dLlam (c : Cert)
  /-- level applications, at the level product `lpi A` -/
  | dLapp (A : Tm) (c : Cert) (h : HoldsCert)
  /-- elements of a constraint product -/
  | dCpiIntro (c : Cert)
  /-- elements of the constraint product `cpi k A`, where `k` holds -/
  | dCpiElim (k : Cstr) (A : Tm) (c : Cert) (h : HoldsCert)
  /-- β for functions, at the product `pi A B` -/
  | beta (A B : Tm) (cA cb ca : Cert)
  /-- η for functions -/
  | eta (c : Cert)
  /-- β for the first projection, from the sum `sig _ B` -/
  | fstBeta (B : Tm) (c : Cert)
  /-- β for the second projection, from the sum `sig A B` -/
  | sndBeta (A B : Tm) (c : Cert)
  /-- η for pairs -/
  | pairEta (c : Cert)
  /-- β for path induction -/
  | jBeta (c : Cert)
  /-- β for levels, at the type `A` of the body -/
  | lbeta (A : Tm) (c : Cert)
  /-- η for levels -/
  | leta (c : Cert)
  /-- δ for a slot without instance steps -/
  | delta
  /-- ζ, the body having the type `B`; `cA` shows that the type of the
  definition is a type -/
  | zeta (B : Tm) (cA ct cb : Cert)
  deriving Inhabited

mutual

/-- replay a certificate for `IsType Γ X` -/
def Cert.replayIsType (Γ : Ctx) (hv : ValidContext Γ) : Cert → (X : Tm) → Option (PLift (IsType Γ X))
  | .tyUniv l c, X => do
    let ⟨h⟩ ← c.replayHasType Γ hv X (.U l)
    pure ⟨.univ h⟩
  | .tyPi cA cB, .pi A B => do
    let ⟨hA⟩ ← cA.replayIsType Γ hv A
    let ⟨hB⟩ ← cB.replayIsType (.hyp A :: Γ) (.hyp hA) B
    pure ⟨.pi hA hB⟩
  | .tySig cA cB, .sig A B => do
    let ⟨hA⟩ ← cA.replayIsType Γ hv A
    let ⟨hB⟩ ← cB.replayIsType (.hyp A :: Γ) (.hyp hA) B
    pure ⟨.sig hA hB⟩
  | .tyLpi c, .lpi A => do
    let ⟨h⟩ ← c.replayIsType (.lvl :: Γ) (.lvl hv) A
    pure ⟨.lpi h⟩
  | .tyCpi c, .cpi k A => do
    let ⟨hk⟩ ← cwf Γ k
    let ⟨h⟩ ← c.replayIsType (.cstr k :: Γ) (.cstr hv hk) A
    pure ⟨.cpi hk h⟩
  | .tyLet cA ct cB, .letE A t B => do
    let ⟨hA⟩ ← cA.replayIsType Γ hv A
    let ⟨ht⟩ ← ct.replayHasType Γ hv t A
    let ⟨hB⟩ ← cB.replayIsType (.defn A t :: Γ) (.defn hA ht) B
    pure ⟨.letE ht hB⟩
  | _, _ => none

/-- replay a certificate for `HasType Γ x T` -/
def Cert.replayHasType (Γ : Ctx) (hv : ValidContext Γ) : Cert → (x T : Tm) → Option (PLift (HasType Γ x T))
  | .ref, .ref i [], T =>
    if hi : i < Γ.length then do
      let ⟨A, ⟨hr⟩⟩ ← refType Γ i
      let ⟨e⟩ ← teq T A
      pure ⟨by
        obtain ⟨en, hres, hty⟩ := hr
        rw [e]; exact .ref (.root hv hi) hres hty⟩
    else none
  | .univ, .U l, T => do
    let ⟨e⟩ ← teq T (.U (.suc l))
    let ⟨hl⟩ ← lwf Γ l
    pure ⟨by rw [e]; exact .univ hv hl⟩
  | .pi l m cA cB, .pi A B, T => do
    let ⟨e⟩ ← teq T (.U (.max l m))
    let ⟨hA⟩ ← cA.replayHasType Γ hv A (.U l)
    let ⟨hB⟩ ← cB.replayHasType (.hyp A :: Γ) (.hyp (.univ hA)) B (.U (Lvl.shift 1 m))
    pure ⟨by rw [e]; exact .pi hA hB⟩
  | .lam cA cb, .lam b, .pi A B => do
    let ⟨hA⟩ ← cA.replayIsType Γ hv A
    let ⟨hb⟩ ← cb.replayHasType (.hyp A :: Γ) (.hyp hA) b B
    pure ⟨.lam hA hb⟩
  | .app A B cf ca, .app f a, T => do
    let ⟨e⟩ ← teq T (B.inst a)
    let ⟨hf⟩ ← cf.replayHasType Γ hv f (.pi A B)
    let ⟨ha⟩ ← ca.replayHasType Γ hv a A
    pure ⟨by rw [e]; exact .app hf ha⟩
  | .sig l m cA cB, .sig A B, T => do
    let ⟨e⟩ ← teq T (.U (.max l m))
    let ⟨hA⟩ ← cA.replayHasType Γ hv A (.U l)
    let ⟨hB⟩ ← cB.replayHasType (.hyp A :: Γ) (.hyp (.univ hA)) B (.U (Lvl.shift 1 m))
    pure ⟨by rw [e]; exact .sig hA hB⟩
  | .pair cA cB ca cb, .pair a b, .sig A B => do
    let ⟨hA⟩ ← cA.replayIsType Γ hv A
    let ⟨hB⟩ ← cB.replayIsType (.hyp A :: Γ) (.hyp hA) B
    let ⟨ha⟩ ← ca.replayHasType Γ hv a A
    let ⟨hb⟩ ← cb.replayHasType Γ hv b (B.inst a)
    pure ⟨.pair hB ha hb⟩
  | .fst B c, .fst p, A => do
    let ⟨h⟩ ← c.replayHasType Γ hv p (.sig A B)
    pure ⟨.fst h⟩
  | .snd A B c, .snd p, T => do
    let ⟨e⟩ ← teq T (B.inst (.fst p))
    let ⟨h⟩ ← c.replayHasType Γ hv p (.sig A B)
    pure ⟨by rw [e]; exact .snd h⟩
  | .id cA cx cy, .id A x y, .U l => do
    let ⟨hA⟩ ← cA.replayHasType Γ hv A (.U l)
    let ⟨hx⟩ ← cx.replayHasType Γ hv x A
    let ⟨hy⟩ ← cy.replayHasType Γ hv y A
    pure ⟨.id hA hx hy⟩
  | .refl l cA ca, .refl a, .id A x y => do
    let ⟨ex⟩ ← teq x a
    let ⟨ey⟩ ← teq y a
    let ⟨hA⟩ ← cA.replayHasType Γ hv A (.U l)
    let ⟨ha⟩ ← ca.replayHasType Γ hv a A
    pure ⟨by rw [ex, ey]; exact .refl hA ha⟩
  | .J l m cA cx cC cd cy cp, .J A x C d y p, T => do
    let ⟨e⟩ ← teq T (apps C [y, p])
    let ⟨hA⟩ ← cA.replayHasType Γ hv A (.U l)
    let ⟨hx⟩ ← cx.replayHasType Γ hv x A
    let ⟨hC⟩ ← cC.replayHasType Γ hv C
      (.pi A (.pi (.id (A.shift 1) (x.shift 1) (.var 0)) (.U (Lvl.shift 2 m))))
    let ⟨hd⟩ ← cd.replayHasType Γ hv d (apps C [x, .refl x])
    let ⟨hy⟩ ← cy.replayHasType Γ hv y A
    let ⟨hp⟩ ← cp.replayHasType Γ hv p (.id A x y)
    pure ⟨by rw [e]; exact .J hA hx hC hd hy hp⟩
  | .llam c, .llam t, .lpi A => do
    let ⟨h⟩ ← c.replayHasType (.lvl :: Γ) (.lvl hv) t A
    pure ⟨.llam h⟩
  | .lapp A c, .lapp t l, T => do
    let ⟨e⟩ ← teq T (A.instL l)
    let ⟨hl⟩ ← lwf Γ l
    let ⟨h⟩ ← c.replayHasType Γ hv t (.lpi A)
    pure ⟨by rw [e]; exact .lapp h hl⟩
  | .cpiIntro c, t, .cpi k A => do
    let ⟨hk⟩ ← cwf Γ k
    let ⟨h⟩ ← c.replayHasType (.cstr k :: Γ) (.cstr hv hk) (Tm.shift 1 t) A
    pure ⟨.cpiIntro hk h⟩
  | .cpiElim k A c hc, t, T => do
    let ⟨e⟩ ← teq T A.unbind
    let ⟨h⟩ ← c.replayHasType Γ hv t (.cpi k A)
    let ⟨hh⟩ ← hc.replay Γ k
    pure ⟨by rw [e]; exact .cpiElim h hh⟩
  | .letE B cA ct cb, .letE A t b, T => do
    let ⟨e⟩ ← teq T (B.inst t)
    let ⟨hA⟩ ← cA.replayIsType Γ hv A
    let ⟨ht⟩ ← ct.replayHasType Γ hv t A
    let ⟨hb⟩ ← cb.replayHasType (.defn A t :: Γ) (.defn hA ht) b B
    pure ⟨by rw [e]; exact .letE ht hb⟩
  | .cumul l c hc, A, .U m => do
    let ⟨h⟩ ← c.replayHasType Γ hv A (.U l)
    let ⟨hle⟩ ← hc.replay Γ l m
    let ⟨hm⟩ ← lwf Γ m
    pure ⟨.cumul h hle hm⟩
  | .conv A c ce, t, T => do
    let ⟨h⟩ ← c.replayHasType Γ hv t A
    let ⟨he⟩ ← ce.replayTyEq Γ hv A T
    pure ⟨.conv h he⟩
  | _, _, _ => none

/-- replay a certificate for `TyEq Γ X Y` -/
def Cert.replayTyEq (Γ : Ctx) (hv : ValidContext Γ) : Cert → (X Y : Tm) → Option (PLift (TyEq Γ X Y))
  | .eqUniv l c, X, Y => do
    let ⟨h⟩ ← c.replayDefEq Γ hv X Y (.U l)
    pure ⟨.univ h⟩
  | .eqRefl c, X, Y => do
    let ⟨e⟩ ← teq X Y
    let ⟨h⟩ ← c.replayIsType Γ hv X
    pure ⟨by rw [← e]; exact .refl h⟩
  | .eqSymm c, X, Y => do
    let ⟨h⟩ ← c.replayTyEq Γ hv Y X
    pure ⟨.symm h⟩
  | .eqTrans B c1 c2, X, Y => do
    let ⟨h1⟩ ← c1.replayTyEq Γ hv X B
    let ⟨h2⟩ ← c2.replayTyEq Γ hv B Y
    pure ⟨.trans h1 h2⟩
  | .eqPi cA c1 c2, .pi A B, .pi A' B' => do
    let ⟨hA⟩ ← cA.replayIsType Γ hv A
    let ⟨h1⟩ ← c1.replayTyEq Γ hv A A'
    let ⟨h2⟩ ← c2.replayTyEq (.hyp A :: Γ) (.hyp hA) B B'
    pure ⟨.pi h1 h2⟩
  | .eqSig cA c1 c2, .sig A B, .sig A' B' => do
    let ⟨hA⟩ ← cA.replayIsType Γ hv A
    let ⟨h1⟩ ← c1.replayTyEq Γ hv A A'
    let ⟨h2⟩ ← c2.replayTyEq (.hyp A :: Γ) (.hyp hA) B B'
    pure ⟨.sig h1 h2⟩
  | .eqLpi c, .lpi A, .lpi B => do
    let ⟨h⟩ ← c.replayTyEq (.lvl :: Γ) (.lvl hv) A B
    pure ⟨.lpi h⟩
  | .eqCpi c, .cpi k A, .cpi k' B => do
    let ⟨ek⟩ ← (if h : k = k' then some ⟨h⟩ else none : Option (PLift (k = k')))
    let ⟨hk⟩ ← cwf Γ k
    let ⟨h⟩ ← c.replayTyEq (.cstr k :: Γ) (.cstr hv hk) A B
    pure ⟨by rw [← ek]; exact .cpi hk h⟩
  | .eqZeta cA ct cB, .letE A t B, Y => do
    let ⟨e⟩ ← teq Y (B.inst t)
    let ⟨hA⟩ ← cA.replayIsType Γ hv A
    let ⟨ht⟩ ← ct.replayHasType Γ hv t A
    let ⟨hB⟩ ← cB.replayIsType (.defn A t :: Γ) (.defn hA ht) B
    pure ⟨by rw [e]; exact .zeta ht hB⟩
  | _, _, _ => none

/-- replay a certificate for `DefEq Γ x y T` -/
def Cert.replayDefEq (Γ : Ctx) (hv : ValidContext Γ) :
    Cert → (x y T : Tm) → Option (PLift (DefEq Γ x y T))
  | .dRefl c, x, y, T => do
    let ⟨e⟩ ← teq x y
    let ⟨h⟩ ← c.replayHasType Γ hv x T
    pure ⟨by rw [← e]; exact .refl h⟩
  | .dSymm c, x, y, T => do
    let ⟨h⟩ ← c.replayDefEq Γ hv y x T
    pure ⟨.symm h⟩
  | .dTrans b c1 c2, x, y, T => do
    let ⟨h1⟩ ← c1.replayDefEq Γ hv x b T
    let ⟨h2⟩ ← c2.replayDefEq Γ hv b y T
    pure ⟨.trans h1 h2⟩
  | .dConv A c ce, x, y, T => do
    let ⟨h⟩ ← c.replayDefEq Γ hv x y A
    let ⟨he⟩ ← ce.replayTyEq Γ hv A T
    pure ⟨.conv h he⟩
  | .dCumul l c hc, x, y, .U m => do
    let ⟨h⟩ ← c.replayDefEq Γ hv x y (.U l)
    let ⟨hle⟩ ← hc.replay Γ l m
    let ⟨hm⟩ ← lwf Γ m
    pure ⟨.cumul h hle hm⟩
  | .dUniv hc, .U l, .U m, T => do
    let ⟨e⟩ ← teq T (.U (.suc l))
    let ⟨hl⟩ ← lwf Γ l
    let ⟨hm⟩ ← lwf Γ m
    let ⟨heq⟩ ← hc.replayEq Γ l m
    pure ⟨by rw [e]; exact .univ hv hl hm heq⟩
  | .dPi l m cA c1 c2, .pi A B, .pi A' B', T => do
    let ⟨e⟩ ← teq T (.U (.max l m))
    let ⟨hA⟩ ← cA.replayIsType Γ hv A
    let ⟨h1⟩ ← c1.replayDefEq Γ hv A A' (.U l)
    let ⟨h2⟩ ← c2.replayDefEq (.hyp A :: Γ) (.hyp hA) B B' (.U (Lvl.shift 1 m))
    pure ⟨by rw [e]; exact .pi h1 h2⟩
  | .dLam cA cb, .lam b, .lam b', .pi A B => do
    let ⟨hA⟩ ← cA.replayIsType Γ hv A
    let ⟨hb⟩ ← cb.replayDefEq (.hyp A :: Γ) (.hyp hA) b b' B
    pure ⟨.lam hA hb⟩
  | .dApp A B cf ca, .app f a, .app f' a', T => do
    let ⟨e⟩ ← teq T (B.inst a)
    let ⟨hf⟩ ← cf.replayDefEq Γ hv f f' (.pi A B)
    let ⟨ha⟩ ← ca.replayDefEq Γ hv a a' A
    pure ⟨by rw [e]; exact .app hf ha⟩
  | .dSig l m cA c1 c2, .sig A B, .sig A' B', T => do
    let ⟨e⟩ ← teq T (.U (.max l m))
    let ⟨hA⟩ ← cA.replayIsType Γ hv A
    let ⟨h1⟩ ← c1.replayDefEq Γ hv A A' (.U l)
    let ⟨h2⟩ ← c2.replayDefEq (.hyp A :: Γ) (.hyp hA) B B' (.U (Lvl.shift 1 m))
    pure ⟨by rw [e]; exact .sig h1 h2⟩
  | .dPair cA cB ca cb, .pair a b, .pair a' b', .sig A B => do
    let ⟨hA⟩ ← cA.replayIsType Γ hv A
    let ⟨hB⟩ ← cB.replayIsType (.hyp A :: Γ) (.hyp hA) B
    let ⟨ha⟩ ← ca.replayDefEq Γ hv a a' A
    let ⟨hb⟩ ← cb.replayDefEq Γ hv b b' (B.inst a)
    pure ⟨.pair hB ha hb⟩
  | .dFst B c, .fst p, .fst p', A => do
    let ⟨h⟩ ← c.replayDefEq Γ hv p p' (.sig A B)
    pure ⟨.fst h⟩
  | .dSnd A B c, .snd p, .snd p', T => do
    let ⟨e⟩ ← teq T (B.inst (.fst p))
    let ⟨h⟩ ← c.replayDefEq Γ hv p p' (.sig A B)
    pure ⟨by rw [e]; exact .snd h⟩
  | .dId cA cx cy, .id A x y, .id A' x' y', .U l => do
    let ⟨hA⟩ ← cA.replayDefEq Γ hv A A' (.U l)
    let ⟨hx⟩ ← cx.replayDefEq Γ hv x x' A
    let ⟨hy⟩ ← cy.replayDefEq Γ hv y y' A
    pure ⟨.id hA hx hy⟩
  | .dRefl' l cA ca, .refl a, .refl a', .id A x y => do
    let ⟨ex⟩ ← teq x a
    let ⟨ey⟩ ← teq y a
    let ⟨hA⟩ ← cA.replayHasType Γ hv A (.U l)
    let ⟨ha⟩ ← ca.replayDefEq Γ hv a a' A
    pure ⟨by rw [ex, ey]; exact .refl' hA ha⟩
  | .dJ l m cA cx cC cd cy cp, .J A x C d y p, .J A' x' C' d' y' p', T => do
    let ⟨e⟩ ← teq T (apps C [y, p])
    let ⟨hA⟩ ← cA.replayDefEq Γ hv A A' (.U l)
    let ⟨hx⟩ ← cx.replayDefEq Γ hv x x' A
    let ⟨hC⟩ ← cC.replayDefEq Γ hv C C'
      (.pi A (.pi (.id (A.shift 1) (x.shift 1) (.var 0)) (.U (Lvl.shift 2 m))))
    let ⟨hd⟩ ← cd.replayDefEq Γ hv d d' (apps C [x, .refl x])
    let ⟨hy⟩ ← cy.replayDefEq Γ hv y y' A
    let ⟨hp⟩ ← cp.replayDefEq Γ hv p p' (.id A x y)
    pure ⟨by rw [e]; exact .J hA hx hC hd hy hp⟩
  | .dLlam c, .llam t, .llam t', .lpi A => do
    let ⟨h⟩ ← c.replayDefEq (.lvl :: Γ) (.lvl hv) t t' A
    pure ⟨.llam h⟩
  | .dLapp A c hc, .lapp t l, .lapp t' l', T => do
    let ⟨e⟩ ← teq T (A.instL l)
    let ⟨h⟩ ← c.replayDefEq Γ hv t t' (.lpi A)
    let ⟨hl⟩ ← lwf Γ l
    let ⟨hl'⟩ ← lwf Γ l'
    let ⟨heq⟩ ← hc.replayEq Γ l l'
    pure ⟨by rw [e]; exact .lapp h hl hl' heq⟩
  | .dCpiIntro c, t, t', .cpi k A => do
    let ⟨hk⟩ ← cwf Γ k
    let ⟨h⟩ ← c.replayDefEq (.cstr k :: Γ) (.cstr hv hk) (Tm.shift 1 t) (Tm.shift 1 t') A
    pure ⟨.cpiIntro hk h⟩
  | .dCpiElim k A c hc, t, t', T => do
    let ⟨e⟩ ← teq T A.unbind
    let ⟨h⟩ ← c.replayDefEq Γ hv t t' (.cpi k A)
    let ⟨hh⟩ ← hc.replay Γ k
    pure ⟨by rw [e]; exact .cpiElim h hh⟩
  | .beta A B cA cb ca, .app (.lam b) a, y, T => do
    let ⟨ey⟩ ← teq y (b.inst a)
    let ⟨e⟩ ← teq T (B.inst a)
    let ⟨hA⟩ ← cA.replayIsType Γ hv A
    let ⟨hb⟩ ← cb.replayHasType (.hyp A :: Γ) (.hyp hA) b B
    let ⟨ha⟩ ← ca.replayHasType Γ hv a A
    pure ⟨by rw [ey, e]; exact .beta hA hb ha⟩
  | .eta c, f, y, .pi A B => do
    let ⟨ey⟩ ← teq y (.lam (.app (f.shift 1) (.var 0)))
    let ⟨h⟩ ← c.replayHasType Γ hv f (.pi A B)
    pure ⟨by rw [ey]; exact .eta h⟩
  | .fstBeta B c, .fst (.pair a b), y, A => do
    let ⟨ey⟩ ← teq y a
    let ⟨h⟩ ← c.replayHasType Γ hv (.pair a b) (.sig A B)
    pure ⟨by rw [ey]; exact .fstBeta h⟩
  | .sndBeta A B c, .snd (.pair a b), y, T => do
    let ⟨ey⟩ ← teq y b
    let ⟨e⟩ ← teq T (B.inst a)
    let ⟨h⟩ ← c.replayHasType Γ hv (.pair a b) (.sig A B)
    pure ⟨by rw [ey, e]; exact .sndBeta h⟩
  | .pairEta c, p, y, .sig A B => do
    let ⟨ey⟩ ← teq y (.pair (.fst p) (.snd p))
    let ⟨h⟩ ← c.replayHasType Γ hv p (.sig A B)
    pure ⟨by rw [ey]; exact .pairEta h⟩
  | .jBeta c, .J A x C d x' (.refl x''), y, T => do
    let ⟨e1⟩ ← teq x' x
    let ⟨e2⟩ ← teq x'' x
    let ⟨ey⟩ ← teq y d
    let ⟨h⟩ ← c.replayHasType Γ hv (.J A x C d x (.refl x)) T
    pure ⟨by rw [e1, e2, ey]; exact .jBeta h⟩
  | .lbeta A c, .lapp (.llam t) l, y, T => do
    let ⟨ey⟩ ← teq y (t.instL l)
    let ⟨e⟩ ← teq T (A.instL l)
    let ⟨hl⟩ ← lwf Γ l
    let ⟨h⟩ ← c.replayHasType (.lvl :: Γ) (.lvl hv) t A
    pure ⟨by rw [ey, e]; exact .lbeta h hl⟩
  | .leta c, t, y, .lpi A => do
    let ⟨ey⟩ ← teq y (.llam (.lapp (Tm.shift 1 t) (.var 0)))
    let ⟨h⟩ ← c.replayHasType Γ hv t (.lpi A)
    pure ⟨by rw [ey]; exact .leta h⟩
  | .delta, .ref i [], y, T =>
    if hi : i < Γ.length then do
      let ⟨A, t, ⟨hr⟩⟩ ← refDefn Γ i
      let ⟨ey⟩ ← teq y t
      let ⟨e⟩ ← teq T A
      pure ⟨by rw [ey, e]; exact .delta (.root hv hi) hr⟩
    else none
  | .zeta B cA ct cb, .letE A t b, y, T => do
    let ⟨ey⟩ ← teq y (b.inst t)
    let ⟨e⟩ ← teq T (B.inst t)
    let ⟨hA⟩ ← cA.replayIsType Γ hv A
    let ⟨ht⟩ ← ct.replayHasType Γ hv t A
    let ⟨hb⟩ ← cb.replayHasType (.defn A t :: Γ) (.defn hA ht) b B
    pure ⟨by rw [ey, e]; exact .zeta ht hb⟩
  | _, _, _, _ => none

end

/-- soundness of replay: a replayed typing certificate gives a derivation -/
theorem Cert.sound_hasType {Γ : Ctx} {hv : ValidContext Γ} {c : Cert} {t A : Tm}
    {p : PLift (HasType Γ t A)} (_ : c.replayHasType Γ hv t A = some p) : HasType Γ t A :=
  p.down

/-- soundness of replay for equality of terms -/
theorem Cert.sound_defEq {Γ : Ctx} {hv : ValidContext Γ} {c : Cert} {a b A : Tm}
    {p : PLift (DefEq Γ a b A)} (_ : c.replayDefEq Γ hv a b A = some p) : DefEq Γ a b A :=
  p.down

end Unit.Kernel
