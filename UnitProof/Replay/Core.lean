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

Every rule of the kernel has a certificate: the main judgements, the
validity of context entries (data types and segments included), references
through module instances, the arguments of instances, splits and records.
Lists of certificates are written with `Cert.nil` and `Cert.cons`, so that
`Cert` is not a nested inductive type.

## Main definitions

* `Unit.Kernel.Cert`: certificates.
* `Unit.Kernel.Cert.replayIsType`, `Unit.Kernel.Cert.replayHasType`,
  `Unit.Kernel.Cert.replayTyEq`, `Unit.Kernel.Cert.replayDefEq`: replay.
* `Unit.Kernel.Cert.replayExt`: replay of the validity of a context extended
  by a segment, entry by entry.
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

/-- an optional value, with the proof of what it is -/
def optP {α : Type} (o : Option α) : Option (Σ' x : α, PLift (o = some x)) :=
  match o with
  | some x => some ⟨x, ⟨rfl⟩⟩
  | none => none

/-- a proof that two lists of steps are equal -/
def steq (x y : List Step) : Option (PLift (x = y)) :=
  if h : Step.eqbs x y = true then some ⟨Step.eqbs_sound _ _ h⟩ else none

/-- a decidable proposition, as an optional proof -/
def dec (p : Prop) [Decidable p] : Option (PLift p) := if h : p then some ⟨h⟩ else none

theorem Ctx.extend_nil (Γ : Ctx) : Γ.extend [] = Γ := by simp [Ctx.extend]

theorem Ctx.extend_cons (Γ : Ctx) (e : Entry) (s : Segment) :
    Γ.extend (e :: s) = Ctx.extend (e :: Γ) s := by
  simp [Ctx.extend]

/-- the witness `w` shows that `t` does not mention the slot `d` -/
def posAt? (d : Nat) (t w : Tm) : Option (PLift (PosAt d t)) := do
  let ⟨e⟩ ← teq t (w.rename (skipAt d))
  pure ⟨⟨w, e⟩⟩

/-- the witnesses `ws` show that the terms `es` do not mention the slot `d` -/
def posAll (d : Nat) : (es ws : List Tm) → Option (PLift (∀ e ∈ es, PosAt d e))
  | [], _ => some ⟨fun _ h => by cases h⟩
  | e :: es, w :: ws => do
    let ⟨h1⟩ ← posAt? d e w
    let ⟨h2⟩ ← posAll d es ws
    pure ⟨fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h1
      · exact h2 x hx⟩
  | _ :: _, [] => none

/-- the witnesses `ws` show that the `k`-th type of `Δ` does not mention the
slot `d + k` -/
def posIdx (d : Nat) : (Δ ws : List Tm) → Option (PLift (∀ k (h : k < Δ.length), PosAt (d + k) Δ[k]))
  | [], _ => some ⟨fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | A :: Δ, w :: ws => do
    let ⟨h1⟩ ← posAt? d A w
    let ⟨h2⟩ ← posIdx (d + 1) Δ ws
    pure ⟨fun k hk => by
      cases k with
      | zero => simpa using h1
      | succ k =>
        have := h2 k (by simp at hk; omega)
        have e : d + (k + 1) = d + 1 + k := by omega
        rw [e]; simpa using this⟩
  | _ :: _, [] => none

/-- each branch binds the fields and the recursive results of its constructor -/
def nbOK : (cs : List Ctor) → (bs : List Br) →
    Option (PLift (∀ (n : Nat) (c : Ctor) (nb : Nat) (b : Tm), cs[n]? = some c →
      bs[n]? = some (Br.mk nb b) → nb = c.fields.length + c.recFields.length))
  | [], _ => some ⟨fun _ _ _ _ h _ => by simp at h⟩
  | _ :: _, [] => some ⟨fun _ _ _ _ _ h => by simp at h⟩
  | c :: cs, .mk nb _ :: bs =>
    if h : nb = c.fields.length + c.recFields.length then do
      let ⟨t⟩ ← nbOK cs bs
      pure ⟨fun n c' nb' b' h1 h2 => by
        cases n with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, Br.mk.injEq] at h1 h2
          obtain ⟨rfl, rfl⟩ := h2; subst h1; exact h
        | succ n => exact t n c' nb' b' (by simpa using h1) (by simpa using h2)⟩
    else none

/-- every fixed field is at the position of a field -/
def fixesOK (ps : List Nat) : (fs : List Fix) → Option (PLift (∀ (k : Nat) (v : Tm), Fix.mk k v ∈ fs → k ∈ ps))
  | [] => some ⟨fun _ _ h => by cases h⟩
  | .mk k _ :: fs =>
    if h : k ∈ ps then do
      let ⟨t⟩ ← fixesOK ps fs
      pure ⟨fun k' v' hm => by
        rcases List.mem_cons.mp hm with e | hm
        · injection e with e1 _; subst e1; exact h
        · exact t k' v' hm⟩
    else none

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
  /-- a reference, well formed by `rc` -/
  | ref (rc : Cert)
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
  /-- δ for a reference, well formed by `rc` -/
  | delta (rc : Cert)
  /-- ζ, the body having the type `B`; `cA` shows that the type of the
  definition is a type -/
  | zeta (B : Tm) (cA ct cb : Cert)
  -- lists of certificates
  /-- the empty list -/
  | nil
  /-- a certificate followed by a list -/
  | cons (c cs : Cert)
  -- context entries
  /-- a hypothesis -/
  | eHyp (c : Cert)
  /-- a definition -/
  | eDefn (cA ct : Cert)
  /-- a level variable -/
  | eLvl
  /-- a constraint -/
  | eCstr
  /-- a data type: its parameters, its indices, the data type as a
  hypothesis, the parameters in the scope of the constructors, and the
  constructors -/
  | eData (cps cix cD cP ccs : Cert)
  /-- a segment -/
  | eSeg (c : Cert)
  -- the fields of a constructor
  /-- the target, with witnesses that it does not mention the data type -/
  | fNil (ws : List Tm) (c : Cert)
  /-- a non-recursive field, with the witness of positivity -/
  | fArg (w : Tm) (c crest : Cert)
  /-- a recursive field, with the witnesses of positivity, its telescope, the
  extended context, the indices, and the type of the field -/
  | fRecur (wsΔ wses : List Tm) (cΔ cext ces craw crest : Cert)
  -- references
  /-- a slot of the context -/
  | rRoot
  /-- a member of an instance of a module -/
  | rStep (rc csa : Cert)
  -- the arguments of an instance
  /-- an argument for a parameter, equal to its fixed value if it has one -/
  | saHyp (ca cfix crest : Cert)
  /-- a level for a level variable -/
  | saLvl (crest : Cert)
  /-- a constraint, which holds -/
  | saCstr (h : HoldsCert) (crest : Cert)
  /-- a member that is not instantiated: a definition, at its body, or a data
  type or a segment -/
  | saDecl (crest : Cert)
  /-- equal arguments for a parameter -/
  | sqHyp (c crest : Cert)
  /-- equal levels for a level variable -/
  | sqLvl (h : HoldsCert) (crest : Cert)
  /-- a constraint -/
  | sqCstr (crest : Cert)
  /-- a member that is not instantiated: a definition, at its body, or a data
  type or a segment -/
  | sqDecl (crest : Cert)
  -- records
  /-- a fixed field of a record type -/
  | rfFixed (c crest : Cert)
  /-- a free field of a record type -/
  | rfFree (c crest : Cert)
  /-- a derived member of a record type -/
  | rfDefn (crest : Cert)
  /-- equal fixed fields, of type `T` -/
  | feCons (T : Tm) (c crest : Cert)
  -- splits
  /-- a branch: the validity of its context, and its body -/
  | br (cext cb : Cert)
  /-- a constructor of the data type `ref i st` at the parameters `P` -/
  | con (i : Nat) (st : List Step) (P : List Tm) (rc cP cas : Cert)
  /-- a split on the data type `ref i st` at the parameters `P`, with the
  motive `C`: the indices, the type of the element, the motive and the
  branches -/
  | split (i : Nat) (st : List Step) (P : List Tm) (C : Tm) (rc cP cix cX cC cbrs : Cert)
  /-- a record type -/
  | recT (rc crf : Cert)
  /-- an element of a record, the record type being in `U l` -/
  | new (l : Lvl) (cT csa : Cert)
  /-- a member of an element of the record type `recT (ref i st) fs` -/
  | proj (i : Nat) (st : List Step) (fs : List Fix) (c : Cert)
  /-- equal arguments of an instance in a reference, after `n` steps -/
  | dRefArgs (n : Nat) (rc1 rc2 csq : Cert)
  /-- equal constructors -/
  | dCon (i : Nat) (st : List Step) (P : List Tm) (rc cP cas ceq : Cert)
  /-- equal splits -/
  | dSplit (i : Nat) (st : List Step) (P : List Tm) (C : Tm) (c1 c2 cP cbrs : Cert)
  /-- equal record types -/
  | dRecT (c1 c2 cfe : Cert)
  /-- equal elements of a record -/
  | dNew (cT1 cT2 csq : Cert)
  /-- equal members, of elements of the record type `recT (ref i st) fs` -/
  | dProj (i : Nat) (st : List Step) (fs : List Fix) (c : Cert)
  /-- β for splits: the split `split bs` on the data type `ref i st`, at the
  parameters `P`, the indices `ixs` and the constructor `con n as` -/
  | splitBeta (i : Nat) (st : List Step) (P ixs : List Tm) (C : Tm) (bs : List Br) (n : Nat)
      (as : List Tm) (csp cP ccon : Cert)
  /-- β for records: the `n`-th field of an element -/
  | projNew (i : Nat) (st : List Step) (fs : List Fix) (n : Nat) (c : Cert)
  /-- δ for records -/
  | projDefn (i : Nat) (st : List Step) (fs : List Fix) (c : Cert)
  /-- a fixed field -/
  | projFix (i : Nat) (st : List Step) (fs : List Fix) (c : Cert)
  /-- η for records -/
  | recEta (c : Cert)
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
  | .ref rc, .ref i st, T => do
    let ⟨h⟩ ← rc.replayRefOK Γ hv i st
    let ⟨e, ⟨hr⟩⟩ ← optP (resolve Γ i st)
    let ⟨A, ⟨ha⟩⟩ ← optP e.typeOf
    let ⟨eq⟩ ← teq T A
    pure ⟨by rw [eq]; exact .ref h hr ha⟩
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
  | .con i st P rc cP cas, .con n as, T => do
    let ⟨h⟩ ← rc.replayRefOK Γ hv i st
    let ⟨e, ⟨hr⟩⟩ ← optP (resolve Γ i st)
    match e, hr with
    | .data ps _ _ cs, hr => do
      let ⟨c, ⟨hc⟩⟩ ← optP cs[n]?
      let ⟨eq⟩ ← teq T (apps (.ref i st) (P ++ conTarget 0 (.ref i st) P c as))
      let ⟨hP⟩ ← cP.replayHasTypes Γ hv P ps
      let ⟨has⟩ ← cas.replayHasTypes Γ hv as (conFieldTele (.ref i st) P c)
      pure ⟨by rw [eq]; exact .con h hr hc hP has⟩
    | _, _ => none
  | .split i st P C rc cP cix cX cC cbrs, .split bs, T => do
    let ⟨h⟩ ← rc.replayRefOK Γ hv i st
    let ⟨e, ⟨hr⟩⟩ ← optP (resolve Γ i st)
    match e, hr with
    | .data ps ix _ cs, hr => do
      let ⟨eq⟩ ← teq T (splitTy (.ref i st) P (ixInst P ix) C)
      let ⟨hP⟩ ← cP.replayHasTypes Γ hv P ps
      let ⟨hI⟩ ← cix.replayExt Γ hv (hyps (ixInst P ix))
      let ⟨hX⟩ ← cX.replayIsType _ hI (apps ((Tm.ref i st).shift (ixInst P ix).length)
        (P.map (·.shift (ixInst P ix).length) ++ vars (ixInst P ix).length 0))
      let ⟨hC⟩ ← cC.replayIsType _ (.hyp hX) C
      let ⟨hlen⟩ ← dec (bs.length = cs.length)
      let ⟨hnb⟩ ← nbOK cs bs
      let ⟨hbr⟩ ← cbrs.replayBranches Γ hv (.ref i st) P C 0 cs bs
      pure ⟨by
        rw [eq]
        exact .split h hr hP hC hlen hnb (fun n c nb b h1 h2 => by simpa using hbr n c nb b h1 h2)⟩
    | _, _ => none
  | .recT rc crf, .recT (.ref i st) fs, .U l => do
    let ⟨h⟩ ← rc.replayRefOK Γ hv i st
    let ⟨e, ⟨hr⟩⟩ ← optP (resolve Γ i st)
    match e, hr with
    | .seg .record s, hr => do
      let ⟨hfx⟩ ← fixesOK (hypPositions s) fs
      let ⟨hl⟩ ← lwf Γ l
      let ⟨hrf⟩ ← crf.replayRecForm fs l Γ hv 0 [] s
      pure ⟨.recT h hr hfx hl hrf⟩
    | _, _ => none
  | .new l cT csa, .new (.ref i st) as, .recT R fs => do
    let ⟨eR⟩ ← teq R (.ref i st)
    let ⟨hT⟩ ← cT.replayHasType Γ hv (.recT (.ref i st) fs) (.U l)
    let ⟨e, ⟨hr⟩⟩ ← optP (resolve Γ i st)
    match e, hr with
    | .seg .record s, hr => do
      let ⟨hsa⟩ ← csa.replaySegArgs Γ hv (fun k => .proj (.new (.ref i st) as) k) fs [] s (as.map .tm)
      pure ⟨by rw [eR]; exact .new hT hr hsa⟩
    | _, _ => none
  | .proj i st fs c, .proj a k, T => do
    let ⟨ha⟩ ← c.replayHasType Γ hv a (.recT (.ref i st) fs)
    let ⟨e, ⟨hr⟩⟩ ← optP (resolve Γ i st)
    match e, hr with
    | .seg .record s, hr => do
      let ⟨ek, ⟨hk⟩⟩ ← optP s[k]?
      let ⟨A, ⟨hA⟩⟩ ← optP ek.typeOf
      let ⟨eq⟩ ← teq T (A.subst (Sb.prepend (projVals a k) 0))
      pure ⟨by rw [eq]; exact .proj ha hr hk hA⟩
    | _, _ => none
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
  | .delta rc, .ref i st, y, T => do
    let ⟨h⟩ ← rc.replayRefOK Γ hv i st
    let ⟨e, ⟨hr⟩⟩ ← optP (resolve Γ i st)
    match e, hr with
    | .defn A t, hr => do
      let ⟨ey⟩ ← teq y t
      let ⟨eT⟩ ← teq T A
      pure ⟨by rw [ey, eT]; exact .delta h hr⟩
    | _, _ => none
  | .zeta B cA ct cb, .letE A t b, y, T => do
    let ⟨ey⟩ ← teq y (b.inst t)
    let ⟨e⟩ ← teq T (B.inst t)
    let ⟨hA⟩ ← cA.replayIsType Γ hv A
    let ⟨ht⟩ ← ct.replayHasType Γ hv t A
    let ⟨hb⟩ ← cb.replayHasType (.defn A t :: Γ) (.defn hA ht) b B
    pure ⟨by rw [ey, e]; exact .zeta ht hb⟩
  | .dRefArgs n rc1 rc2 csq, .ref i st1, .ref i' st2, T => do
    let ⟨ei⟩ ← dec (i' = i)
    let ⟨est⟩ ← steq (st2.take n) (st1.take n)
    match hd1 : st1.drop n, hd2 : st2.drop n with
    | .mk as k :: rest, .mk as' k' :: rest' => do
      let ⟨ek⟩ ← dec (k' = k)
      let ⟨erest⟩ ← steq rest' rest
      let ⟨hrc1⟩ ← rc1.replayRefOK Γ hv i (st1.take n ++ Step.mk as k :: rest)
      let ⟨hrc2⟩ ← rc2.replayRefOK Γ hv i (st1.take n ++ Step.mk as' k :: rest)
      let ⟨e, ⟨hr⟩⟩ ← optP (resolve Γ i (st1.take n))
      match e, hr with
      | .seg .module s, hr => do
        let ⟨hsq⟩ ← csq.replaySegArgsEq Γ hv (fun j => .ref i (st1.take n ++ [Step.mk as j])) [] s as as'
        let ⟨e2, ⟨hr2⟩⟩ ← optP (resolve Γ i (st1.take n ++ Step.mk as k :: rest))
        let ⟨A, ⟨hA⟩⟩ ← optP e2.typeOf
        let ⟨eT⟩ ← teq T A
        pure ⟨by
          have h1 : st1 = st1.take n ++ Step.mk as k :: rest := by
            rw [← hd1]; exact (List.take_append_drop n st1).symm
          have h2 : st2 = st1.take n ++ Step.mk as' k :: rest := by
            rw [← est, ← ek, ← erest, ← hd2]; exact (List.take_append_drop n st2).symm
          rw [ei, eT]
          have := DefEq.refArgs hrc1 hrc2 hr hsq hr2 hA
          rw [← h1, ← h2] at this
          exact this⟩
      | _, _ => none
    | _, _ => none
  | .dCon i st P rc cP cas ceq, .con n as, .con n' as', T => do
    let ⟨en⟩ ← dec (n' = n)
    let ⟨h⟩ ← rc.replayRefOK Γ hv i st
    let ⟨e, ⟨hr⟩⟩ ← optP (resolve Γ i st)
    match e, hr with
    | .data ps _ _ cs, hr => do
      let ⟨c, ⟨hc⟩⟩ ← optP cs[n]?
      let ⟨eq⟩ ← teq T (apps (.ref i st) (P ++ conTarget 0 (.ref i st) P c as))
      let ⟨hP⟩ ← cP.replayHasTypes Γ hv P ps
      let ⟨has⟩ ← cas.replayHasTypes Γ hv as (conFieldTele (.ref i st) P c)
      let ⟨heq⟩ ← ceq.replayDefEqs Γ hv as as' (conFieldTele (.ref i st) P c)
      pure ⟨by rw [en, eq]; exact .con h hr hc hP has heq⟩
    | _, _ => none
  | .dSplit i st P C c1 c2 cP cbrs, .split bs, .split bs', T => do
    let ⟨e, ⟨hr⟩⟩ ← optP (resolve Γ i st)
    match e, hr with
    | .data ps ix _ cs, hr => do
      let ⟨eq⟩ ← teq T (splitTy (.ref i st) P (ixInst P ix) C)
      let ⟨h1⟩ ← c1.replayHasType Γ hv (.split bs) (splitTy (.ref i st) P (ixInst P ix) C)
      let ⟨h2⟩ ← c2.replayHasType Γ hv (.split bs') (splitTy (.ref i st) P (ixInst P ix) C)
      let ⟨hP⟩ ← cP.replayHasTypes Γ hv P ps
      let ⟨hnb⟩ ← nbOK cs bs
      let ⟨hnb'⟩ ← nbOK cs bs'
      let ⟨hbr⟩ ← cbrs.replayBranches2 Γ hv (.ref i st) P C 0 cs bs bs'
      pure ⟨by
        rw [eq]
        exact .split h1 h2 hr hP hnb hnb'
          (fun n c nb b nb' b' x y z => by simpa using hbr n c nb b nb' b' x y z)⟩
    | _, _ => none
  | .dRecT c1 c2 cfe, .recT R fs, .recT R' fs', .U l => do
    let ⟨eR⟩ ← teq R' R
    let ⟨h1⟩ ← c1.replayHasType Γ hv (.recT R fs) (.U l)
    let ⟨h2⟩ ← c2.replayHasType Γ hv (.recT R fs') (.U l)
    let ⟨hfe⟩ ← cfe.replayFixEq Γ hv fs fs'
    pure ⟨by rw [eR]; exact .recT h1 h2 hfe⟩
  | .dNew cT1 cT2 csq, .new (.ref i st) as, .new R' as', .recT R'' fs => do
    let ⟨e1⟩ ← teq R' (.ref i st)
    let ⟨e2⟩ ← teq R'' (.ref i st)
    let ⟨h1⟩ ← cT1.replayHasType Γ hv (.new (.ref i st) as) (.recT (.ref i st) fs)
    let ⟨h2⟩ ← cT2.replayHasType Γ hv (.new (.ref i st) as') (.recT (.ref i st) fs)
    let ⟨e, ⟨hr⟩⟩ ← optP (resolve Γ i st)
    match e, hr with
    | .seg .record s, hr => do
      let ⟨hsq⟩ ← csq.replaySegArgsEq Γ hv (fun k => .proj (.new (.ref i st) as) k) [] s
        (as.map .tm) (as'.map .tm)
      pure ⟨by rw [e1, e2]; exact .new h1 h2 hr hsq⟩
    | _, _ => none
  | .dProj i st fs c, .proj a k, .proj a' k', T => do
    let ⟨ek⟩ ← dec (k' = k)
    let ⟨h⟩ ← c.replayDefEq Γ hv a a' (.recT (.ref i st) fs)
    let ⟨e, ⟨hr⟩⟩ ← optP (resolve Γ i st)
    match e, hr with
    | .seg .record s, hr => do
      let ⟨ek', ⟨hk⟩⟩ ← optP s[k]?
      let ⟨A, ⟨hA⟩⟩ ← optP ek'.typeOf
      let ⟨eq⟩ ← teq T (A.subst (Sb.prepend (projVals a k) 0))
      pure ⟨by rw [ek, eq]; exact .proj h hr hk hA⟩
    | _, _ => none
  | .splitBeta i st P ixs C bs n as csp cP ccon, x, y, T => do
    let ⟨ex⟩ ← teq x (apps (.split bs) (ixs ++ [.con n as]))
    let ⟨e, ⟨hr⟩⟩ ← optP (resolve Γ i st)
    match e, hr with
    | .data ps ix _ cts, hr => do
      let ⟨hs⟩ ← csp.replayHasType Γ hv (.split bs) (splitTy (.ref i st) P (ixInst P ix) C)
      let ⟨hP⟩ ← cP.replayHasTypes Γ hv P ps
      let ⟨c, ⟨hc⟩⟩ ← optP cts[n]?
      let ⟨b0, ⟨hb⟩⟩ ← optP bs[n]?
      match b0, hb with
      | .mk nb b, hb => do
        let ⟨hcon⟩ ← ccon.replayHasType Γ hv (.con n as) (apps (.ref i st) (P ++ ixs))
        let ⟨hixl⟩ ← dec (ixs.length = ix.length)
        let ⟨hnb⟩ ← dec (nb = c.fields.length + c.recFields.length)
        let ⟨hasl⟩ ← dec (as.length = c.fields.length)
        let ⟨ey⟩ ← teq y (b.subst (Sb.prepend ((as ++ recVals (.ref i st) P c (.split bs) as).map .t) 0))
        let ⟨eT⟩ ← teq T (motiveAt 0 C ixs (.con n as))
        pure ⟨by rw [ex, ey, eT]; exact .splitBeta hs hr hP hc hb hcon hixl hnb hasl⟩
    | _, _ => none
  | .projNew i st fs n c, .proj (.new R as) k, y, T => do
    let ⟨eR⟩ ← teq R (.ref i st)
    let ⟨h⟩ ← c.replayHasType Γ hv (.new (.ref i st) as) (.recT (.ref i st) fs)
    let ⟨e, ⟨hr⟩⟩ ← optP (resolve Γ i st)
    match e, hr with
    | .seg .record s, hr => do
      let ⟨ek, ⟨hk⟩⟩ ← optP s[k]?
      match ek, hk with
      | .hyp A, hk => do
        let ⟨k', ⟨hn⟩⟩ ← optP (hypPositions s)[n]?
        let ⟨ek'⟩ ← dec (k' = k)
        let ⟨a, ⟨ha⟩⟩ ← optP as[n]?
        let ⟨ey⟩ ← teq y a
        let ⟨eT⟩ ← teq T (A.subst (Sb.prepend (projVals (.new (.ref i st) as) k) 0))
        pure ⟨by rw [eR, ey, eT]; rw [ek'] at hn; exact .projNew h hr hk hn ha⟩
      | _, _ => none
    | _, _ => none
  | .projDefn i st fs c, .proj a k, y, T => do
    let ⟨h⟩ ← c.replayHasType Γ hv a (.recT (.ref i st) fs)
    let ⟨e, ⟨hr⟩⟩ ← optP (resolve Γ i st)
    match e, hr with
    | .seg .record s, hr => do
      let ⟨ek, ⟨hk⟩⟩ ← optP s[k]?
      match ek, hk with
      | .defn A t, hk => do
        let ⟨ey⟩ ← teq y (t.subst (Sb.prepend (projVals a k) 0))
        let ⟨eT⟩ ← teq T (A.subst (Sb.prepend (projVals a k) 0))
        pure ⟨by rw [ey, eT]; exact .projDefn h hr hk⟩
      | _, _ => none
    | _, _ => none
  | .projFix i st fs c, .proj a k, y, T => do
    let ⟨h⟩ ← c.replayHasType Γ hv a (.recT (.ref i st) fs)
    let ⟨e, ⟨hr⟩⟩ ← optP (resolve Γ i st)
    match e, hr with
    | .seg .record s, hr => do
      let ⟨ek, ⟨hk⟩⟩ ← optP s[k]?
      match ek, hk with
      | .hyp A, hk => do
        let ⟨v, ⟨hfx⟩⟩ ← optP (fixedAt fs k)
        let ⟨ey⟩ ← teq y v
        let ⟨eT⟩ ← teq T (A.subst (Sb.prepend (projVals a k) 0))
        pure ⟨by rw [ey, eT]; exact .projFix h hr hk hfx⟩
      | _, _ => none
    | _, _ => none
  | .recEta c, a, y, .recT (.ref i st) fs => do
    let ⟨h⟩ ← c.replayHasType Γ hv a (.recT (.ref i st) fs)
    let ⟨e, ⟨hr⟩⟩ ← optP (resolve Γ i st)
    match e, hr with
    | .seg .record s, hr => do
      let ⟨ey⟩ ← teq y (.new (.ref i st) ((hypPositions s).map (.proj a)))
      pure ⟨by rw [ey]; exact .recEta h hr⟩
    | _, _ => none
  | _, _, _, _ => none

/-- replay a certificate for `HasTypes Γ ts Θ` -/
def Cert.replayHasTypes (Γ : Ctx) (hv : ValidContext Γ) :
    Cert → (ts Θ : List Tm) → Option (PLift (HasTypes Γ ts Θ))
  | .nil, [], [] => some ⟨.nil⟩
  | .cons c rest, t :: ts, A :: Θ => do
    let ⟨h⟩ ← c.replayHasType Γ hv t A
    let ⟨hr⟩ ← rest.replayHasTypes Γ hv ts (teleSubst (Sb.prepend [.t t] 0) Θ)
    pure ⟨.cons h hr⟩
  | _, _, _ => none

/-- replay a certificate for `DefEqs Γ ts ts' Θ` -/
def Cert.replayDefEqs (Γ : Ctx) (hv : ValidContext Γ) :
    Cert → (ts ts' Θ : List Tm) → Option (PLift (DefEqs Γ ts ts' Θ))
  | .nil, [], [], [] => some ⟨.nil⟩
  | .cons c rest, t :: ts, t' :: ts', A :: Θ => do
    let ⟨h⟩ ← c.replayDefEq Γ hv t t' A
    let ⟨hr⟩ ← rest.replayDefEqs Γ hv ts ts' (teleSubst (Sb.prepend [.t t] 0) Θ)
    pure ⟨.cons h hr⟩
  | _, _, _, _ => none

/-- replay a certificate for `TeleSmall Γ Δ l` -/
def Cert.replayTeleSmall (Γ : Ctx) (hv : ValidContext Γ) :
    Cert → (Δ : List Tm) → (l : Lvl) → Option (PLift (TeleSmall Γ Δ l))
  | .nil, [], _ => some ⟨.nil⟩
  | .cons c rest, A :: Δ, l => do
    let ⟨hA⟩ ← c.replayHasType Γ hv A (.U l)
    let ⟨hr⟩ ← rest.replayTeleSmall (.hyp A :: Γ) (.hyp (.univ hA)) Δ (l.shift 1)
    pure ⟨.cons hA hr⟩
  | _, _, _ => none

/-- replay a certificate for `RefOK Γ i st` -/
def Cert.replayRefOK (Γ : Ctx) (hv : ValidContext Γ) :
    Cert → (i : Nat) → (st : List Step) → Option (PLift (RefOK Γ i st))
  | .rRoot, i, [] => do
    let ⟨hi⟩ ← dec (i < Γ.length)
    pure ⟨.root hv hi⟩
  | .rStep rc csa, i, st => do
    let ⟨last, ⟨hl⟩⟩ ← optP st.getLast?
    match last, hl with
    | .mk as j, hl => do
      let ⟨h0⟩ ← rc.replayRefOK Γ hv i st.dropLast
      let ⟨e, ⟨hr⟩⟩ ← optP (resolve Γ i st.dropLast)
      match e, hr with
      | .seg .module s, hr => do
        let ⟨hsa⟩ ← csa.replaySegArgs Γ hv (fun k => .ref i (st.dropLast ++ [Step.mk as k])) [] [] s as
        let ⟨hj⟩ ← dec (j < s.length)
        pure ⟨by
          obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp hl
          simp only [List.dropLast_concat] at h0 hr hsa
          exact .step h0 hr hsa hj⟩
      | _, _ => none
  | _, _, _ => none

/-- replay a certificate for `SegArgs Γ self fs acc s as` -/
def Cert.replaySegArgs (Γ : Ctx) (hv : ValidContext Γ) (self : Nat → Tm) (fs : List Fix) :
    Cert → (acc : List Sv) → (s : Segment) → (as : List Arg) →
      Option (PLift (SegArgs Γ self fs acc s as))
  | .nil, _, [], [] => some ⟨.nil⟩
  | .saHyp ca cfix crest, acc, .hyp A :: s, .tm a :: as => do
    let ⟨ha⟩ ← ca.replayHasType Γ hv a (Tm.subst (Sb.prepend acc 0) A)
    let ⟨hfix⟩ ← (match fixedAt fs acc.length with
      | none => some ⟨fun _ h => by cases h⟩
      | some v => do
        let ⟨hd⟩ ← cfix.replayDefEq Γ hv a v (Tm.subst (Sb.prepend acc 0) A)
        pure ⟨fun _ h => by cases h; exact hd⟩ :
      Option (PLift (∀ v : Tm, fixedAt fs acc.length = some v →
        DefEq Γ a v (Tm.subst (Sb.prepend acc 0) A))))
    let ⟨hr⟩ ← crest.replaySegArgs Γ hv self fs (acc ++ [.t a]) s as
    pure ⟨.hyp ha hfix hr⟩
  | .saLvl crest, acc, .lvl :: s, .lv l :: as => do
    let ⟨hl⟩ ← lwf Γ l
    let ⟨hr⟩ ← crest.replaySegArgs Γ hv self fs (acc ++ [.l l]) s as
    pure ⟨.lvl hl hr⟩
  | .saCstr hc crest, acc, .cstr c :: s, as => do
    let ⟨hh⟩ ← hc.replay Γ (Cstr.subst (Sb.prepend acc 0) c)
    let ⟨hr⟩ ← crest.replaySegArgs Γ hv self fs (acc ++ [.t (.U .zero)]) s as
    pure ⟨.cstr hh hr⟩
  | .saDecl crest, acc, .defn _ t :: s, as => do
    let ⟨hr⟩ ← crest.replaySegArgs Γ hv self fs (acc ++ [.t (Tm.subst (Sb.prepend acc 0) t)]) s as
    pure ⟨.defn hr⟩
  | .saDecl crest, acc, e :: s, as => do
    let ⟨hd⟩ ← dec (e.isOpaque = true)
    let ⟨hr⟩ ← crest.replaySegArgs Γ hv self fs (acc ++ [.t (self acc.length)]) s as
    pure ⟨.decl hd hr⟩
  | _, _, _, _ => none

/-- replay a certificate for `SegArgsEq Γ self acc s as as'` -/
def Cert.replaySegArgsEq (Γ : Ctx) (hv : ValidContext Γ) (self : Nat → Tm) :
    Cert → (acc : List Sv) → (s : Segment) → (as as' : List Arg) →
      Option (PLift (SegArgsEq Γ self acc s as as'))
  | .nil, _, [], [], [] => some ⟨.nil⟩
  | .sqHyp c crest, acc, .hyp A :: s, .tm a :: as, .tm a' :: as' => do
    let ⟨h⟩ ← c.replayDefEq Γ hv a a' (Tm.subst (Sb.prepend acc 0) A)
    let ⟨hr⟩ ← crest.replaySegArgsEq Γ hv self (acc ++ [.t a]) s as as'
    pure ⟨.hyp h hr⟩
  | .sqLvl hc crest, acc, .lvl :: s, .lv l :: as, .lv l' :: as' => do
    let ⟨hl⟩ ← lwf Γ l
    let ⟨hl'⟩ ← lwf Γ l'
    let ⟨he⟩ ← hc.replayEq Γ l l'
    let ⟨hr⟩ ← crest.replaySegArgsEq Γ hv self (acc ++ [.l l]) s as as'
    pure ⟨.lvl hl hl' he hr⟩
  | .sqCstr crest, acc, .cstr _ :: s, as, as' => do
    let ⟨hr⟩ ← crest.replaySegArgsEq Γ hv self (acc ++ [.t (.U .zero)]) s as as'
    pure ⟨.cstr hr⟩
  | .sqDecl crest, acc, .defn _ t :: s, as, as' => do
    let ⟨hr⟩ ← crest.replaySegArgsEq Γ hv self (acc ++ [.t (Tm.subst (Sb.prepend acc 0) t)]) s as as'
    pure ⟨.defn hr⟩
  | .sqDecl crest, acc, e :: s, as, as' => do
    let ⟨hd⟩ ← dec (e.isOpaque = true)
    let ⟨hr⟩ ← crest.replaySegArgsEq Γ hv self (acc ++ [.t (self acc.length)]) s as as'
    pure ⟨.decl hd hr⟩
  | _, _, _, _, _ => none

/-- replay a certificate for `RecForm Γ' f acc s fs l` -/
def Cert.replayRecForm (fs : List Fix) (l : Lvl) :
    Cert → (Γ' : Ctx) → ValidContext Γ' → (f : Nat) → (acc : List Sv) → (s : Segment) →
      Option (PLift (RecForm Γ' f acc s fs l))
  | .nil, _, _, _, _, [] => some ⟨.nil⟩
  | .rfFixed c crest, Γ', hv, f, acc, .hyp A :: s => do
    let ⟨v, ⟨hfx⟩⟩ ← optP (fixedAt fs acc.length)
    let ⟨h⟩ ← c.replayHasType Γ' hv (v.shift f) (Tm.subst (Sb.prepend acc f) A)
    let ⟨hr⟩ ← crest.replayRecForm fs l Γ' hv f (acc ++ [.t (v.shift f)]) s
    pure ⟨.fixed hfx h hr⟩
  | .rfFree c crest, Γ', hv, f, acc, .hyp A :: s =>
    match hf : fixedAt fs acc.length with
    | none => do
      let ⟨h⟩ ← c.replayHasType Γ' hv (Tm.subst (Sb.prepend acc f) A) (.U (l.shift f))
      let ⟨hr⟩ ← crest.replayRecForm fs l (.hyp (Tm.subst (Sb.prepend acc f) A) :: Γ')
        (.hyp (.univ h)) (f + 1) (acc.map (·.rename (· + 1)) ++ [.v 0]) s
      pure ⟨.free hf h hr⟩
    | some _ => none
  | .rfDefn crest, Γ', hv, f, acc, .defn _ t :: s => do
    let ⟨hr⟩ ← crest.replayRecForm fs l Γ' hv f (acc ++ [.t (Tm.subst (Sb.prepend acc f) t)]) s
    pure ⟨.defn hr⟩
  | _, _, _, _, _, _ => none

/-- replay a certificate for `FixEq Γ fs fs'` -/
def Cert.replayFixEq (Γ : Ctx) (hv : ValidContext Γ) :
    Cert → (fs fs' : List Fix) → Option (PLift (FixEq Γ fs fs'))
  | .nil, [], [] => some ⟨.nil⟩
  | .feCons T c crest, .mk k v :: fs, .mk k' v' :: fs' => do
    let ⟨ek⟩ ← dec (k' = k)
    let ⟨h⟩ ← c.replayDefEq Γ hv v v' T
    let ⟨hr⟩ ← crest.replayFixEq Γ hv fs fs'
    pure ⟨by rw [ek]; exact .cons h hr⟩
  | _, _, _ => none

/-- replay the branches of a split, from the constructor at position `n0` -/
def Cert.replayBranches (Γ : Ctx) (hv : ValidContext Γ) (D : Tm) (P : List Tm) (C : Tm) :
    Cert → (n0 : Nat) → (cs : List Ctor) → (bs : List Br) →
    Option (PLift (∀ (n : Nat) (c : Ctor) (nb : Nat) (b : Tm), cs[n]? = some c →
      bs[n]? = some (Br.mk nb b) →
      HasType (Γ.extend (hyps (conFieldTele D P c ++ recTele D P C c))) b (branchTy D P C (n0 + n) c)))
  | .nil, _, [], _ => some ⟨fun _ _ _ _ h _ => by simp at h⟩
  | .cons (.br cext cb) rest, n0, c :: cs, .mk _ b :: bs => do
    let ⟨hx⟩ ← cext.replayExt Γ hv (hyps (conFieldTele D P c ++ recTele D P C c))
    let ⟨hb⟩ ← cb.replayHasType _ hx b (branchTy D P C n0 c)
    let ⟨t⟩ ← rest.replayBranches Γ hv D P C (n0 + 1) cs bs
    pure ⟨fun n c' nb' b' h1 h2 => by
      cases n with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Br.mk.injEq] at h1 h2
        obtain ⟨rfl, rfl⟩ := h2; subst h1; simpa using hb
      | succ n =>
        have := t n c' nb' b' (by simpa using h1) (by simpa using h2)
        rwa [Nat.add_assoc, Nat.add_comm 1 n] at this⟩
  | _, _, _, _ => none

/-- replay the pairs of branches of two equal splits, from position `n0` -/
def Cert.replayBranches2 (Γ : Ctx) (hv : ValidContext Γ) (D : Tm) (P : List Tm) (C : Tm) :
    Cert → (n0 : Nat) → (cs : List Ctor) → (bs bs' : List Br) →
    Option (PLift (∀ (n : Nat) (c : Ctor) (nb : Nat) (b : Tm) (nb' : Nat) (b' : Tm),
      cs[n]? = some c → bs[n]? = some (Br.mk nb b) → bs'[n]? = some (Br.mk nb' b') →
      DefEq (Γ.extend (hyps (conFieldTele D P c ++ recTele D P C c))) b b'
        (branchTy D P C (n0 + n) c)))
  | .nil, _, [], _, _ => some ⟨fun _ _ _ _ _ _ h _ _ => by simp at h⟩
  | .cons (.br cext cb) rest, n0, c :: cs, .mk _ b :: bs, .mk _ b' :: bs' => do
    let ⟨hx⟩ ← cext.replayExt Γ hv (hyps (conFieldTele D P c ++ recTele D P C c))
    let ⟨hb⟩ ← cb.replayDefEq _ hx b b' (branchTy D P C n0 c)
    let ⟨t⟩ ← rest.replayBranches2 Γ hv D P C (n0 + 1) cs bs bs'
    pure ⟨fun n c' nb1 b1 nb2 b2 h1 h2 h3 => by
      cases n with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Br.mk.injEq] at h1 h2 h3
        obtain ⟨rfl, rfl⟩ := h2; obtain ⟨rfl, rfl⟩ := h3; subst h1; simpa using hb
      | succ n =>
        have := t n c' nb1 b1 nb2 b2 (by simpa using h1) (by simpa using h2) (by simpa using h3)
        rwa [Nat.add_assoc, Nat.add_comm 1 n] at this⟩
  | _, _, _, _, _ => none

/-- replay a certificate for the validity of `Γ` extended by `s`, entry by entry -/
def Cert.replayExt (Γ : Ctx) (hv : ValidContext Γ) :
    Cert → (s : Segment) → Option (PLift (ValidContext (Γ.extend s)))
  | .nil, [] => some ⟨by rw [Ctx.extend_nil]; exact hv⟩
  | .cons ce rest, e :: s => do
    let ⟨h1⟩ ← ce.replayEntry Γ hv e
    let ⟨h2⟩ ← rest.replayExt (e :: Γ) h1 s
    pure ⟨by rw [Ctx.extend_cons]; exact h2⟩
  | _, _ => none

/-- replay a certificate for the validity of the entry `e` after `Γ` -/
def Cert.replayEntry (Γ : Ctx) (hv : ValidContext Γ) :
    Cert → (e : Entry) → Option (PLift (ValidContext (e :: Γ)))
  | .eHyp c, .hyp A => do
    let ⟨h⟩ ← c.replayIsType Γ hv A
    pure ⟨.hyp h⟩
  | .eDefn cA ct, .defn A t => do
    let ⟨hA⟩ ← cA.replayIsType Γ hv A
    let ⟨ht⟩ ← ct.replayHasType Γ hv t A
    pure ⟨.defn hA ht⟩
  | .eLvl, .lvl => some ⟨.lvl hv⟩
  | .eCstr, .cstr c => do
    let ⟨h⟩ ← cwf Γ c
    pure ⟨.cstr hv h⟩
  | .eData cps cix cD cP ccs, .data ps ix l cs => do
    let ⟨hP⟩ ← cps.replayExt Γ hv (hyps ps)
    let ⟨hI⟩ ← cix.replayExt (Γ.extend (hyps ps)) hP (hyps ix)
    let ⟨hl⟩ ← lwf Γ l
    let ⟨hD⟩ ← cD.replayExt Γ hv [.hyp (dataTy ps ix l)]
    let ⟨hC⟩ ← cP.replayExt (Γ.extend [.hyp (dataTy ps ix l)]) hD (hyps (psInCtor ps))
    let ⟨hcs⟩ ← ccs.replayCtors (ctorCtx Γ ps ix l) hC ps.length ix l cs
    pure ⟨.data hv (.mk (.mk hP) (.mk hI) hl hcs)⟩
  | .eSeg c, .seg k s => do
    let ⟨h⟩ ← c.replayExt Γ hv s
    let ⟨hk⟩ ← dec (k = .record → Segment.isRecord s = true)
    pure ⟨.seg (.mk h) hk⟩
  | _, _ => none

/-- replay the certificates of the constructors of a data type -/
def Cert.replayCtors (Γc : Ctx) (hv : ValidContext Γc) (np : Nat) (ix : List Tm) (l : Lvl) :
    Cert → (cs : List Ctor) → Option (PLift (∀ c ∈ cs, FieldsOK Γc np 0 ix l c.fields c.target))
  | .nil, [] => some ⟨fun _ h => by cases h⟩
  | .cons cc rest, c :: cs => do
    let ⟨h1⟩ ← cc.replayFields Γc hv np 0 ix l c.fields c.target
    let ⟨h2⟩ ← rest.replayCtors Γc hv np ix l cs
    pure ⟨fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h1
      · exact h2 x hx⟩
  | _, _ => none

/-- replay a certificate for `FieldsOK Γc np j ix l fs tgt` -/
def Cert.replayFields (Γc : Ctx) (hv : ValidContext Γc) (np j : Nat) (ix : List Tm) (l : Lvl) :
    Cert → (fs : List Field) → (tgt : List Tm) → Option (PLift (FieldsOK Γc np j ix l fs tgt))
  | .fNil ws c, [], tgt => do
    let ⟨h⟩ ← c.replayHasTypes Γc hv tgt (ixInCtor np j ix)
    let ⟨hp⟩ ← posAll (np + j) tgt ws
    pure ⟨.nil h hp⟩
  | .fArg w c crest, .arg A :: fs, tgt => do
    let ⟨hA⟩ ← c.replayHasType Γc hv A (.U (l.shift (1 + np + j)))
    let ⟨hp⟩ ← posAt? (np + j) A w
    let ⟨hr⟩ ← crest.replayFields (.hyp A :: Γc) (.hyp (.univ hA)) np (j + 1) ix l fs tgt
    pure ⟨.arg hA hp hr⟩
  | .fRecur wsΔ wses cΔ cext ces craw crest, .recur Δ es :: fs, tgt => do
    let ⟨hΔ⟩ ← cΔ.replayTeleSmall Γc hv Δ (l.shift (1 + np + j))
    let ⟨hpΔ⟩ ← posIdx (np + j) Δ wsΔ
    let ⟨hx⟩ ← cext.replayExt Γc hv (hyps Δ)
    let ⟨hes⟩ ← ces.replayHasTypes (Γc.extend (hyps Δ)) hx es (ixInCtor np (j + Δ.length) ix)
    let ⟨hpes⟩ ← posAll (np + j + Δ.length) es wses
    let ⟨hraw⟩ ← craw.replayIsType Γc hv (rawFieldTy np j (.recur Δ es))
    let ⟨hr⟩ ← crest.replayFields (.hyp (rawFieldTy np j (.recur Δ es)) :: Γc) (.hyp hraw)
      np (j + 1) ix l fs tgt
    pure ⟨.recur hΔ hpΔ hes hpes hr⟩
  | _, _, _ => none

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
