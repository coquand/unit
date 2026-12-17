module

public import UnitProof.Kernel.Inversion
public import UnitProof.Kernel.EntryTypes

/-!
# Facts about the kernel that its models give

UnitProof/Kernel/ModelFacts.lean -- the facts about the kernel that are not
proved by induction on derivations, but hold in its models (the paper's
semantics and HoTT) and follow from the fundamental lemma of a logical
relation (phase 3 of `doc/METATHEORY-PLAN.md`): functionality (substituting
equal terms gives equal types and terms), and the inversion of the type
formers and of the introduction forms. They are false in a collapsed context, where every judgement holds,
so each of them allows that case.

Presupposition (`UnitProof/Kernel/Presupposition.lean`) is proved from them;
the model of phase 3 discharges them.

## Main definitions

* `Unit.Kernel.SbEqv`: two substitutions are equal at every slot.
* `Unit.Kernel.ModelFacts`: the facts.
-/

@[expose] public section

namespace Unit.Kernel

/-- the level a substitution gives a level slot (as `Lvl.subst` reads it) -/
def Sv.lvlOf : Sv → Lvl
  | .v j => .var j
  | .l m => m
  | .t _ => .zero

/-- The substitutions `σ` and `σ'` from `Γ` to `Δ` agree up to equality at
each slot: they give the slot the same value, or equal terms at the type of
the slot (a hypothesis or a definition), or equal levels (a level variable). -/
def SbEqv (Δ : Ctx) (σ σ' : Sb) (Γ : Ctx) : Prop :=
  ∀ i e, Ctx.lookup Γ i = some e →
    σ i = σ' i ∨
    (∃ A, e.typeOf = some A ∧ e.isScope = false ∧
      DefEq Δ ((Tm.var i).subst σ) ((Tm.var i).subst σ') (A.subst σ)) ∨
    (e = .lvl ∧ LvEq Δ (σ i).lvlOf (σ' i).lvlOf)

/-- **The facts the models give.** Each is a corollary of the fundamental
lemma of the logical relation of phase 3, as in Abel, Öhman and Vezzosi
(functionality, and the inversion of the formers through their reducible
interpretations); each allows a collapsed context. -/
structure ModelFacts : Prop where
  /-- functionality: a substitution equal to a substitution gives equal types -/
  funct : ∀ {Γ Δ : Ctx} {σ σ' : Sb} {A : Tm}, SbOK Δ σ Γ → SbEqv Δ σ σ' Γ →
    IsType Γ A → TyEq Δ (A.subst σ) (A.subst σ')
  /-- functionality: a substitution equal to a substitution gives equal terms -/
  functTm : ∀ {Γ Δ : Ctx} {σ σ' : Sb} {t A : Tm}, SbOK Δ σ Γ → SbEqv Δ σ σ' Γ →
    HasType Γ t A → DefEq Δ (t.subst σ) (t.subst σ') (A.subst σ)
  /-- a universe that is a type is at a well-formed level -/
  univInv : ∀ {Γ : Ctx} {l : Lvl}, IsType Γ (.U l) → Collapsed Γ ∨ LvWF Γ l
  /-- the domain and the codomain of a product that is a type are types -/
  piInv : ∀ {Γ : Ctx} {A B : Tm}, IsType Γ (.pi A B) →
    Collapsed Γ ∨ (IsType Γ A ∧ IsType (.hyp A :: Γ) B)
  /-- the components of a sum that is a type are types -/
  sigInv : ∀ {Γ : Ctx} {A B : Tm}, IsType Γ (.sig A B) →
    Collapsed Γ ∨ (IsType Γ A ∧ IsType (.hyp A :: Γ) B)
  /-- the body of a level product that is a type is a type -/
  lpiInv : ∀ {Γ : Ctx} {A : Tm}, IsType Γ (.lpi A) → Collapsed Γ ∨ IsType (.lvl :: Γ) A
  /-- the body of a constraint product that is a type is a type -/
  cpiInv : ∀ {Γ : Ctx} {c : Cstr} {A : Tm}, IsType Γ (.cpi c A) →
    Collapsed Γ ∨ IsType (.cstr c :: Γ) A
  /-- the components of a pair are at the components of its sum -/
  pairInv : ∀ {Γ : Ctx} {a b A B : Tm}, HasType Γ (.pair a b) (.sig A B) →
    Collapsed Γ ∨ (HasType Γ a A ∧ HasType Γ b (B.inst a))
  /-- a record type that is a type is formed by its rule (in a universe) -/
  recTInv : ∀ {Γ : Ctx} {R : Tm} {fs : List Fix}, IsType Γ (.recT R fs) →
    Collapsed Γ ∨ ∃ l, HeadTyped Γ (.recT R fs) (.U l)
  /-- an element of a record is formed by its rule (at some fixed fields) -/
  newInv : ∀ {Γ : Ctx} {R T : Tm} {as : List Tm}, HasType Γ (.new R as) T →
    Collapsed Γ ∨ ∃ T', HeadTyped Γ (.new R as) T'
  /-- functionality through instances: a member of instances at equal
  arguments has equal types -/
  instFunct : ∀ {Γ : Ctx} {i : Nat} {st rest : List Step} {as as' : List Arg} {k : Nat}
    {s : Segment} {e : Entry} {A : Tm},
    RefOK Γ i (st ++ Step.mk as k :: rest) → RefOK Γ i (st ++ Step.mk as' k :: rest) →
    resolve Γ i st = some (.seg .module s) →
    SegArgsEq Γ (fun j => .ref i (st ++ [Step.mk as j])) [] s as as' →
    resolve Γ i (st ++ Step.mk as k :: rest) = some e → e.typeOf = some A →
    Collapsed Γ ∨ ∃ e' A', resolve Γ i (st ++ Step.mk as' k :: rest) = some e' ∧
      e'.typeOf = some A' ∧ TyEq Γ A' A
  /-- a constructor at a data type applied to parameters and indices has
  a well-formed data type and fields at those parameters, the indices are typed, and the target of the
  constructor is the indices (the inversion of a constructor, and the
  injectivity of a data type) -/
  conInv : ∀ {Γ : Ctx} {i : Nat} {st : List Step} {ps ix : List Tm} {l : Lvl} {cs : List Ctor}
    {n : Nat} {c : Ctor} {P ixs as : List Tm},
    HasType Γ (.con n as) (apps (.ref i st) (P ++ ixs)) →
    resolve Γ i st = some (.data ps ix l cs) → cs[n]? = some c → HasTypes Γ P ps →
    ixs.length = ix.length →
    Collapsed Γ ∨ (RefOK Γ i st ∧ HasTypes Γ as (conFieldTele (.ref i st) P c) ∧
      HasTypes Γ ixs (ixInst P ix) ∧
      DefEqs Γ (conTarget 0 (.ref i st) P c as) ixs (ixInst P ix))
  /-- the branches of a split are at the types of their branches (the
  inversion of a split, and the injectivity of its type) -/
  splitInv : ∀ {Γ : Ctx} {bs : List Br} {i : Nat} {st : List Step} {ps ix : List Tm} {l : Lvl}
    {cs : List Ctor} {P : List Tm} {C : Tm},
    HasType Γ (.split bs) (splitTy (.ref i st) P (ixInst P ix) C) →
    resolve Γ i st = some (.data ps ix l cs) → HasTypes Γ P ps →
    Collapsed Γ ∨ ∀ (n : Nat) (c : Ctor) (nb : Nat) (b : Tm), cs[n]? = some c →
      bs[n]? = some (Br.mk nb b) →
      HasType (Γ.extend (hyps (conFieldTele (.ref i st) P c ++ recTele (.ref i st) P C c))) b
        (branchTy (.ref i st) P C n c)

/-! ## Collapse in a smaller context -/

/-- the substitution that removes the last slot (a term slot reads as `U 0`,
a level slot as `0`) -/
def stripSb : Sb := Sb.prepend [.t (.U .zero)] 0

theorem stripSb_zero : stripSb 0 = .t (.U .zero) := rfl

theorem stripSb_succ (i : Nat) : stripSb (i + 1) = .v i := by
  simp [stripSb, Sb.prepend]

theorem Lvl.rename_strip : ∀ l : Lvl, (l.rename (· + 1)).subst stripSb = l
  | .var i => by simp [Lvl.rename, Lvl.subst, stripSb_succ]
  | .zero => rfl
  | .suc l => by simp [Lvl.rename, Lvl.subst, Lvl.rename_strip l]
  | .max a b => by simp [Lvl.rename, Lvl.subst, Lvl.rename_strip a, Lvl.rename_strip b]

/-- a well-formed level, with the last slot removed -/
theorem LvWF.strip {e : Entry} {Γ : Ctx} {l : Lvl} (h : LvWF (e :: Γ) l) :
    LvWF Γ (l.subst stripSb) := by
  induction h with
  | @var i hl =>
    obtain ⟨e0, hc, he⟩ := Ctx.lookup_cons_inv hl
    rcases hc with ⟨rfl, rfl⟩ | ⟨i', rfl, hl'⟩
    · exact .zero
    · simp only [Lvl.subst, stripSb_succ]
      rw [Entry.rename_eq_lvl he.symm] at hl'
      exact .var hl'
  | zero => exact .zero
  | suc _ ih => exact .suc ih
  | max _ _ iha ihb => exact .max iha ihb

/-- an inequality of levels, with the last slot removed when it is not a
constraint -/
theorem LvLe.strip {e : Entry} {Γ : Ctx} (he : ∀ c, e ≠ .cstr c) {a b : Lvl}
    (h : LvLe (e :: Γ) a b) : LvLe Γ (a.subst stripSb) (b.subst stripSb) := by
  have hcs : ∀ {i : Nat} {c : Cstr}, Ctx.lookup (e :: Γ) i = some (.cstr c) →
      ∃ i', Ctx.lookup Γ i' = some (.cstr ⟨c.l.subst stripSb, c.rel, c.m.subst stripSb⟩) := by
    intro i c hl
    obtain ⟨e0, hc, he0⟩ := Ctx.lookup_cons_inv hl
    obtain ⟨c0, rfl, rfl⟩ := Entry.rename_eq_cstr he0.symm
    rcases hc with ⟨rfl, h0⟩ | ⟨i', rfl, hl'⟩
    · exact absurd h0.symm (he c0)
    · refine ⟨i', ?_⟩
      rw [hl']
      simp [Cstr.rename, Lvl.rename_strip]
  induction h with
  | refl => exact .refl
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | zero => exact .zero
  | maxL => exact .maxL
  | maxR => exact .maxR
  | maxLub _ _ ih1 ih2 => exact .maxLub ih1 ih2
  | sucMono _ ih => exact .sucMono ih
  | sucInfl => exact .sucInfl
  | sucMax => exact .sucMax
  | hypLe hl => obtain ⟨i', h'⟩ := hcs hl; exact .hypLe h'
  | hypLt hl => obtain ⟨i', h'⟩ := hcs hl; exact .hypLt h'
  | hypEqL hl => obtain ⟨i', h'⟩ := hcs hl; exact .hypEqL h'
  | hypEqR hl => obtain ⟨i', h'⟩ := hcs hl; exact .hypEqR h'

/-- a collapsed context stays collapsed when its last entry, not a
constraint, is removed -/
theorem Collapsed.strip {e : Entry} {Γ : Ctx} (he : ∀ c, e ≠ .cstr c) (h : Collapsed (e :: Γ)) :
    Collapsed Γ := by
  obtain ⟨l, hv, hl, hle⟩ := h
  exact ⟨l.subst stripSb, hv.tail, hl.strip, LvLe.strip he hle⟩

theorem Collapsed.isType {Γ : Ctx} {A : Tm} (h : Collapsed Γ) : IsType Γ A := by
  obtain ⟨_, hv, hl, hle⟩ := h; exact .collapse hv hl hle

theorem Collapsed.hasType {Γ : Ctx} {t A : Tm} (h : Collapsed Γ) : HasType Γ t A := by
  obtain ⟨_, hv, hl, hle⟩ := h; exact .collapse hv hl hle

theorem Collapsed.tyEq {Γ : Ctx} {A B : Tm} (h : Collapsed Γ) : TyEq Γ A B := by
  obtain ⟨_, hv, hl, hle⟩ := h; exact .collapse hv hl hle

theorem Collapsed.defEq {Γ : Ctx} {a b A : Tm} (h : Collapsed Γ) : DefEq Γ a b A := by
  obtain ⟨_, hv, hl, hle⟩ := h; exact .collapse hv hl hle

/-- a universe at a well-formed level is a type -/
theorem IsType.U {Γ : Ctx} {l : Lvl} (hv : ValidContext Γ) (hl : LvWF Γ l) : IsType Γ (.U l) :=
  .univ (.univ hv hl)

/-- the level of a universe that is a type, in a context with one more entry
(not a constraint) -/
theorem ModelFacts.univInvStrip {M : ModelFacts} {e : Entry} {Γ : Ctx} (he : ∀ c, e ≠ .cstr c)
    {l : Lvl} (h : IsType (e :: Γ) (.U (Lvl.shift 1 l))) : Collapsed Γ ∨ LvWF Γ l := by
  rcases M.univInv h with hc | hl
  · exact .inl (hc.strip he)
  · have := hl.strip
    rw [Lvl.shift, Lvl.rename_strip] at this
    exact .inr this

end Unit.Kernel
