module

public import UnitProof.Kernel.Weaken

/-!
# Substitutions between contexts

UnitProof/Kernel/Morph.lean -- the substitutions `σ` from a context `Γ` to a
context `Δ` along which the judgements of the kernel are preserved.

A slot of `Γ` is either renamed to a slot of `Δ` with the substituted entry,
or (for a hypothesis or a definition) replaced by a term of the substituted
type (equal to the substituted body), or (for a level variable) replaced by
a well-formed level, or (for a constraint) discharged by a proof that it
holds. `SbOK Δ σ Γ` closes these base substitutions under going under
binders. The context `Δ` of a base substitution is valid; the validity of the
entries added by going under binders is not assumed (it is recovered from
the judgements themselves), so the substitution lemma can be proved by
structural recursion.

## Main results

* `Unit.Kernel.SbOK.lvl`, `Unit.Kernel.SbOK.cstr`, `Unit.Kernel.SbOK.scope`:
  what an `SbOK` does with level variables, constraints and data types or
  segments, without any validity.
* `Unit.Kernel.SbOK.slots`: in a valid target, every slot is as for a base
  substitution.
* `Unit.Kernel.SbOK.extend`: going under a segment.
-/

@[expose] public section

namespace Unit.Kernel

/-- a data type or a segment: an entry that a substitution must rename -/
def Entry.isScope : Entry → Bool
  | .data .. | .seg .. => true
  | _ => false

/-- What the substitution `σ` does with the slot `i` (with the entry `e`),
into `Δ`: renames it to a slot with the substituted entry, or replaces a
hypothesis or a definition by a term of its type (equal to the body of a
definition), a level variable by a well-formed level, or discharges a
constraint, or renames a hypothesis to a hypothesis of an equal type, or
replaces a data type or a segment by a reference to the same entry through
instances (a member of an instance of a module). -/
def SlotOK (Δ : Ctx) (σ : Sb) (i : Nat) (e : Entry) : Prop :=
  (∃ j, σ i = .v j ∧ Ctx.lookup Δ j = some (e.subst σ)) ∨
  (∃ A u, e = .hyp A ∧ σ i = .t u ∧ HasType Δ ((Tm.var i).subst σ) (A.subst σ)) ∨
  (∃ A t u, e = .defn A t ∧ σ i = .t u ∧ HasType Δ ((Tm.var i).subst σ) (A.subst σ) ∧
      DefEq Δ ((Tm.var i).subst σ) (t.subst σ) (A.subst σ)) ∨
  (∃ l, e = .lvl ∧ σ i = .l l ∧ LvWF Δ l) ∨
  (∃ c, e = .cstr c ∧ Holds Δ (c.subst σ) ∧ ∀ j, σ i = .v j → j < Δ.length) ∨
  (∃ A A' j, e = .hyp A ∧ σ i = .v j ∧ Ctx.lookup Δ j = some (.hyp A') ∧ TyEq Δ A' (A.subst σ)) ∨
  (∃ j st, e.isScope = true ∧ σ i = .t (.ref j st) ∧ RefOK Δ j st ∧ resolve Δ j st = some (e.subst σ))

/-- every slot of `Γ` is as `SlotOK` requires -/
def SlotsOK (Δ : Ctx) (σ : Sb) (Γ : Ctx) : Prop :=
  ∀ i e, Ctx.lookup Γ i = some e → SlotOK Δ σ i e

/-- The substitution `σ` takes `Γ` to `Δ`: a base substitution into a valid
context, under some binders. -/
inductive SbOK : Ctx → Sb → Ctx → Prop where
  /-- a substitution of every slot, into a valid context -/
  | base : ValidContext Δ → SlotsOK Δ σ Γ → SbOK Δ σ Γ
  /-- under the binder of an entry -/
  | lift : SbOK Δ σ Γ → SbOK (e.subst σ :: Δ) σ.lift (e :: Γ)

/-! ## Shifting by one slot -/

theorem wk_zero : wk 0 = Sb.ren (· + 1) := by
  show Sb.ren (skipAt 0) = _
  rw [skipAt_zero]

theorem Tm.shift1_eq (t : Tm) : t.shift 1 = t.subst (wk 0) := by
  rw [wk_zero, Tm.shift, Tm.rename_eq_subst]

theorem Lvl.shift1_eq (l : Lvl) : l.shift 1 = l.subst (wk 0) := by
  rw [wk_zero, Lvl.shift, Lvl.rename_eq_subst]

theorem Entry.shift1_subst (σ : Sb) (e : Entry) :
    (e.rename (· + 1)).subst σ.lift = (e.subst σ).rename (· + 1) := by
  rw [Entry.rename, Entry.rename, Entry.subst_subst, Entry.subst_subst]
  congr 1
  funext i
  show σ.lift (i + 1) = (σ i).subst (Sb.ren (· + 1))
  rw [← Sv.rename_eq_subst]; rfl

theorem Cstr.shift1_subst (σ : Sb) (c : Cstr) :
    (c.rename (· + 1)).subst σ.lift = (c.subst σ).rename (· + 1) := by
  simp only [Cstr.rename, Cstr.subst]
  rw [← Lvl.shift, ← Lvl.shift, Lvl.shift1_subst, Lvl.shift1_subst]; rfl

theorem Cstr.shift1_eq (c : Cstr) : c.rename (· + 1) = c.subst (wk 0) := by
  simp only [Cstr.rename, Cstr.subst, ← Lvl.shift1_eq]; rfl

theorem Tm.var_succ_subst_lift (σ : Sb) (i : Nat) :
    (Tm.var (i + 1)).subst σ.lift = ((Tm.var i).subst σ).shift 1 := by
  rw [← Tm.shift1_subst]; rfl

theorem Lvl.var_succ_subst_lift (σ : Sb) (i : Nat) :
    (Lvl.var (i + 1)).subst σ.lift = ((Lvl.var i).subst σ).shift 1 := by
  rw [← Lvl.shift1_subst]; rfl

/-- the entries of a context with a head -/
theorem Ctx.lookup_cons_inv {e e' : Entry} {Γ : Ctx} {i : Nat}
    (h : Ctx.lookup (e :: Γ) i = some e') :
    ∃ e0, ((i = 0 ∧ e0 = e) ∨ ∃ i', i = i' + 1 ∧ Ctx.lookup Γ i' = some e0) ∧
      e' = e0.rename (· + 1) := by
  cases i with
  | zero =>
    rw [Ctx.lookup_zero] at h
    exact ⟨e, .inl ⟨rfl, rfl⟩, (Option.some.inj h).symm⟩
  | succ i' =>
    rw [Ctx.lookup_cons_succ] at h
    cases hl : Ctx.lookup Γ i' with
    | none => simp [hl] at h
    | some e0 =>
      simp only [hl, Option.map_some, Option.some.injEq] at h
      exact ⟨e0, .inr ⟨i', rfl, hl⟩, h.symm⟩

theorem Entry.rename_hyp (ρ : Nat → Nat) (A : Tm) : (Entry.hyp A).rename ρ = .hyp (A.rename ρ) := by
  simp [Entry.rename, Entry.subst, Tm.rename_eq_subst]

theorem Entry.rename_defn (ρ : Nat → Nat) (A t : Tm) :
    (Entry.defn A t).rename ρ = .defn (A.rename ρ) (t.rename ρ) := by
  simp [Entry.rename, Entry.subst, Tm.rename_eq_subst]

theorem Entry.rename_cstr (ρ : Nat → Nat) (c : Cstr) :
    (Entry.cstr c).rename ρ = .cstr (c.rename ρ) := by
  simp [Entry.rename, Entry.subst, Cstr.rename_eq_subst]

theorem Entry.rename_eq_lvl {e : Entry} {ρ : Nat → Nat} (h : e.rename ρ = .lvl) : e = .lvl := by
  cases e <;> simp_all [Entry.rename, Entry.subst]

theorem Entry.rename_eq_cstr {e : Entry} {ρ : Nat → Nat} {c : Cstr} (h : e.rename ρ = .cstr c) :
    ∃ c0, e = .cstr c0 ∧ c = c0.rename ρ := by
  cases e <;> simp_all [Entry.rename, Entry.subst, Cstr.rename_eq_subst]

theorem Entry.isScope_subst (σ : Sb) (e : Entry) : (e.subst σ).isScope = e.isScope := by
  cases e <;> rfl

/-! ## Levels, constraints and scopes, without validity -/

/-- a constraint of the context holds -/
theorem Holds.of_lookup {Δ : Ctx} {j : Nat} {c : Cstr} (h : Ctx.lookup Δ j = some (.cstr c)) :
    Holds Δ c := by
  obtain ⟨l, r, m⟩ := c
  unfold Holds
  cases r with
  | le => exact LvLe.hypLe h
  | lt => exact LvLe.hypLt h
  | eq => exact ⟨LvLe.hypEqL h, LvLe.hypEqR h⟩

theorem SlotOK.lvl {Δ : Ctx} {σ : Sb} {i : Nat} (h : SlotOK Δ σ i .lvl) :
    LvWF Δ ((Lvl.var i).subst σ) := by
  rcases h with ⟨j, hj, hl⟩ | ⟨_, _, he, _⟩ | ⟨_, _, _, he, _⟩ | ⟨l, _, hσ, hw⟩ | ⟨_, he, _⟩ |
      ⟨_, _, _, he, _⟩ | ⟨_, _, he, _⟩
  · show LvWF Δ (match σ i with | .v j => .var j | .l l => l | .t _ => .zero)
    rw [hj]; exact .var hl
  · cases he
  · cases he
  · show LvWF Δ (match σ i with | .v j => .var j | .l l => l | .t _ => .zero)
    rw [hσ]; exact hw
  · cases he
  · cases he
  · cases he

theorem SlotOK.cstr {Δ : Ctx} {σ : Sb} {i : Nat} {c : Cstr} (h : SlotOK Δ σ i (.cstr c)) :
    Holds Δ (c.subst σ) := by
  rcases h with ⟨j, _, hl⟩ | ⟨_, _, he, _⟩ | ⟨_, _, _, he, _⟩ | ⟨_, he, _⟩ | ⟨c', he, hh, _⟩ |
      ⟨_, _, _, he, _⟩ | ⟨_, _, he, _⟩
  · exact Holds.of_lookup hl
  · cases he
  · cases he
  · cases he
  · cases he; exact hh
  · cases he
  · cases he

/-- What a substitution does with a data type or a segment at slot `i`: it
renames the slot (`σ i = .v j`, no steps), or replaces it by a reference
`ref j st` through instances. -/
def ScopeVal (σ : Sb) (i j : Nat) (st : List Step) : Prop :=
  (σ i = .v j ∧ st = []) ∨ σ i = .t (.ref j st)

/-- A data type or a segment `e` at slot `i` goes to the reference `ref j st`,
which resolves to it, substituted (and is well formed in a valid target). -/
def ScopeOK (Δ : Ctx) (σ : Sb) (i : Nat) (e : Entry) : Prop :=
  ∃ j st, ScopeVal σ i j st ∧ resolve Δ j st = some (e.subst σ) ∧ (ValidContext Δ → RefOK Δ j st)

theorem ScopeVal.ref_subst {σ : Sb} {i j : Nat} {st : List Step} (h : ScopeVal σ i j st)
    (st' : List Step) : (Tm.ref i st').subst σ = .ref j (st ++ Step.substList σ st') := by
  rcases h with ⟨hσ, rfl⟩ | hσ <;> simp only [Tm.subst, hσ, List.nil_append]

theorem ScopeVal.unique {σ : Sb} {i j j' : Nat} {st st' : List Step} (h : ScopeVal σ i j st)
    (h' : ScopeVal σ i j' st') : j = j' ∧ st = st' := by
  rcases h with ⟨hσ, rfl⟩ | hσ <;> rcases h' with ⟨hσ', rfl⟩ | hσ' <;> rw [hσ] at hσ' <;>
    cases hσ' <;> exact ⟨rfl, rfl⟩

theorem resolve_nil (Γ : Ctx) (i : Nat) : resolve Γ i [] = Ctx.lookup Γ i := by
  unfold resolve
  cases Ctx.lookup Γ i <;> rfl

theorem Ctx.lookup_lt {Δ : Ctx} {j : Nat} {e : Entry} (h : Ctx.lookup Δ j = some e) :
    j < Δ.length := by
  unfold Ctx.lookup at h
  cases hj : Δ[j]? with
  | none => rw [hj] at h; cases h
  | some _ => exact (List.getElem?_eq_some_iff.mp hj).1

theorem SlotOK.scope {Δ : Ctx} {σ : Sb} {i : Nat} {e : Entry} (h : SlotOK Δ σ i e)
    (hs : e.isScope = true) : ScopeOK Δ σ i e := by
  rcases h with ⟨j, hj, hl⟩ | ⟨_, _, he, _⟩ | ⟨_, _, _, he, _⟩ | ⟨_, he, _⟩ | ⟨_, he, _⟩ |
      ⟨_, _, _, he, _⟩ | ⟨j, st, _, hσ, hr, hres⟩
  · exact ⟨j, [], .inl ⟨hj, rfl⟩, by rw [resolve_nil, hl], fun hv => .root hv (Ctx.lookup_lt hl)⟩
  · subst he; simp [Entry.isScope] at hs
  · subst he; simp [Entry.isScope] at hs
  · subst he; simp [Entry.isScope] at hs
  · subst he; simp [Entry.isScope] at hs
  · subst he; simp [Entry.isScope] at hs
  · exact ⟨j, st, .inr hσ, hres, fun _ => hr⟩

/-- the level variables of `Γ` go to well-formed levels -/
theorem SbOK.lvl {Δ : Ctx} {σ : Sb} {Γ : Ctx} (hs : SbOK Δ σ Γ) :
    ∀ i, Ctx.lookup Γ i = some .lvl → LvWF Δ ((Lvl.var i).subst σ) := by
  induction hs with
  | base _ hsl => exact fun i hi => (hsl i _ hi).lvl
  | @lift Δ σ Γ e _ ih =>
    intro i hi
    obtain ⟨e0, hc, he0⟩ := Ctx.lookup_cons_inv hi
    have h0 := Entry.rename_eq_lvl he0.symm
    subst h0
    rcases hc with ⟨rfl, rfl⟩ | ⟨i', rfl, hl⟩
    · exact .var rfl
    · rw [Lvl.var_succ_subst_lift, Lvl.shift1_eq]
      exact LvWF.wk (e.subst σ) (k := 0) (Nat.zero_le _) (ih i' hl)

/-- the constraints of `Γ` hold in `Δ` -/
theorem SbOK.cstr {Δ : Ctx} {σ : Sb} {Γ : Ctx} (hs : SbOK Δ σ Γ) :
    ∀ i c, Ctx.lookup Γ i = some (.cstr c) → Holds Δ (c.subst σ) := by
  induction hs with
  | base _ hsl => exact fun i c hi => (hsl i _ hi).cstr
  | @lift Δ σ Γ e _ ih =>
    intro i c hi
    obtain ⟨e0, hc, he0⟩ := Ctx.lookup_cons_inv hi
    obtain ⟨c0, rfl, rfl⟩ := Entry.rename_eq_cstr he0.symm
    rw [Cstr.shift1_subst]
    rcases hc with ⟨rfl, rfl⟩ | ⟨i', rfl, hl⟩
    · exact Holds.of_lookup (j := 0) (by rw [Ctx.lookup_zero, Entry.subst, Entry.rename_cstr])
    · rw [Cstr.shift1_eq]
      exact Holds.wk (e.subst σ) (k := 0) (Nat.zero_le _) (ih i' c0 hl)

theorem Entry.rename1_eq (e : Entry) : e.rename (· + 1) = e.subst (wk 0) := by
  rw [Entry.rename, wk_zero]

/-- the data types and the segments of `Γ` go to references to them -/
theorem SbOK.scope {Δ : Ctx} {σ : Sb} {Γ : Ctx} (hs : SbOK Δ σ Γ) :
    ∀ i e, Ctx.lookup Γ i = some e → e.isScope = true → ScopeOK Δ σ i e := by
  induction hs with
  | base _ hsl => exact fun i e hi he => (hsl i e hi).scope he
  | @lift Δ σ Γ e _ ih =>
    intro i e' hi hsc
    obtain ⟨e0, hc, rfl⟩ := Ctx.lookup_cons_inv hi
    rcases hc with ⟨rfl, rfl⟩ | ⟨i', rfl, hl⟩
    · exact ⟨0, [], .inl ⟨rfl, rfl⟩, by rw [resolve_nil, Entry.shift1_subst]; rfl,
        fun hv => .root hv (by simp)⟩
    · rw [Entry.rename, Entry.isScope_subst] at hsc
      obtain ⟨j, st, hval, hres, hrok⟩ := ih i' e0 hl hsc
      refine ⟨j + 1, Step.substList (wk 0) st, ?_, ?_, ?_⟩
      · rcases hval with ⟨hj, rfl⟩ | hj
        · refine .inl ⟨?_, rfl⟩
          show (σ i').rename (· + 1) = _
          rw [hj]; rfl
        · refine .inr ?_
          show (σ i').rename (· + 1) = _
          rw [hj]
          simp only [Sv.rename, Tm.rename, Step.renameList_eq_subst, ← wk_zero]
      · have := resolve_wk (e.subst σ) (k := 0) (Γ := Δ) (Nat.zero_le _) j st
        simp only [Ctx.ins, skipAt_zero] at this
        rw [this, hres, Entry.shift1_subst, Entry.rename1_eq]; rfl
      · intro hv
        have := RefOK.wk (e.subst σ) (hrok hv.tail) 0 (Nat.zero_le _) (by simpa using hv)
        simpa [Ctx.ins, skipAt_zero] using this

/-! ## Every slot, in a valid target -/

theorem SbOK.slots {Δ : Ctx} {σ : Sb} {Γ : Ctx} (hs : SbOK Δ σ Γ) (hv : ValidContext Δ) :
    SlotsOK Δ σ Γ := by
  induction hs with
  | base _ hsl => exact hsl
  | @lift Δ σ Γ e _ ih =>
    have hv0 : ValidContext Δ := hv.tail
    have ih := ih hv0
    intro i e' hi
    obtain ⟨e0, hc, rfl⟩ := Ctx.lookup_cons_inv hi
    rcases hc with ⟨rfl, rfl⟩ | ⟨i', rfl, hl⟩
    · refine .inl ⟨0, rfl, ?_⟩
      rw [Entry.shift1_subst]; rfl
    · have hE : ValidContext (e.subst σ :: Δ.drop 0) := hv
      rcases ih i' e0 hl with ⟨j, hj, hlj⟩ | ⟨A, u, rfl, hu, ht⟩ |
          ⟨A, t, u, rfl, hu, ht, hd⟩ | ⟨l, rfl, hl', hw⟩ | ⟨c, rfl, hh, hj⟩ |
          ⟨A, A', j, rfl, hj, hlj, hT⟩ | ⟨j, st, hsc, hσ, hr, hres⟩
      · refine .inl ⟨j + 1, ?_, ?_⟩
        · show (σ i').rename (· + 1) = _
          rw [hj]; rfl
        · rw [Ctx.lookup_cons_succ, hlj, Entry.shift1_subst]; rfl
      · refine .inr (.inl ⟨A.rename (· + 1), u.rename (· + 1), Entry.rename_hyp _ _, ?_, ?_⟩)
        · show (σ i').rename (· + 1) = _
          rw [hu]; rfl
        · have := HasType.wk (e.subst σ) ht 0 (Nat.zero_le _) hE
          rw [Tm.var_succ_subst_lift, ← Tm.shift, Tm.shift1_subst, Tm.shift1_eq, Tm.shift1_eq]
          exact this
      · refine .inr (.inr (.inl ⟨A.rename (· + 1), t.rename (· + 1), u.rename (· + 1),
          Entry.rename_defn _ _ _, ?_, ?_, ?_⟩))
        · show (σ i').rename (· + 1) = _
          rw [hu]; rfl
        · have := HasType.wk (e.subst σ) ht 0 (Nat.zero_le _) hE
          rw [Tm.var_succ_subst_lift, ← Tm.shift, Tm.shift1_subst, Tm.shift1_eq, Tm.shift1_eq]
          exact this
        · have := DefEq.wk (e.subst σ) hd 0 (Nat.zero_le _) hE
          rw [Tm.var_succ_subst_lift, ← Tm.shift, ← Tm.shift, Tm.shift1_subst, Tm.shift1_subst,
            Tm.shift1_eq, Tm.shift1_eq, Tm.shift1_eq]
          exact this
      · refine .inr (.inr (.inr (.inl ⟨l.rename (· + 1), rfl, ?_, ?_⟩)))
        · show (σ i').rename (· + 1) = _
          rw [hl']; rfl
        · rw [← Lvl.shift, Lvl.shift1_eq]
          exact LvWF.wk (e.subst σ) (k := 0) (Nat.zero_le _) hw
      · refine .inr (.inr (.inr (.inr (.inl ⟨c.rename (· + 1), Entry.rename_cstr _ _, ?_, ?_⟩))))
        · rw [Cstr.shift1_subst, Cstr.shift1_eq]
          exact Holds.wk (e.subst σ) (k := 0) (Nat.zero_le _) hh
        · intro j hj'
          cases hσ : σ i' with
          | v j0 =>
            have := hj j0 hσ
            have h2 : σ.lift (i' + 1) = .v (j0 + 1) := by
              show (σ i').rename (· + 1) = _
              rw [hσ]; rfl
            rw [h2] at hj'
            cases hj'
            simp; omega
          | t u =>
            have h2 : σ.lift (i' + 1) = .t (u.rename (· + 1)) := by
              show (σ i').rename (· + 1) = _
              rw [hσ]; rfl
            rw [h2] at hj'; cases hj'
          | l m =>
            have h2 : σ.lift (i' + 1) = .l (m.rename (· + 1)) := by
              show (σ i').rename (· + 1) = _
              rw [hσ]; rfl
            rw [h2] at hj'; cases hj'
      · refine .inr (.inr (.inr (.inr (.inr (.inl ⟨A.rename (· + 1), A'.rename (· + 1), j + 1,
          Entry.rename_hyp _ _, ?_, ?_, ?_⟩)))))
        · show (σ i').rename (· + 1) = _
          rw [hj]; rfl
        · rw [Ctx.lookup_cons_succ, hlj]
          simp only [Option.map_some, Entry.rename_hyp]
        · have := TyEq.wk (e.subst σ) hT 0 (Nat.zero_le _) hE
          rw [← Tm.shift, ← Tm.shift, Tm.shift1_subst, Tm.shift1_eq, Tm.shift1_eq]
          exact this
      · refine .inr (.inr (.inr (.inr (.inr (.inr ⟨j + 1, Step.substList (wk 0) st, ?_, ?_, ?_, ?_⟩)))))
        · rw [Entry.rename, Entry.isScope_subst]; exact hsc
        · show (σ i').rename (· + 1) = _
          rw [hσ]
          simp only [Sv.rename, Tm.rename, Step.renameList_eq_subst, ← wk_zero]
        · have := RefOK.wk (e.subst σ) hr 0 (Nat.zero_le _) hE
          simpa [Ctx.ins, skipAt_zero] using this
        · have := resolve_wk (e.subst σ) (k := 0) (Γ := Δ) (Nat.zero_le _) j st
          simp only [Ctx.ins, skipAt_zero] at this
          rw [this, hres, Entry.shift1_subst, Entry.rename1_eq]; rfl

/-! ## Segments -/

/-- going under the entries of a segment -/
theorem SbOK.extend {Δ : Ctx} {σ : Sb} {Γ : Ctx} (hs : SbOK Δ σ Γ) :
    ∀ s : Segment, SbOK (Δ.extend (Entry.substList σ s)) (Sb.liftN s.length σ) (Γ.extend s)
  | [] => hs
  | e :: s => by
    have := SbOK.extend (hs.lift (e := e)) s
    rw [← Ctx.extend_cons, Sb.liftN_lift] at this
    rw [Ctx.extend_cons]
    exact this

/-! ## References -/

theorem Tm.ref_subst_v {σ : Sb} {i j : Nat} (hσ : σ i = .v j) (st : List Step) :
    (Tm.ref i st).subst σ = .ref j (Step.substList σ st) := by
  simp only [Tm.subst, hσ]

/-- resolving a reference through a renamed slot -/
theorem resolve_subst_v {Γ Δ : Ctx} {σ : Sb} {i j : Nat} (hσ : σ i = .v j)
    (hl : Ctx.lookup Δ j = (Ctx.lookup Γ i).map (·.subst σ)) (st : List Step) :
    resolve Δ j (Step.substList σ st) = (resolve Γ i st).map (·.subst σ) := by
  unfold resolve
  rw [hl]
  cases Ctx.lookup Γ i with
  | none => rfl
  | some e =>
    have := resolveFrom_subst σ st e (.ref i [])
    rw [Tm.ref_subst_v hσ] at this
    exact this

/-- a reference to an entry that is not a segment has no steps -/
theorem resolve_nonseg {Γ : Ctx} {i : Nat} {st : List Step} {e r : Entry}
    (hl : Ctx.lookup Γ i = some e) (he : ∀ k s, e ≠ .seg k s) (hr : resolve Γ i st = some r) :
    st = [] ∧ r = e := by
  unfold resolve at hr
  rw [hl] at hr
  cases st with
  | nil => exact ⟨rfl, (Option.some.inj hr).symm⟩
  | cons s rest =>
    obtain ⟨as, j⟩ := s
    cases e with
    | seg k s => exact absurd rfl (he k s)
    | _ => simp [resolveFrom] at hr

theorem resolve_lookup {Γ : Ctx} {i : Nat} {st : List Step} {r : Entry}
    (hr : resolve Γ i st = some r) : ∃ e, Ctx.lookup Γ i = some e := by
  unfold resolve at hr
  cases hl : Ctx.lookup Γ i with
  | none => rw [hl] at hr; cases hr
  | some e => exact ⟨e, rfl⟩

/-- Resolving through the reference a data type or a segment goes to: the
steps of the reference follow those of the reference. -/
theorem resolveFrom_append : ∀ (st1 st2 : List Step) (e : Entry) (i : Nat) (st0 : List Step),
    resolveFrom e (.ref i st0) (st1 ++ st2) =
      (resolveFrom e (.ref i st0) st1).bind fun e' => resolveFrom e' (.ref i (st0 ++ st1)) st2
  | [], st2, e, i, st0 => by simp [resolveFrom]
  | .mk as j :: rest, st2, e, i, st0 => by
    simp only [List.cons_append, resolveFrom]
    split
    · split
      · rfl
      · simp only [Tm.addStep, Option.bind_some]
        refine (resolveFrom_append rest st2 _ i _).trans ?_
        simp only [List.append_assoc, List.singleton_append]
    · rfl

theorem resolve_append (Δ : Ctx) (j : Nat) (st0 st : List Step) :
    resolve Δ j (st0 ++ st) = (resolve Δ j st0).bind fun e => resolveFrom e (.ref j st0) st := by
  unfold resolve
  cases Ctx.lookup Δ j with
  | none => rfl
  | some e => simpa using resolveFrom_append st0 st e j []

/-- resolving a reference through the reference a data type or a segment goes to -/
theorem resolve_subst_scope {Γ Δ : Ctx} {σ : Sb} {i j : Nat} {st0 : List Step}
    (hσ : ScopeVal σ i j st0) {e : Entry} (hl : Ctx.lookup Γ i = some e)
    (hres : resolve Δ j st0 = some (e.subst σ)) (st : List Step) :
    resolve Δ j (st0 ++ Step.substList σ st) = (resolve Γ i st).map (·.subst σ) := by
  rw [resolve_append, hres]
  unfold resolve
  rw [hl]
  have := resolveFrom_subst σ st e (.ref i [])
  rw [hσ.ref_subst []] at this
  simpa [Step.substList] using this

/-- what a resolved reference becomes: a reference through which it resolves,
or a slot without steps -/
theorem SbOK.resolve_cases {Δ : Ctx} {σ : Sb} {Γ : Ctx} (hs : SbOK Δ σ Γ) (hv : ValidContext Δ)
    {i : Nat} {st : List Step} {r : Entry} (hr : resolve Γ i st = some r) :
    (∃ j st0, ScopeVal σ i j st0 ∧ resolve Δ j (st0 ++ Step.substList σ st) = some (r.subst σ) ∧
      RefOK Δ j st0) ∨ (st = [] ∧ SlotOK Δ σ i r) := by
  obtain ⟨e, hl⟩ := resolve_lookup hr
  have hsl := hs.slots hv i e hl
  rcases hsl with ⟨j, hσ, hlj⟩ | hother
  · refine .inl ⟨j, [], .inl ⟨hσ, rfl⟩, ?_, .root hv (Ctx.lookup_lt hlj)⟩
    rw [List.nil_append, resolve_subst_v hσ (by rw [hlj, hl]; rfl), hr]; rfl
  · rcases hother with h2 | h3 | h4 | h5 | h6 | ⟨j, st0, hsc, hσ, hrok, hres⟩
    · have hns : ∀ k s, e ≠ .seg k s := by
        intro k s he; subst he; obtain ⟨_, _, h, _⟩ := h2; cases h
      obtain ⟨rfl, rfl⟩ := resolve_nonseg hl hns hr
      exact .inr ⟨rfl, .inr (.inl h2)⟩
    · have hns : ∀ k s, e ≠ .seg k s := by
        intro k s he; subst he; obtain ⟨_, _, _, h, _⟩ := h3; cases h
      obtain ⟨rfl, rfl⟩ := resolve_nonseg hl hns hr
      exact .inr ⟨rfl, .inr (.inr (.inl h3))⟩
    · have hns : ∀ k s, e ≠ .seg k s := by
        intro k s he; subst he; obtain ⟨_, h, _⟩ := h4; cases h
      obtain ⟨rfl, rfl⟩ := resolve_nonseg hl hns hr
      exact .inr ⟨rfl, .inr (.inr (.inr (.inl h4)))⟩
    · have hns : ∀ k s, e ≠ .seg k s := by
        intro k s he; subst he; obtain ⟨_, h, _⟩ := h5; cases h
      obtain ⟨rfl, rfl⟩ := resolve_nonseg hl hns hr
      exact .inr ⟨rfl, .inr (.inr (.inr (.inr (.inl h5))))⟩
    · have hns : ∀ k s, e ≠ .seg k s := by
        intro k s he; subst he; obtain ⟨_, _, _, h, _⟩ := h6; cases h
      obtain ⟨rfl, rfl⟩ := resolve_nonseg hl hns hr
      exact .inr ⟨rfl, .inr (.inr (.inr (.inr (.inr (.inl h6)))))⟩
    · refine .inl ⟨j, st0, .inr hσ, ?_, hrok⟩
      rw [resolve_subst_scope (.inr hσ) hl hres, hr]; rfl

/-- a data type or a segment resolved from a reference is reached through the
reference its slot goes to, through which every reference resolves -/
theorem SbOK.resolve_scope {Δ : Ctx} {σ : Sb} {Γ : Ctx} (hs : SbOK Δ σ Γ)
    {i : Nat} {st : List Step} {r : Entry} (hr : resolve Γ i st = some r) (hsc : r.isScope = true) :
    ∃ j st0, ScopeVal σ i j st0 ∧ (ValidContext Δ → RefOK Δ j st0) ∧ ∀ st' : List Step,
      resolve Δ j (st0 ++ Step.substList σ st') = (resolve Γ i st').map (·.subst σ) := by
  obtain ⟨e, hl⟩ := resolve_lookup hr
  cases he : e.isScope with
  | true =>
    obtain ⟨j, st0, hσ, hres, hrok⟩ := hs.scope i e hl he
    exact ⟨j, st0, hσ, hrok, resolve_subst_scope hσ hl hres⟩
  | false =>
    have hns : ∀ k s, e ≠ .seg k s := by
      intro k s h; subst h; simp [Entry.isScope] at he
    obtain ⟨rfl, rfl⟩ := resolve_nonseg hl hns hr
    rw [he] at hsc; cases hsc

theorem Tm.recT_subst (σ : Sb) (R : Tm) (fs : List Fix) :
    (Tm.recT R fs).subst σ = .recT (R.subst σ) (Fix.substList σ fs) := by
  rw [Tm.subst]

theorem Tm.new_subst (σ : Sb) (R : Tm) (as : List Tm) :
    (Tm.new R as).subst σ = .new (R.subst σ) (as.map (·.subst σ)) := by
  rw [Tm.subst, Tm.substList_eq_map]

/-! ## Level judgements -/

theorem LvWF.subst {Δ : Ctx} {σ : Sb} {Γ : Ctx} (hs : SbOK Δ σ Γ) {l : Lvl} (h : LvWF Γ l) :
    LvWF Δ (l.subst σ) := by
  induction h with
  | var h => exact hs.lvl _ h
  | zero => exact .zero
  | suc _ ih => exact .suc ih
  | max _ _ iha ihb => exact .max iha ihb

theorem LvLe.subst {Δ : Ctx} {σ : Sb} {Γ : Ctx} (hs : SbOK Δ σ Γ) {l m : Lvl} (h : LvLe Γ l m) :
    LvLe Δ (l.subst σ) (m.subst σ) := by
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
  | hypLe h => exact hs.cstr _ _ h
  | hypLt h => exact hs.cstr _ _ h
  | hypEqL h => exact (hs.cstr _ _ h).1
  | hypEqR h => exact (hs.cstr _ _ h).2

theorem LvEq.subst {Δ : Ctx} {σ : Sb} {Γ : Ctx} (hs : SbOK Δ σ Γ) {l m : Lvl} (h : LvEq Γ l m) :
    LvEq Δ (l.subst σ) (m.subst σ) :=
  ⟨LvLe.subst hs h.1, LvLe.subst hs h.2⟩

theorem Holds.subst {Δ : Ctx} {σ : Sb} {Γ : Ctx} (hs : SbOK Δ σ Γ) {c : Cstr} (h : Holds Γ c) :
    Holds Δ (c.subst σ) := by
  unfold Holds at h ⊢
  simp only [Cstr.subst]
  cases hr : c.rel <;> rw [hr] at h
  · exact LvLe.subst hs h
  · exact LvLe.subst hs h
  · exact LvEq.subst hs h

theorem CstrWF.subst {Δ : Ctx} {σ : Sb} {Γ : Ctx} (hs : SbOK Δ σ Γ) {c : Cstr} (h : CstrWF Γ c) :
    CstrWF Δ (c.subst σ) :=
  ⟨LvWF.subst hs h.1, LvWF.subst hs h.2⟩

end Unit.Kernel
