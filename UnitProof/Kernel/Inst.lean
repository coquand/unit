module

public import UnitProof.Kernel.Substitution

/-!
# Instantiation

UnitProof/Kernel/Inst.lean -- the substitutions of the rules that bind one
slot, as instances of the substitution lemma: instantiating a hypothesis or
a definition with a term, a level variable with a level, and discharging a
constraint that holds.

## Main results

* `Unit.Kernel.HasType.inst`, `Unit.Kernel.IsType.inst`,
  `Unit.Kernel.DefEq.inst`, `Unit.Kernel.TyEq.inst`: instantiating a
  hypothesis.
* `Unit.Kernel.HasType.instDefn`: instantiating a definition with its body.
* `Unit.Kernel.HasType.instL`: instantiating a level variable.
* `Unit.Kernel.HasType.unbind`: discharging a constraint.
-/

@[expose] public section

namespace Unit.Kernel

/-! ## The identity substitution on entries -/

theorem teleSubst_id_gen : ∀ (σ : Sb), IdH σ → ∀ Θ : List Tm, teleSubst σ Θ = Θ
  | _, _, [] => rfl
  | σ, h, A :: Θ => by
    rw [teleSubst, Tm.subst_id_gen σ h, teleSubst_id_gen σ.lift h.lift Θ]

theorem Field.subst_id_gen {σ : Sb} (h : IdH σ) : ∀ f : Field, f.subst σ = f
  | .arg A => by rw [Field.subst, Tm.subst_id_gen σ h]
  | .recur Δ es => by
    rw [Field.subst, teleSubst_id_gen σ h]
    congr 1
    conv => rhs; rw [← List.map_id es]
    apply List.map_congr_left
    intro e _
    exact Tm.subst_id_gen _ (h.liftN _) e

theorem fieldsSubst_id_gen : ∀ (σ : Sb), IdH σ → ∀ fs : List Field, fieldsSubst σ fs = fs
  | _, _, [] => rfl
  | σ, h, f :: fs => by
    rw [fieldsSubst, Field.subst_id_gen h, fieldsSubst_id_gen σ.lift h.lift fs]

theorem Ctor.subst_id_gen {σ : Sb} (h : IdH σ) (c : Ctor) : c.subst σ = c := by
  obtain ⟨fs, tgt⟩ := c
  simp only [Ctor.subst, fieldsSubst_id_gen σ h]
  congr 1
  conv => rhs; rw [← List.map_id tgt]
  apply List.map_congr_left
  intro e _
  exact Tm.subst_id_gen _ (h.liftN _) e

mutual
theorem Entry.subst_id_gen {σ : Sb} (h : IdH σ) : ∀ e : Entry, e.subst σ = e
  | .hyp A => by rw [Entry.subst, Tm.subst_id_gen σ h]
  | .defn A t => by rw [Entry.subst, Tm.subst_id_gen σ h, Tm.subst_id_gen σ h]
  | .lvl => by rw [Entry.subst]
  | .cstr c => by rw [Entry.subst, Cstr.subst_id_gen h]
  | .data ps ix l cs => by
    rw [Entry.subst, teleSubst_id_gen σ h, teleSubst_id_gen _ (h.liftN _), Lvl.subst_id_gen h]
    congr 1
    conv => rhs; rw [← List.map_id cs]
    apply List.map_congr_left
    intro c _
    exact Ctor.subst_id_gen (h.liftN _) c
  | .seg k s => by rw [Entry.subst, Entry.substList_id_gen h s]

theorem Entry.substList_id_gen {σ : Sb} (h : IdH σ) : ∀ s : List Entry, Entry.substList σ s = s
  | [] => rfl
  | e :: s => by rw [Entry.substList, Entry.subst_id_gen h e, Entry.substList_id_gen h.lift s]
end

/-! ## Shifting, then instantiating the new slot -/

theorem CompH.shift_prepend (x : Sv) :
    CompH (Sb.ren (· + 1)) (Sb.prepend [x] 0) (fun i => .v i) := by
  intro i
  show Sb.prepend [x] 0 (i + 1) = _
  simp [Sb.prepend]

theorem Tm.shift_inst (x : Sv) (t : Tm) : (t.shift 1).subst (Sb.prepend [x] 0) = t := by
  rw [Tm.shift, Tm.rename_eq_subst, Tm.subst_subst_of (CompH.shift_prepend x)]
  exact Tm.subst_id t

theorem Cstr.shift_inst (x : Sv) (c : Cstr) : (c.rename (· + 1)).subst (Sb.prepend [x] 0) = c := by
  rw [Cstr.rename_eq_subst, Cstr.subst_subst_of (CompH.shift_prepend x)]
  exact Cstr.subst_id_gen (fun _ => rfl) c

theorem Entry.shift_inst (x : Sv) (e : Entry) : (e.rename (· + 1)).subst (Sb.prepend [x] 0) = e := by
  rw [Entry.rename, Entry.subst_subst_of (CompH.shift_prepend x)]
  exact Entry.subst_id_gen (fun _ => rfl) e

theorem Tm.var_subst_t {σ : Sb} {i : Nat} {u : Tm} (h : σ i = .t u) : (Tm.var i).subst σ = u := by
  rw [Tm.subst_ref, h, Step.substList]
  cases u <;> simp [Sv.refAt]

theorem prepend_one_zero (x : Sv) : Sb.prepend [x] 0 0 = x := rfl

theorem prepend_one_succ (x : Sv) (i : Nat) : Sb.prepend [x] 0 (i + 1) = .v i := by
  simp [Sb.prepend]

/-- every slot below the instantiated one is renamed -/
theorem SlotsOK.of_prepend_one {Γ : Ctx} {e0 : Entry} {x : Sv}
    (h0 : SlotOK Γ (Sb.prepend [x] 0) 0 (e0.rename (· + 1))) :
    SlotsOK Γ (Sb.prepend [x] 0) (e0 :: Γ) := by
  intro i e hl
  obtain ⟨e1, hc, rfl⟩ := Ctx.lookup_cons_inv hl
  rcases hc with ⟨rfl, rfl⟩ | ⟨i', rfl, hl'⟩
  · exact h0
  · refine .inl ⟨i', prepend_one_succ x i', ?_⟩
    rw [Entry.shift_inst, hl']

/-! ## The instances -/

theorem SbOK.instHyp {Γ : Ctx} {A a : Tm} (hv : ValidContext Γ) (ha : HasType Γ a A) :
    SbOK Γ (Sb.prepend [.t a] 0) (.hyp A :: Γ) := by
  refine .base hv (SlotsOK.of_prepend_one ?_)
  refine .inr (.inl ⟨A.rename (· + 1), a, Entry.rename_hyp _ _, rfl, ?_⟩)
  rw [Tm.var_subst_t (prepend_one_zero _), ← Tm.shift, Tm.shift_inst]
  exact ha

theorem SbOK.instDefn {Γ : Ctx} {A t : Tm} (hv : ValidContext Γ) (ht : HasType Γ t A) :
    SbOK Γ (Sb.prepend [.t t] 0) (.defn A t :: Γ) := by
  refine .base hv (SlotsOK.of_prepend_one ?_)
  refine .inr (.inr (.inl ⟨A.rename (· + 1), t.rename (· + 1), t, Entry.rename_defn _ _ _, rfl,
    ?_, ?_⟩))
  · rw [Tm.var_subst_t (prepend_one_zero _), ← Tm.shift, Tm.shift_inst]
    exact ht
  · rw [Tm.var_subst_t (prepend_one_zero _), ← Tm.shift, ← Tm.shift, Tm.shift_inst, Tm.shift_inst]
    exact .refl ht

theorem SbOK.instLvl {Γ : Ctx} {l : Lvl} (hv : ValidContext Γ) (hl : LvWF Γ l) :
    SbOK Γ (Sb.prepend [.l l] 0) (.lvl :: Γ) := by
  refine .base hv (SlotsOK.of_prepend_one ?_)
  exact .inr (.inr (.inr (.inl ⟨l, by simp [Entry.rename, Entry.subst], rfl, hl⟩)))

theorem SbOK.unbind {Γ : Ctx} {c : Cstr} (hv : ValidContext Γ) (hc : Holds Γ c) :
    SbOK Γ (Sb.prepend [.t (.U .zero)] 0) (.cstr c :: Γ) := by
  refine .base hv (SlotsOK.of_prepend_one ?_)
  refine .inr (.inr (.inr (.inr (.inl ⟨c.rename (· + 1), Entry.rename_cstr _ _, ?_, ?_⟩))))
  · rw [Cstr.shift_inst]; exact hc
  · intro j hj; cases hj

theorem HasType.inst {Γ : Ctx} {A B a b : Tm} (hb : HasType (.hyp A :: Γ) b B)
    (ha : HasType Γ a A) : HasType Γ (b.inst a) (B.inst a) :=
  HasType.subst hb _ _ (SbOK.instHyp ha.valid ha)

theorem IsType.inst {Γ : Ctx} {A B a : Tm} (hB : IsType (.hyp A :: Γ) B)
    (ha : HasType Γ a A) : IsType Γ (B.inst a) :=
  IsType.subst hB _ _ (SbOK.instHyp ha.valid ha)

theorem DefEq.inst {Γ : Ctx} {A B a b b' : Tm} (hb : DefEq (.hyp A :: Γ) b b' B)
    (ha : HasType Γ a A) : DefEq Γ (b.inst a) (b'.inst a) (B.inst a) :=
  DefEq.subst hb _ _ (SbOK.instHyp ha.valid ha)

theorem TyEq.inst {Γ : Ctx} {A B B' a : Tm} (hB : TyEq (.hyp A :: Γ) B B')
    (ha : HasType Γ a A) : TyEq Γ (B.inst a) (B'.inst a) :=
  TyEq.subst hB _ _ (SbOK.instHyp ha.valid ha)

theorem HasType.instDefn {Γ : Ctx} {A B t b : Tm} (hb : HasType (.defn A t :: Γ) b B)
    (ht : HasType Γ t A) : HasType Γ (b.inst t) (B.inst t) :=
  HasType.subst hb _ _ (SbOK.instDefn ht.valid ht)

theorem IsType.instDefn {Γ : Ctx} {A B t : Tm} (hB : IsType (.defn A t :: Γ) B)
    (ht : HasType Γ t A) : IsType Γ (B.inst t) :=
  IsType.subst hB _ _ (SbOK.instDefn ht.valid ht)

theorem HasType.instL {Γ : Ctx} {A t : Tm} {l : Lvl} (ht : HasType (.lvl :: Γ) t A)
    (hl : LvWF Γ l) : HasType Γ (t.instL l) (A.instL l) :=
  HasType.subst ht _ _ (SbOK.instLvl ht.valid.tail hl)

theorem IsType.instL {Γ : Ctx} {A : Tm} {l : Lvl} (hA : IsType (.lvl :: Γ) A)
    (hl : LvWF Γ l) : IsType Γ (A.instL l) :=
  IsType.subst hA _ _ (SbOK.instLvl hA.valid.tail hl)

theorem HasType.unbind {Γ : Ctx} {A t : Tm} {c : Cstr} (ht : HasType (.cstr c :: Γ) t A)
    (hc : Holds Γ c) : HasType Γ t.unbind A.unbind :=
  HasType.subst ht _ _ (SbOK.unbind ht.valid.tail hc)

theorem IsType.unbind {Γ : Ctx} {A : Tm} {c : Cstr} (hA : IsType (.cstr c :: Γ) A)
    (hc : Holds Γ c) : IsType Γ A.unbind :=
  IsType.subst hA _ _ (SbOK.unbind hA.valid.tail hc)

end Unit.Kernel
