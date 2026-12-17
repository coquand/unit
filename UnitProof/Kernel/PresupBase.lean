module

public import UnitProof.Kernel.ModelFacts
public import UnitProof.Kernel.CtxConv

/-!
# Lemmas for presupposition

UnitProof/Kernel/PresupBase.lean -- the lemmas of the presupposition proof
(`UnitProof/Kernel/Presupposition.lean`) for the core of the kernel:
universes, path induction, functionality at one slot, and η.

## Main results

* `Unit.Kernel.ModelFacts.inst_funct`, `Unit.Kernel.ModelFacts.instL_funct`:
  instantiating at equal terms or levels gives equal types.
* `Unit.Kernel.ModelFacts.eta_typed`, `Unit.Kernel.ModelFacts.leta_typed`:
  η-expansions are typed.
-/

@[expose] public section

namespace Unit.Kernel

/-! ## Levels and universes -/

theorem LvEq.suc {Γ : Ctx} {l m : Lvl} (h : LvEq Γ l m) : LvEq Γ (.suc l) (.suc m) :=
  ⟨.sucMono h.1, .sucMono h.2⟩

theorem LvEq.symm {Γ : Ctx} {l m : Lvl} (h : LvEq Γ l m) : LvEq Γ m l := ⟨h.2, h.1⟩

theorem LvEq.refl' {Γ : Ctx} (l : Lvl) : LvEq Γ l l := ⟨.refl, .refl⟩

/-- the universes at equal levels are equal types -/
theorem TyEq.univEq {Γ : Ctx} {l m : Lvl} (hv : ValidContext Γ) (hl : LvWF Γ l) (hm : LvWF Γ m)
    (h : LvEq Γ l m) : TyEq Γ (.U l) (.U m) :=
  .univ (.univ hv hl hm h)

/-! ## Instantiating the binders of path induction -/

theorem Lvl.shift2_inst_lift (y : Tm) : ∀ m : Lvl,
    (Lvl.shift 2 m).subst (Sb.prepend [.t y] 0).lift = Lvl.shift 1 m
  | .var i => by
    simp only [Lvl.shift, Lvl.rename, Lvl.subst, Sb.lift]
    simp [Sb.prepend, Sv.rename]
  | .zero => rfl
  | .suc l => by
    have ih := Lvl.shift2_inst_lift y l
    simp only [Lvl.shift, Lvl.rename, Lvl.subst] at ih ⊢
    rw [ih]
  | .max a b => by
    have iha := Lvl.shift2_inst_lift y a
    have ihb := Lvl.shift2_inst_lift y b
    simp only [Lvl.shift, Lvl.rename, Lvl.subst] at iha ihb ⊢
    rw [iha, ihb]

theorem Lvl.shift1_inst (p : Tm) : ∀ m : Lvl, (Lvl.shift 1 m).subst (Sb.prepend [.t p] 0) = m
  | .var i => by simp [Lvl.shift, Lvl.rename, Lvl.subst, Sb.prepend]
  | .zero => rfl
  | .suc l => by
    have ih := Lvl.shift1_inst p l
    simp only [Lvl.shift, Lvl.rename, Lvl.subst] at ih ⊢
    rw [ih]
  | .max a b => by
    have iha := Lvl.shift1_inst p a
    have ihb := Lvl.shift1_inst p b
    simp only [Lvl.shift, Lvl.rename, Lvl.subst] at iha ihb ⊢
    rw [iha, ihb]

/-- the motive of path induction, at an endpoint and a path, is small -/
theorem HasType.motiveApps {Γ : Ctx} {A x C y p : Tm} {m : Lvl}
    (hC : HasType Γ C (.pi A (.pi (.id (A.shift 1) (x.shift 1) (.var 0)) (.U (Lvl.shift 2 m)))))
    (hy : HasType Γ y A) (hp : HasType Γ p (.id A x y)) : HasType Γ (apps C [y, p]) (.U m) := by
  have h1 := HasType.app hC hy
  have e1 : (Tm.pi (.id (A.shift 1) (x.shift 1) (.var 0)) (.U (Lvl.shift 2 m))).inst y =
      .pi (.id A x y) (.U (Lvl.shift 1 m)) := by
    have hv0 : (Tm.var 0).subst (Sb.prepend [.t y] 0) = y := Tm.var_subst_t (prepend_one_zero _)
    simp only [Tm.inst, Tm.subst] at hv0 ⊢
    rw [Tm.shift_inst, Tm.shift_inst, Lvl.shift2_inst_lift, hv0]
  rw [e1] at h1
  have h2 := HasType.app h1 hp
  have e2 : (Tm.U (Lvl.shift 1 m)).inst p = .U m := by
    simp only [Tm.inst, Tm.subst]; rw [Lvl.shift1_inst]
  rw [e2] at h2
  exact h2

/-- the motive of path induction at equal endpoints and paths -/
theorem DefEq.motiveApps {Γ : Ctx} {A x C C' y y' p p' : Tm} {m : Lvl}
    (hC : DefEq Γ C C' (.pi A (.pi (.id (A.shift 1) (x.shift 1) (.var 0)) (.U (Lvl.shift 2 m)))))
    (hy : DefEq Γ y y' A) (hp : DefEq Γ p p' (.id A x y)) :
    DefEq Γ (apps C [y, p]) (apps C' [y', p']) (.U m) := by
  have h1 := DefEq.app hC hy
  have e1 : (Tm.pi (.id (A.shift 1) (x.shift 1) (.var 0)) (.U (Lvl.shift 2 m))).inst y =
      .pi (.id A x y) (.U (Lvl.shift 1 m)) := by
    have hv0 : (Tm.var 0).subst (Sb.prepend [.t y] 0) = y := Tm.var_subst_t (prepend_one_zero _)
    simp only [Tm.inst, Tm.subst] at hv0 ⊢
    rw [Tm.shift_inst, Tm.shift_inst, Lvl.shift2_inst_lift, hv0]
  rw [e1] at h1
  have h2 := DefEq.app h1 hp
  have e2 : (Tm.U (Lvl.shift 1 m)).inst p = .U m := by
    simp only [Tm.inst, Tm.subst]; rw [Lvl.shift1_inst]
  rw [e2] at h2
  exact h2

/-! ## Functionality at one slot -/

/-- the identity is a substitution of a valid context into itself -/
theorem SbOK.id {Γ : Ctx} (hv : ValidContext Γ) : SbOK Γ Sb.id Γ :=
  .base hv fun i e hl => .inl ⟨i, rfl, by rw [Entry.subst_sbId, hl]⟩

/-- instantiating a family at equal terms gives equal types -/
theorem ModelFacts.inst_funct (M : ModelFacts) {Γ : Ctx} {A B a a' : Tm}
    (hB : IsType (.hyp A :: Γ) B) (ha : HasType Γ a A) (ha' : HasType Γ a' A)
    (hd : DefEq Γ a a' A) : TyEq Γ (B.inst a) (B.inst a') := by
  refine M.funct (SbOK.instHyp ha.valid ha) ?_ hB
  intro i e hl
  obtain ⟨e0, hc, rfl⟩ := Ctx.lookup_cons_inv hl
  rcases hc with ⟨rfl, rfl⟩ | ⟨i', rfl, _⟩
  · refine .inr (.inl ⟨A.rename (· + 1), by rw [Entry.rename_hyp]; rfl,
      by rw [Entry.rename_hyp]; rfl, ?_⟩)
    rw [Tm.var_subst_t (prepend_one_zero _), Tm.var_subst_t (prepend_one_zero _), ← Tm.shift,
      Tm.shift_inst]
    exact hd
  · exact .inl (by rw [prepend_one_succ, prepend_one_succ])

/-- instantiating a family over a level at equal levels gives equal types -/
theorem ModelFacts.instL_funct (M : ModelFacts) {Γ : Ctx} {A : Tm} {l l' : Lvl}
    (hA : IsType (.lvl :: Γ) A) (hl : LvWF Γ l) (hl' : LvWF Γ l') (he : LvEq Γ l l') :
    TyEq Γ (A.instL l) (A.instL l') := by
  refine M.funct (SbOK.instLvl hA.valid.tail hl) ?_ hA
  intro i e hl0
  obtain ⟨e0, hc, rfl⟩ := Ctx.lookup_cons_inv hl0
  rcases hc with ⟨rfl, rfl⟩ | ⟨i', rfl, _⟩
  · exact .inr (.inr ⟨by simp [Entry.rename, Entry.subst], he⟩)
  · exact .inl (by rw [prepend_one_succ, prepend_one_succ])

/-! ## η -/

/-- the substitution that keeps every slot but reads the last one as a term
(or a level) that is its own variable -/
def selfSb (x : Sv) : Sb := fun i => if i = 0 then x else .v i

theorem selfSb_comp (x : Sv) :
    CompH (wk 0).lift (Sb.prepend [x] 0) (selfSb x) := by
  intro i
  cases i with
  | zero => rfl
  | succ i =>
    show (((wk 0) i).rename (· + 1)).subst _ = _
    rw [wk_zero]
    simp [Sb.ren, Sv.rename, Sv.subst, selfSb, Sb.prepend]

theorem selfSb_comp_wk (x : Sv) : CompH (wk 0) (selfSb x) (wk 0) := by
  intro i
  rw [wk_zero]
  simp [Sb.ren, Sv.subst, selfSb]

/-- the last slot read as its own variable is a substitution of the context
into itself -/
theorem SbOK.selfHyp {Γ : Ctx} {A : Tm} (hv : ValidContext (.hyp A :: Γ)) :
    SbOK (.hyp A :: Γ) (selfSb (.t (.var 0))) (.hyp A :: Γ) := by
  have hvar : HasType (.hyp A :: Γ) (.var 0) (A.shift 1) :=
    .ref (.root hv (by simp)) (by rw [resolve_nil, Ctx.lookup_zero, Entry.rename_hyp]) rfl
  refine .base hv fun i e hl => ?_
  obtain ⟨e0, hc, rfl⟩ := Ctx.lookup_cons_inv hl
  rcases hc with ⟨rfl, rfl⟩ | ⟨i', rfl, hl'⟩
  · refine .inr (.inl ⟨A.rename (· + 1), .var 0, Entry.rename_hyp _ _, rfl, ?_⟩)
    rw [Tm.var_subst_t (show selfSb (.t (.var 0)) 0 = _ from rfl), ← Tm.shift, Tm.shift1_eq,
      Tm.subst_subst_of (selfSb_comp_wk _), ← Tm.shift1_eq]
    exact hvar
  · refine .inl ⟨i' + 1, rfl, ?_⟩
    rw [Ctx.lookup_cons_succ, hl', Entry.rename1_eq, Entry.subst_subst_of (selfSb_comp_wk _)]
    rfl

theorem SbOK.selfLvl {Γ : Ctx} (hv : ValidContext (.lvl :: Γ)) :
    SbOK (.lvl :: Γ) (selfSb (.l (.var 0))) (.lvl :: Γ) := by
  refine .base hv fun i e hl => ?_
  obtain ⟨e0, hc, rfl⟩ := Ctx.lookup_cons_inv hl
  rcases hc with ⟨rfl, rfl⟩ | ⟨i', rfl, hl'⟩
  · exact .inr (.inr (.inr (.inl ⟨.var 0, by simp [Entry.rename, Entry.subst], rfl,
      .var (by rw [Ctx.lookup_zero]; rfl)⟩)))
  · refine .inl ⟨i' + 1, rfl, ?_⟩
    rw [Ctx.lookup_cons_succ, hl', Entry.rename1_eq, Entry.subst_subst_of (selfSb_comp_wk _)]
    rfl

/-- a family over a hypothesis, instantiated at the hypothesis seen one slot
up, is equal to itself -/
theorem ModelFacts.selfHyp (M : ModelFacts) {Γ : Ctx} {A B : Tm} (hB : IsType (.hyp A :: Γ) B) :
    TyEq (.hyp A :: Γ) ((B.subst (wk 0).lift).inst (.var 0)) B := by
  have hv := hB.valid
  have e : (B.subst (wk 0).lift).inst (.var 0) = B.subst (selfSb (.t (.var 0))) :=
    Tm.subst_subst_of (selfSb_comp _) B
  have := M.funct (σ' := Sb.id) (SbOK.selfHyp hv) ?_ hB
  · rw [e]; simpa only [Tm.subst_sbId] using this
  · intro i e0 hl
    obtain ⟨e1, hc, rfl⟩ := Ctx.lookup_cons_inv hl
    rcases hc with ⟨rfl, rfl⟩ | ⟨i', rfl, _⟩
    · refine .inr (.inl ⟨A.rename (· + 1), by rw [Entry.rename_hyp]; rfl,
        by rw [Entry.rename_hyp]; rfl, ?_⟩)
      have hvar : HasType (.hyp A :: Γ) (.var 0) (A.shift 1) :=
        .ref (.root hv (by simp)) (by rw [resolve_nil, Ctx.lookup_zero, Entry.rename_hyp]) rfl
      rw [Tm.var_subst_t (show selfSb (.t (.var 0)) 0 = _ from rfl), ← Tm.shift, Tm.shift1_eq,
        Tm.subst_subst_of (selfSb_comp_wk _), ← Tm.shift1_eq]
      exact .refl hvar
    · exact .inl rfl

theorem ModelFacts.selfLvl (M : ModelFacts) {Γ : Ctx} {A : Tm} (hA : IsType (.lvl :: Γ) A) :
    TyEq (.lvl :: Γ) ((A.subst (wk 0).lift).instL (.var 0)) A := by
  have hv := hA.valid
  have e : (A.subst (wk 0).lift).instL (.var 0) = A.subst (selfSb (.l (.var 0))) :=
    Tm.subst_subst_of (selfSb_comp _) A
  have := M.funct (σ' := Sb.id) (SbOK.selfLvl hv) ?_ hA
  · rw [e]; simpa only [Tm.subst_sbId] using this
  · intro i e0 hl
    obtain ⟨e1, hc, rfl⟩ := Ctx.lookup_cons_inv hl
    rcases hc with ⟨rfl, rfl⟩ | ⟨i', rfl, _⟩
    · exact .inr (.inr ⟨by simp [Entry.rename, Entry.subst], LvEq.refl' _⟩)
    · exact .inl rfl

/-- the η-expansion of a function has its type -/
theorem ModelFacts.eta_typed (M : ModelFacts) {Γ : Ctx} {f A B : Tm} (hf : HasType Γ f (.pi A B))
    (hA : IsType Γ A) (hB : IsType (.hyp A :: Γ) B) :
    HasType Γ (.lam (.app (f.shift 1) (.var 0))) (.pi A B) := by
  have hv : ValidContext (.hyp A :: Γ) := .hyp hA
  have hf' := HasType.wk (.hyp A) hf 0 (Nat.zero_le _) (by simpa using hv)
  simp only [Ctx.ins] at hf'
  have hvar : HasType (.hyp A :: Γ) (.var 0) (A.subst (wk 0)) := by
    refine .ref (.root hv (by simp)) (by rw [resolve_nil, Ctx.lookup_zero, Entry.rename_hyp]) ?_
    rw [← Tm.shift1_eq]; rfl
  have happ := HasType.app (by simpa only [Tm.subst] using hf') hvar
  rw [← Tm.shift1_eq] at happ
  exact .lam hA (.conv happ (M.selfHyp hB))

/-- the η-expansion of a level function has its type -/
theorem ModelFacts.leta_typed (M : ModelFacts) {Γ : Ctx} {t A : Tm} (ht : HasType Γ t (.lpi A))
    (hA : IsType (.lvl :: Γ) A) : HasType Γ (.llam (.lapp (Tm.shift 1 t) (.var 0))) (.lpi A) := by
  have hv : ValidContext (.lvl :: Γ) := hA.valid
  have ht' := HasType.wk .lvl ht 0 (Nat.zero_le _) (by simpa using hv)
  simp only [Ctx.ins] at ht'
  have happ := HasType.lapp (by simpa only [Tm.subst] using ht')
    (LvWF.var (i := 0) (by rw [Ctx.lookup_zero]; simp [Entry.rename, Entry.subst]) :
      LvWF (.lvl :: Γ) (.var 0))
  rw [← Tm.shift1_eq] at happ
  exact .llam (.conv happ (M.selfLvl hA))

end Unit.Kernel
