module

public import UnitProof.Kernel.Shape

/-!
# Weakening: levels and the syntactic lemmas

UnitProof/Kernel/WeakenBase.lean -- the substitution `wk k` of weakening at
depth `k`, the level judgements under inserting an entry, and the
commutation of instantiation, shifts and telescopes with substitution in the
forms the rules use.

## Main results

* `Unit.Kernel.LvWF.wk`, `Unit.Kernel.LvLe.wk`, `Unit.Kernel.Holds.wk`.
* `Unit.Kernel.Tm.inst_subst`, `Unit.Kernel.Tm.instL_subst`,
  `Unit.Kernel.Tm.unbind_subst`.
-/

@[expose] public section

namespace Unit.Kernel

/-- the substitution of weakening at depth `k`: the slot `k` is skipped -/
abbrev wk (k : Nat) : Sb := Sb.ren (skipAt k)

theorem repeat_liftRen_skipAt (k : Nat) : ∀ n, Nat.repeat liftRen n (skipAt k) = skipAt (n + k)
  | 0 => by simp [Nat.repeat]
  | n + 1 => by
    show liftRen (Nat.repeat liftRen n (skipAt k)) = _
    rw [repeat_liftRen_skipAt k n, liftRen_skipAt, show n + 1 + k = n + k + 1 by omega]

theorem wk_lift (k : Nat) : (wk k).lift = wk (k + 1) := by
  rw [Sb.lift_ren, liftRen_skipAt]

theorem wk_liftN (k n : Nat) : Sb.liftN n (wk k) = wk (n + k) := by
  rw [Sb.liftN_ren, repeat_liftRen_skipAt]

/-! ## Contexts with an inserted entry -/

theorem Ctx.length_ins (E : Entry) : ∀ (k : Nat) (Γ : Ctx), k ≤ Γ.length →
    (Γ.ins E k).length = Γ.length + 1
  | 0, _, _ => rfl
  | k + 1, [], hk => absurd hk (by simp)
  | k + 1, _ :: Γ, hk => by
    simp only [Ctx.ins, List.length_cons]
    rw [Ctx.length_ins E k Γ (by simp at hk; omega)]

theorem Ctx.lookup_ins_wk (E : Entry) {k : Nat} {Γ : Ctx} (hk : k ≤ Γ.length) (i : Nat) :
    Ctx.lookup (Γ.ins E k) (skipAt k i) = (Ctx.lookup Γ i).map (·.subst (wk k)) :=
  Ctx.lookup_ins E k Γ hk i

theorem resolve_wk (E : Entry) {k : Nat} {Γ : Ctx} (hk : k ≤ Γ.length) (i : Nat)
    (st : List Step) :
    resolve (Γ.ins E k) (skipAt k i) (Step.substList (wk k) st)
      = (resolve Γ i st).map (·.subst (wk k)) := by
  rw [← Step.renameList_eq_subst]
  exact resolve_ins E hk i st

theorem Tm.ref_wk (k i : Nat) (st : List Step) :
    (Tm.ref i st).subst (wk k) = .ref (skipAt k i) (Step.substList (wk k) st) := rfl

theorem skipAt_lt_length {E : Entry} {k : Nat} {Γ : Ctx} (hk : k ≤ Γ.length) {i : Nat}
    (hi : i < Γ.length) : skipAt k i < (Γ.ins E k).length := by
  rw [Ctx.length_ins E k Γ hk]
  simp only [skipAt]; split <;> omega

theorem Ctx.drop_extend (Γ : Ctx) (s : Segment) (k : Nat) :
    (Γ.extend s).drop (s.length + k) = Γ.drop k := by
  simp [Ctx.extend, List.drop_append]

/-! ## Levels -/

theorem Lvl.var_wk (k i : Nat) : (Lvl.var i).subst (wk k) = .var (skipAt k i) := rfl

theorem LvWF.wk (E : Entry) {k : Nat} {Γ : Ctx} (hk : k ≤ Γ.length) {l : Lvl}
    (h : LvWF Γ l) : LvWF (Γ.ins E k) (l.subst (wk k)) := by
  induction h with
  | var h =>
    apply LvWF.var
    rw [Ctx.lookup_ins_wk E hk, h]; rfl
  | zero => exact .zero
  | suc _ ih => exact .suc ih
  | max _ _ iha ihb => exact .max iha ihb

theorem LvLe.wk (E : Entry) {k : Nat} {Γ : Ctx} (hk : k ≤ Γ.length) {l m : Lvl}
    (h : LvLe Γ l m) : LvLe (Γ.ins E k) (l.subst (wk k)) (m.subst (wk k)) := by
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
  | hypLe h =>
    apply LvLe.hypLe (i := skipAt k _)
    rw [Ctx.lookup_ins_wk E hk, h]; rfl
  | hypLt h =>
    apply LvLe.hypLt (i := skipAt k _)
    rw [Ctx.lookup_ins_wk E hk, h]; rfl
  | hypEqL h =>
    apply LvLe.hypEqL (i := skipAt k _)
    rw [Ctx.lookup_ins_wk E hk, h]; rfl
  | hypEqR h =>
    apply LvLe.hypEqR (i := skipAt k _)
    rw [Ctx.lookup_ins_wk E hk, h]; rfl

theorem LvEq.wk (E : Entry) {k : Nat} {Γ : Ctx} (hk : k ≤ Γ.length) {l m : Lvl}
    (h : LvEq Γ l m) : LvEq (Γ.ins E k) (l.subst (wk k)) (m.subst (wk k)) :=
  ⟨LvLe.wk E hk h.1, LvLe.wk E hk h.2⟩

theorem Holds.wk (E : Entry) {k : Nat} {Γ : Ctx} (hk : k ≤ Γ.length) {c : Cstr}
    (h : Holds Γ c) : Holds (Γ.ins E k) (c.subst (wk k)) := by
  unfold Holds at h ⊢
  simp only [Cstr.subst]
  cases hr : c.rel <;> rw [hr] at h
  · exact LvLe.wk E hk h
  · exact LvLe.wk E hk h
  · exact LvEq.wk E hk h

theorem CstrWF.wk (E : Entry) {k : Nat} {Γ : Ctx} (hk : k ≤ Γ.length) {c : Cstr}
    (h : CstrWF Γ c) : CstrWF (Γ.ins E k) (c.subst (wk k)) :=
  ⟨LvWF.wk E hk h.1, LvWF.wk E hk h.2⟩

/-! ## Instantiation and shifts -/

theorem Tm.inst_subst (τ : Sb) (B a : Tm) :
    (B.inst a).subst τ = (B.subst τ.lift).inst (a.subst τ) := by
  have := Tm.subst_prepend_comm [.t a] 0 τ B
  simp only [Sb.liftN_zero, List.length_cons, List.length_nil, List.map_cons, List.map_nil,
    Sv.subst] at this
  exact this

theorem Tm.instL_subst (τ : Sb) (B : Tm) (l : Lvl) :
    (B.instL l).subst τ = (B.subst τ.lift).instL (l.subst τ) := by
  have := Tm.subst_prepend_comm [.l l] 0 τ B
  simp only [Sb.liftN_zero, List.length_cons, List.length_nil, List.map_cons, List.map_nil,
    Sv.subst] at this
  exact this

theorem Tm.unbind_subst (τ : Sb) (B : Tm) :
    (B.unbind).subst τ = (B.subst τ.lift).unbind := by
  have := Tm.subst_prepend_comm [.t (.U .zero)] 0 τ B
  simp only [Sb.liftN_zero, List.length_cons, List.length_nil, List.map_cons, List.map_nil,
    Sv.subst] at this
  exact this

theorem Tm.shift1_subst (τ : Sb) (t : Tm) : (t.shift 1).subst τ.lift = (t.subst τ).shift 1 :=
  Tm.shift_subst 1 τ t

theorem Lvl.shift1_subst (τ : Sb) (l : Lvl) : (l.shift 1).subst τ.lift = (l.subst τ).shift 1 :=
  Lvl.shift_subst 1 τ l

theorem teleSubst_inst (τ : Sb) (t : Tm) (Θ : List Tm) :
    teleSubst τ (teleSubst (Sb.prepend [.t t] 0) Θ)
      = teleSubst (Sb.prepend [.t (t.subst τ)] 0) (teleSubst τ.lift Θ) := by
  apply teleSubst_comm
  have := Sb.prepend_comm_fun [.t t] 0 τ
  simp only [Sb.liftN_zero, List.length_cons, List.length_nil, List.map_cons, List.map_nil,
    Sv.subst] at this
  exact this

theorem teleSubst_append : ∀ (σ : Sb) (A B : List Tm),
    teleSubst σ (A ++ B) = teleSubst σ A ++ teleSubst (Sb.liftN A.length σ) B
  | _, [], _ => rfl
  | σ, a :: A, B => by
    simp only [List.cons_append, teleSubst, List.length_cons]
    rw [teleSubst_append σ.lift A B, Sb.liftN_lift]

theorem teleSubst_getElem? : ∀ (σ : Sb) (Θ : List Tm) (j : Nat),
    (teleSubst σ Θ)[j]? = Θ[j]?.map (·.subst (Sb.liftN j σ))
  | _, [], _ => rfl
  | _, _ :: _, 0 => rfl
  | σ, _ :: Θ, j + 1 => by
    simp only [teleSubst, List.getElem?_cons_succ, teleSubst_getElem? σ.lift Θ j, Sb.liftN_lift]

/-- the type of a member of a segment, at the values of the earlier members -/
theorem Tm.subst_prepend_comm0 (vs : List Sv) (τ : Sb) (t : Tm) :
    (t.subst (Sb.prepend vs 0)).subst τ
      = (t.subst (Sb.liftN vs.length τ)).subst (Sb.prepend (vs.map (Sv.subst τ)) 0) := by
  have := Tm.subst_prepend_comm vs 0 τ t
  simp only [Sb.liftN_zero] at this
  exact this

theorem Cstr.subst_prepend_comm0 (vs : List Sv) (τ : Sb) (c : Cstr) :
    (c.subst (Sb.prepend vs 0)).subst τ
      = (c.subst (Sb.liftN vs.length τ)).subst (Sb.prepend (vs.map (Sv.subst τ)) 0) := by
  simp only [Cstr.subst, Lvl.subst_subst]
  have h := Sb.prepend_comm_fun vs 0 τ
  simp only [Sb.liftN_zero] at h
  rw [h]

theorem Sv.shift1_subst (τ : Sb) (x : Sv) :
    (x.rename (· + 1)).subst τ.lift = (x.subst τ).rename (· + 1) := by
  rw [Sv.rename_eq_subst, Sv.rename_eq_subst, Sv.subst_ren_subst, Sv.subst_subst_ren]
  congr 1
  funext i
  show (τ i).rename (· + 1) = _
  rw [Sv.rename_eq_subst]

theorem Lvl.shift2_subst (τ : Sb) (l : Lvl) :
    (l.shift 2).subst τ.lift.lift = (l.subst τ).shift 2 :=
  Lvl.shift_subst 2 τ l

theorem rawFieldTeleFrom_length (np : Nat) : ∀ (j : Nat) (fs : List Field),
    (rawFieldTeleFrom np j fs).length = fs.length
  | _, [] => rfl
  | j, _ :: fs => by simp [rawFieldTeleFrom, rawFieldTeleFrom_length np (j + 1) fs]

theorem conFieldTele_length (D : Tm) (P : List Tm) (c : Ctor) :
    (conFieldTele D P c).length = c.fields.length := by
  simp [conFieldTele, teleSubst_length, rawFieldTele, rawFieldTeleFrom_length]

theorem Arg.substList_map_tm (τ : Sb) (as : List Tm) :
    Arg.substList τ (as.map .tm) = (as.map (·.subst τ)).map .tm := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [Arg.substList, Arg.subst, ih]

theorem Fix.mem_substList {τ : Sb} {k : Nat} {v : Tm} :
    ∀ {fs : List Fix}, Fix.mk k v ∈ Fix.substList τ fs → ∃ v0, Fix.mk k v0 ∈ fs
  | [], h => by simp [Fix.substList] at h
  | .mk j w :: fs, h => by
    simp only [Fix.substList, Fix.subst, List.mem_cons, Fix.mk.injEq] at h
    rcases h with ⟨rfl, _⟩ | h
    · exact ⟨w, by simp⟩
    · obtain ⟨v0, hv⟩ := Fix.mem_substList h
      exact ⟨v0, List.mem_cons_of_mem _ hv⟩

theorem Fix.substList_length (τ : Sb) (fs : List Fix) : (Fix.substList τ fs).length = fs.length := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [Fix.substList, ih]

theorem Br.substList_length (τ : Sb) (bs : List Br) : (Br.substList τ bs).length = bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [Br.substList, ih]

theorem Br.substList_getElem? (τ : Sb) : ∀ (bs : List Br) (n : Nat),
    (Br.substList τ bs)[n]? = bs[n]?.map (Br.subst τ)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: bs, n + 1 => Br.substList_getElem? τ bs n

theorem hyps_append (A B : List Tm) : hyps (A ++ B) = hyps A ++ hyps B := by
  simp [hyps]

theorem hyps_length (A : List Tm) : (hyps A).length = A.length := by simp [hyps]

theorem Ctx.ins_extend_wk (E : Entry) (s : Segment) {k : Nat} {Γ : Ctx} (hk : k ≤ Γ.length) :
    (Γ.extend s).ins E (s.length + k) = (Γ.ins E k).extend (Entry.substList (wk k) s) :=
  Ctx.ins_extend E s hk

theorem Ctx.length_extend (Γ : Ctx) (s : Segment) : (Γ.extend s).length = s.length + Γ.length := by
  simp [Ctx.extend]

end Unit.Kernel
