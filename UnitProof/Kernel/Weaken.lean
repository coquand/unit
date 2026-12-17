module

public import UnitProof.Kernel.WeakenBase

/-!
# Weakening

UnitProof/Kernel/Weaken.lean -- every judgement survives inserting a valid
entry into its context, with its terms renamed to skip the new slot.

## Main results

* `Unit.Kernel.HasType.wk` and its companions for every judgement of the
  kernel: if `Γ ⊢ J` and the entry `E` is valid at depth `k` of `Γ`, then
  `Γ.ins E k ⊢ J[wk k]`.
-/

@[expose] public section

namespace Unit.Kernel

theorem drop_succ_cons (e : Entry) (Γ : Ctx) (k : Nat) : (e :: Γ).drop (k + 1) = Γ.drop k := rfl

theorem Ctx.ins_succ_hyp (E : Entry) (X : Tm) (Δ : Ctx) (n : Nat) :
    Ctx.ins E (n + 1) (.hyp X :: Δ) = .hyp (X.subst (wk n)) :: Ctx.ins E n Δ := by
  simp only [Ctx.ins, Entry.rename]; rfl

theorem Sb.liftN_congr {m n : Nat} (h : m = n) (σ : Sb) : Sb.liftN m σ = Sb.liftN n σ := by
  rw [h]

theorem Sb.liftN_succ (σ : Sb) (n : Nat) : Sb.liftN (n + 1) σ = (Sb.liftN n σ).lift := rfl

theorem recTeleFrom_length (D : Tm) (P : List Tm) (C : Tm) (n : Nat) :
    ∀ (r : Nat) (xs : List (Nat × List Tm × List Tm)), (recTeleFrom D P C n r xs).length = xs.length
  | _, [] => rfl
  | r, _ :: rest => by simp [recTeleFrom, recTeleFrom_length D P C n (r + 1) rest]

theorem Br.substList_getElem?_inv {σ : Sb} {bs : List Br} {n nb : Nat} {b' : Tm}
    (h : (Br.substList σ bs)[n]? = some (Br.mk nb b')) :
    ∃ b0, bs[n]? = some (Br.mk nb b0) ∧ b' = b0.subst (Sb.liftN nb σ) := by
  rw [Br.substList_getElem?] at h
  cases hb : bs[n]? with
  | none => simp [hb] at h
  | some br =>
    obtain ⟨nb0, b0⟩ := br
    simp only [hb, Option.map_some, Option.some.injEq, Br.subst, Br.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨b0, rfl, rfl⟩

theorem Ctor.map_getElem?_inv {τ : Sb} {cs : List Ctor} {n : Nat} {c' : Ctor}
    (h : (cs.map (·.subst τ))[n]? = some c') : ∃ c, cs[n]? = some c ∧ c' = c.subst τ := by
  rw [List.getElem?_map] at h
  cases hc : cs[n]? with
  | none => simp [hc] at h
  | some c =>
    simp only [hc, Option.map_some, Option.some.injEq] at h
    exact ⟨c, rfl, h.symm⟩

theorem Tm.con_subst (σ : Sb) (n : Nat) (as : List Tm) :
    (Tm.con n as).subst σ = .con n (as.map (·.subst σ)) := by
  rw [Tm.subst, Tm.substList_eq_map]

theorem recTele_length (D : Tm) (P : List Tm) (C : Tm) (c : Ctor) :
    (recTele D P C c).length = c.recFields.length := recTeleFrom_length D P C _ 0 _

theorem motiveCtx_length (Γ : Ctx) (D : Tm) (P ixT : List Tm) :
    (motiveCtx Γ D P ixT).length = ixT.length + Γ.length + 1 := by
  simp [motiveCtx, Ctx.length_extend, hyps]

theorem motiveCtx_drop (Γ : Ctx) (D : Tm) (P ixT : List Tm) (k : Nat) :
    (motiveCtx Γ D P ixT).drop (ixT.length + k + 1) = Γ.drop k := by
  have := Ctx.drop_extend Γ (hyps ixT) k
  simp only [hyps, List.length_map] at this
  simp only [motiveCtx, List.drop_succ_cons, hyps]
  exact this

theorem motiveCtx_wk (E : Entry) {Γ : Ctx} {k : Nat} (hk : k ≤ Γ.length) (D : Tm) (P ixT : List Tm) :
    (motiveCtx Γ D P ixT).ins E (ixT.length + k + 1)
      = motiveCtx (Γ.ins E k) (D.subst (wk k)) (P.map (·.subst (wk k))) (teleSubst (wk k) ixT) := by
  unfold motiveCtx
  rw [Ctx.ins_succ_hyp]
  have hl : (hyps ixT).length = ixT.length := List.length_map _
  have := Ctx.ins_extend_wk E (hyps ixT) hk
  rw [hl] at this
  rw [this, hyps_subst, ← wk_liftN, apps_subst, List.map_append, Tm.shift_subst,
    vars_subst _ (by omega), teleSubst_length]
  simp only [List.map_map, Function.comp_def, Tm.shift_subst]

theorem branchCtx_wk (E : Entry) {Γ : Ctx} {k : Nat} (hk : k ≤ Γ.length) (D : Tm) (P : List Tm)
    (C : Tm) (c : Ctor) (m : Nat) (hm : ∀ x ∈ c.recFields, x.2.2.length = m) :
    (Γ.extend (hyps (conFieldTele D P c ++ recTele D P C c))).ins E
        (c.fields.length + c.recFields.length + k)
      = (Γ.ins E k).extend (hyps (conFieldTele (D.subst (wk k)) (P.map (·.subst (wk k)))
            (c.subst (Sb.liftN (P.length + 1) (wk k)))
          ++ recTele (D.subst (wk k)) (P.map (·.subst (wk k))) (C.subst (Sb.liftN (m + 1) (wk k)))
            (c.subst (Sb.liftN (P.length + 1) (wk k))))) := by
  have hL : (hyps (conFieldTele D P c ++ recTele D P C c)).length
      = c.fields.length + c.recFields.length := by
    simp [hyps, conFieldTele_length, recTele_length]
  rw [← hL, Ctx.ins_extend_wk E _ hk, hyps_subst, teleSubst_append, conFieldTele_subst,
    conFieldTele_length, recTele_subst _ _ _ _ m c hm]

theorem branchCtx_length (Γ : Ctx) (D : Tm) (P : List Tm) (C : Tm) (c : Ctor) :
    (Γ.extend (hyps (conFieldTele D P c ++ recTele D P C c))).length
      = c.fields.length + c.recFields.length + Γ.length := by
  simp [Ctx.length_extend, hyps, conFieldTele_length, recTele_length]

theorem branchCtx_drop (Γ : Ctx) (D : Tm) (P : List Tm) (C : Tm) (c : Ctor) (k : Nat) :
    (Γ.extend (hyps (conFieldTele D P c ++ recTele D P C c))).drop
      (c.fields.length + c.recFields.length + k) = Γ.drop k := by
  have hL : (hyps (conFieldTele D P c ++ recTele D P C c)).length
      = c.fields.length + c.recFields.length := by
    simp [hyps, conFieldTele_length, recTele_length]
  rw [← hL, Ctx.drop_extend]

mutual
theorem IsType.wk (E : Entry) {Γ : Ctx} {A : Tm} : IsType Γ A → ∀ (k : Nat), k ≤ Γ.length →
    ValidContext (E :: Γ.drop k) → IsType (Γ.ins E k) (A.subst (wk k))
  | .collapse hv hl hle => fun k hk hE => .collapse (ValidContext.wk E hv hk hE) (LvWF.wk E hk hl) (LvLe.wk E hk hle)
  | .univ h => fun k hk hE => .univ (HasType.wk E h k hk hE)
  | .pi h1 h2 => fun k hk hE => by
    have ih2 := IsType.wk E h2 (k + 1) (by simp; omega) hE
    rw [← wk_lift] at ih2
    exact .pi (IsType.wk E h1 k hk hE) ih2
  | .sig h1 h2 => fun k hk hE => by
    have ih2 := IsType.wk E h2 (k + 1) (by simp; omega) hE
    rw [← wk_lift] at ih2
    exact .sig (IsType.wk E h1 k hk hE) ih2
  | .lpi h => fun k hk hE => by
    have ih := IsType.wk E h (k + 1) (by simp; omega) hE
    rw [← wk_lift] at ih
    exact .lpi ih
  | .cpi hc h => fun k hk hE => by
    have ih := IsType.wk E h (k + 1) (by simp; omega) hE
    rw [← wk_lift] at ih
    exact .cpi (CstrWF.wk E hk hc) ih
  | .letE h1 h2 => fun k hk hE => by
    have ih2 := IsType.wk E h2 (k + 1) (by simp; omega) hE
    rw [← wk_lift] at ih2
    exact .letE (HasType.wk E h1 k hk hE) ih2

theorem HasType.wk (E : Entry) {Γ : Ctx} {t A : Tm} : HasType Γ t A → ∀ (k : Nat),
    k ≤ Γ.length → ValidContext (E :: Γ.drop k) →
    HasType (Γ.ins E k) (t.subst (wk k)) (A.subst (wk k))
  | .ref h hr he => fun k hk hE => by
    refine .ref (RefOK.wk E h k hk hE) (by rw [resolve_wk E hk, hr]; rfl) ?_
    rw [Entry.typeOf_subst, he]; rfl
  | .collapse hv hl hle => fun k hk hE => .collapse (ValidContext.wk E hv hk hE) (LvWF.wk E hk hl) (LvLe.wk E hk hle)
  | .univ hv hl => fun k hk hE => .univ (ValidContext.wk E hv hk hE) (LvWF.wk E hk hl)
  | .pi h1 h2 => fun k hk hE => by
    have ih2 := HasType.wk E h2 (k + 1) (by simp; omega) hE
    rw [← wk_lift] at ih2
    simp only [Tm.subst, Lvl.shift1_subst] at ih2 ⊢
    exact .pi (HasType.wk E h1 k hk hE) ih2
  | .lam h1 h2 => fun k hk hE => by
    have ih2 := HasType.wk E h2 (k + 1) (by simp; omega) hE
    rw [← wk_lift] at ih2
    exact .lam (IsType.wk E h1 k hk hE) ih2
  | .app h1 h2 => fun k hk hE => by
    have ih1 := HasType.wk E h1 k hk hE
    rw [Tm.inst_subst]
    exact .app ih1 (HasType.wk E h2 k hk hE)
  | .sig h1 h2 => fun k hk hE => by
    have ih2 := HasType.wk E h2 (k + 1) (by simp; omega) hE
    rw [← wk_lift] at ih2
    simp only [Tm.subst, Lvl.shift1_subst] at ih2 ⊢
    exact .sig (HasType.wk E h1 k hk hE) ih2
  | .pair h1 h2 h3 => fun k hk hE => by
    have ih1 := IsType.wk E h1 (k + 1) (by simp; omega) hE
    rw [← wk_lift] at ih1
    have ih3 := HasType.wk E h3 k hk hE
    rw [Tm.inst_subst] at ih3
    exact .pair ih1 (HasType.wk E h2 k hk hE) ih3
  | .fst h => fun k hk hE => .fst (HasType.wk E h k hk hE)
  | .snd h => fun k hk hE => by
    have ih := HasType.wk E h k hk hE
    rw [Tm.inst_subst]
    exact .snd ih
  | .id h1 h2 h3 => fun k hk hE =>
    .id (HasType.wk E h1 k hk hE) (HasType.wk E h2 k hk hE) (HasType.wk E h3 k hk hE)
  | .refl h1 h2 => fun k hk hE => .refl (HasType.wk E h1 k hk hE) (HasType.wk E h2 k hk hE)
  | .J h1 h2 h3 h4 h5 h6 => fun k hk hE => by
    have ih3 := HasType.wk E h3 k hk hE
    have ih4 := HasType.wk E h4 k hk hE
    simp only [Tm.subst, Tm.shift1_subst, Lvl.shift2_subst, apps_subst, List.map,
      Sb.lift, Step.substList] at ih3 ih4 ⊢
    exact .J (HasType.wk E h1 k hk hE) (HasType.wk E h2 k hk hE) ih3 ih4
      (HasType.wk E h5 k hk hE) (HasType.wk E h6 k hk hE)
  | .llam h => fun k hk hE => by
    have ih := HasType.wk E h (k + 1) (by simp; omega) hE
    rw [← wk_lift] at ih
    exact .llam ih
  | .lapp h hl => fun k hk hE => by
    rw [Tm.instL_subst]
    exact .lapp (HasType.wk E h k hk hE) (LvWF.wk E hk hl)
  | .cpiIntro hc h => fun k hk hE => by
    have ih := HasType.wk E h (k + 1) (by simp; omega) hE
    rw [← wk_lift, Tm.shift1_subst] at ih
    exact .cpiIntro (CstrWF.wk E hk hc) ih
  | .cpiElim h hc => fun k hk hE => by
    rw [Tm.unbind_subst]
    exact .cpiElim (HasType.wk E h k hk hE) (Holds.wk E hk hc)
  | .letE h1 h2 => fun k hk hE => by
    have ih2 := HasType.wk E h2 (k + 1) (by simp; omega) hE
    rw [← wk_lift] at ih2
    rw [Tm.inst_subst]
    exact .letE (HasType.wk E h1 k hk hE) ih2
  | @HasType.con _ i st ps ix l cs n c P as h hr hc hP has => fun k hk hE => by
    have hPl := HasTypes.length hP
    have hal := HasTypes.length has
    rw [conFieldTele_length] at hal
    have ihP := HasTypes.wk E hP k hk hE
    have iha := HasTypes.wk E has k hk hE
    rw [conFieldTele_subst] at iha
    simp only [Tm.subst, Tm.substList_eq_map, apps_subst, List.map_append]
    have ht := conTarget_subst 0 (wk k) (.ref i st) P c as hal
    simp only [Sb.liftN_zero] at ht
    rw [ht, hPl]
    rw [hPl] at iha
    refine .con (RefOK.wk E h k hk hE) (by rw [resolve_wk E hk, hr]; rfl) ?_ ihP iha
    simp [hc]
  | .cumul h hle hm => fun k hk hE =>
    .cumul (HasType.wk E h k hk hE) (LvLe.wk E hk hle) (LvWF.wk E hk hm)
  | .conv h1 h2 => fun k hk hE => .conv (HasType.wk E h1 k hk hE) (TyEq.wk E h2 k hk hE)
  | .proj h hr hs he => fun k hk hE => by
    rw [memberTy_subst]
    exact .proj (HasType.wk E h k hk hE) (by rw [resolve_wk E hk, hr]; rfl)
      (by rw [substList_getElem?, hs]; rfl) (by rw [Entry.typeOf_subst, he]; rfl)
  | .fixVal (fs' := fs') (s := s) h hT hr hsub hd => fun k hk hE => by
    refine .fixVal (HasType.wk E h k hk hE) (HasType.wk E hT k hk hE)
      (by rw [resolve_wk E hk, hr]; rfl) ?_ ?_
    · intro j hj
      rw [fixedAt_subst] at hj ⊢
      simpa using hsub j (by simpa using hj)
    · intro j A' v' hA hv
      rw [substList_getElem?] at hA
      rw [fixedAt_subst] at hv
      cases hsj : s[j]? with
      | none => simp [hsj] at hA
      | some e =>
        cases hfj : fixedAt fs' j with
        | none => simp [hfj] at hv
        | some v0 =>
          cases e with
          | hyp A0 =>
            simp only [hsj, hfj, Option.map_some, Option.some.injEq, Entry.subst, Entry.hyp.injEq] at hA hv
            subst hA hv
            have := DefEq.wk E (hd j A0 v0 hsj hfj) k hk hE
            rw [memberTy_subst] at this
            exact this
          | _ => simp [hsj, Entry.subst] at hA
  | .recT h hr hfs hl hrf => fun k hk hE => by
    refine .recT (RefOK.wk E h k hk hE) (by rw [resolve_wk E hk, hr]; rfl) ?_ (LvWF.wk E hk hl) ?_
    · intro j v hv
      obtain ⟨v0, hv0⟩ := Fix.mem_substList hv
      rw [hypPositions_subst]
      exact hfs j v0 hv0
    · have := RecForm.wk E hrf k (by simpa using hk) (by simpa using hE)
      simpa [Sb.liftN_zero] using this
  | .new h hr hsa => fun k hk hE => by
    have := SegArgs.wk E hsa k hk hE
    simp only [List.map_nil, List.length_nil, Sb.liftN_zero, Arg.substList_map_tm] at this
    simp only [Tm.subst, Tm.substList_eq_map] at this ⊢
    exact .new (HasType.wk E h k hk hE) (by rw [resolve_wk E hk, hr]; rfl) this
  | .split (i := i) (st := st) (ps := ps) (ix := ix) (cs := cs) (P := P) (C := C) (bs := bs)
      h hr hP hC hlen hnb hb => fun k hk hE => by
    have hsh := RefOK.data_shape h hr
    have hPl := HasTypes.length hP
    have hIL : (ixInst P ix).length = ix.length := teleSubst_length _ _
    have hC' := IsType.wk E hC ((ixInst P ix).length + k + 1)
      (by rw [motiveCtx_length]; omega) (by rw [motiveCtx_drop]; exact hE)
    have hwC : wk ((ixInst P ix).length + k + 1) = Sb.liftN (ix.length + 1) (wk k) := by
      rw [wk_liftN, hIL]; congr 1; omega
    rw [motiveCtx_wk E hk, hwC, ixInst_subst, hPl] at hC'
    rw [splitTy_subst, ixInst_subst, hPl, hIL]
    refine .split (RefOK.wk E h k hk hE) (by rw [resolve_wk E hk, hr]; rfl) (HasTypes.wk E hP k hk hE)
      hC' (by rw [Br.substList_length, List.length_map, hlen]) ?_ ?_
    · intro n c' nb b' hc' hb'
      rw [List.getElem?_map] at hc'
      rw [Br.substList_getElem?] at hb'
      cases hcn : cs[n]? with
      | none => simp [hcn] at hc'
      | some c =>
        cases hbn : bs[n]? with
        | none => simp [hbn] at hb'
        | some br =>
          obtain ⟨nb0, b0⟩ := br
          simp only [hcn, hbn, Option.map_some, Option.some.injEq, Br.subst, Br.mk.injEq] at hc' hb'
          obtain ⟨rfl, rfl⟩ := hb'
          subst hc'
          rw [fieldsSubst_length', Ctor.recFields_length_subst]
          exact hnb n c nb0 b0 hcn hbn
    · intro n c' nb b' hc' hb'
      rw [List.getElem?_map] at hc'
      rw [Br.substList_getElem?] at hb'
      cases hcn : cs[n]? with
      | none => simp [hcn] at hc'
      | some c =>
        cases hbn : bs[n]? with
        | none => simp [hbn] at hb'
        | some br =>
          obtain ⟨nb0, b0⟩ := br
          simp only [hcn, hbn, Option.map_some, Option.some.injEq, Br.subst, Br.mk.injEq] at hc' hb'
          obtain ⟨rfl, rfl⟩ := hb'
          subst hc'
          have hcm : c ∈ cs := List.mem_of_getElem? hcn
          have hbt := HasType.wk E (hb n c nb0 b0 hcn hbn) (c.fields.length + c.recFields.length + k)
            (by rw [branchCtx_length]; omega) (by rw [branchCtx_drop]; exact hE)
          rw [branchCtx_wk E hk _ _ _ c ix.length (hsh c hcm).2, ← wk_liftN,
            branchTy_subst _ _ _ _ _ c (hsh c hcm).1, hPl] at hbt
          rw [hnb n c nb0 b0 hcn hbn]
          exact hbt

theorem TyEq.wk (E : Entry) {Γ : Ctx} {A B : Tm} : TyEq Γ A B → ∀ (k : Nat),
    k ≤ Γ.length → ValidContext (E :: Γ.drop k) →
    TyEq (Γ.ins E k) (A.subst (wk k)) (B.subst (wk k))
  | .collapse hv hl hle => fun k hk hE => .collapse (ValidContext.wk E hv hk hE) (LvWF.wk E hk hl) (LvLe.wk E hk hle)
  | .univ h => fun k hk hE => .univ (DefEq.wk E h k hk hE)
  | .refl h => fun k hk hE => .refl (IsType.wk E h k hk hE)
  | .symm h => fun k hk hE => .symm (TyEq.wk E h k hk hE)
  | .trans h1 h2 => fun k hk hE => .trans (TyEq.wk E h1 k hk hE) (TyEq.wk E h2 k hk hE)
  | .pi h1 h2 => fun k hk hE => by
    have ih2 := TyEq.wk E h2 (k + 1) (by simp; omega) hE
    rw [← wk_lift] at ih2
    exact .pi (TyEq.wk E h1 k hk hE) ih2
  | .sig h1 h2 => fun k hk hE => by
    have ih2 := TyEq.wk E h2 (k + 1) (by simp; omega) hE
    rw [← wk_lift] at ih2
    exact .sig (TyEq.wk E h1 k hk hE) ih2
  | .lpi h => fun k hk hE => by
    have ih := TyEq.wk E h (k + 1) (by simp; omega) hE
    rw [← wk_lift] at ih
    exact .lpi ih
  | .cpi hc h => fun k hk hE => by
    have ih := TyEq.wk E h (k + 1) (by simp; omega) hE
    rw [← wk_lift] at ih
    exact .cpi (CstrWF.wk E hk hc) ih
  | .zeta h1 h2 => fun k hk hE => by
    have ih2 := IsType.wk E h2 (k + 1) (by simp; omega) hE
    rw [← wk_lift] at ih2
    rw [Tm.inst_subst]
    exact .zeta (HasType.wk E h1 k hk hE) ih2

theorem DefEq.wk (E : Entry) {Γ : Ctx} {a b A : Tm} : DefEq Γ a b A → ∀ (k : Nat),
    k ≤ Γ.length → ValidContext (E :: Γ.drop k) →
    DefEq (Γ.ins E k) (a.subst (wk k)) (b.subst (wk k)) (A.subst (wk k))
  | .refl h => fun k hk hE => .refl (HasType.wk E h k hk hE)
  | .symm h => fun k hk hE => .symm (DefEq.wk E h k hk hE)
  | .trans h1 h2 => fun k hk hE => .trans (DefEq.wk E h1 k hk hE) (DefEq.wk E h2 k hk hE)
  | .conv h1 h2 => fun k hk hE => .conv (DefEq.wk E h1 k hk hE) (TyEq.wk E h2 k hk hE)
  | .cumul h hle hm => fun k hk hE =>
    .cumul (DefEq.wk E h k hk hE) (LvLe.wk E hk hle) (LvWF.wk E hk hm)
  | .collapse hv hl hle => fun k hk hE => .collapse (ValidContext.wk E hv hk hE) (LvWF.wk E hk hl) (LvLe.wk E hk hle)
  | .univ hv hl hm heq => fun k hk hE =>
    .univ (ValidContext.wk E hv hk hE) (LvWF.wk E hk hl) (LvWF.wk E hk hm) (LvEq.wk E hk heq)
  | .pi h1 h2 => fun k hk hE => by
    have ih2 := DefEq.wk E h2 (k + 1) (by simp; omega) hE
    rw [← wk_lift] at ih2
    simp only [Tm.subst, Lvl.shift1_subst] at ih2 ⊢
    exact .pi (DefEq.wk E h1 k hk hE) ih2
  | .lam h1 h2 => fun k hk hE => by
    have ih2 := DefEq.wk E h2 (k + 1) (by simp; omega) hE
    rw [← wk_lift] at ih2
    exact .lam (IsType.wk E h1 k hk hE) ih2
  | .app h1 h2 => fun k hk hE => by
    rw [Tm.inst_subst]
    exact .app (DefEq.wk E h1 k hk hE) (DefEq.wk E h2 k hk hE)
  | .sig h1 h2 => fun k hk hE => by
    have ih2 := DefEq.wk E h2 (k + 1) (by simp; omega) hE
    rw [← wk_lift] at ih2
    simp only [Tm.subst, Lvl.shift1_subst] at ih2 ⊢
    exact .sig (DefEq.wk E h1 k hk hE) ih2
  | .pair h1 h2 h3 => fun k hk hE => by
    have ih1 := IsType.wk E h1 (k + 1) (by simp; omega) hE
    rw [← wk_lift] at ih1
    have ih3 := DefEq.wk E h3 k hk hE
    rw [Tm.inst_subst] at ih3
    exact .pair ih1 (DefEq.wk E h2 k hk hE) ih3
  | .fst h => fun k hk hE => .fst (DefEq.wk E h k hk hE)
  | .snd h => fun k hk hE => by
    rw [Tm.inst_subst]
    exact .snd (DefEq.wk E h k hk hE)
  | .id h1 h2 h3 => fun k hk hE =>
    .id (DefEq.wk E h1 k hk hE) (DefEq.wk E h2 k hk hE) (DefEq.wk E h3 k hk hE)
  | .refl' h1 h2 => fun k hk hE => .refl' (HasType.wk E h1 k hk hE) (DefEq.wk E h2 k hk hE)
  | .J h1 h2 h3 h4 h5 h6 => fun k hk hE => by
    have ih3 := DefEq.wk E h3 k hk hE
    have ih4 := DefEq.wk E h4 k hk hE
    simp only [Tm.subst, Tm.shift1_subst, Lvl.shift2_subst, apps_subst, List.map,
      Sb.lift, Step.substList] at ih3 ih4 ⊢
    exact .J (DefEq.wk E h1 k hk hE) (DefEq.wk E h2 k hk hE) ih3 ih4
      (DefEq.wk E h5 k hk hE) (DefEq.wk E h6 k hk hE)
  | .llam h => fun k hk hE => by
    have ih := DefEq.wk E h (k + 1) (by simp; omega) hE
    rw [← wk_lift] at ih
    exact .llam ih
  | .lapp h hl hl' heq => fun k hk hE => by
    rw [Tm.instL_subst]
    exact .lapp (DefEq.wk E h k hk hE) (LvWF.wk E hk hl) (LvWF.wk E hk hl') (LvEq.wk E hk heq)
  | .cpiIntro hc h => fun k hk hE => by
    have ih := DefEq.wk E h (k + 1) (by simp; omega) hE
    rw [← wk_lift, Tm.shift1_subst, Tm.shift1_subst] at ih
    exact .cpiIntro (CstrWF.wk E hk hc) ih
  | .cpiElim h hc => fun k hk hE => by
    rw [Tm.unbind_subst]
    exact .cpiElim (DefEq.wk E h k hk hE) (Holds.wk E hk hc)
  | .refArgs (i := i) (st := st) (as := as) (k := k0) (rest := rest) h1 h2 hr hsa hre he =>
    fun k hk hE => by
    have r1 := RefOK.wk E h1 k hk hE
    have r2 := RefOK.wk E h2 k hk hE
    have hsa' := SegArgsEq.wk E hsa k hk hE
    have hre' := resolve_wk E hk i (st ++ Step.mk as k0 :: rest)
    rw [hre] at hre'
    simp only [List.map_nil, List.length_nil, Sb.liftN_zero, Tm.ref_wk, Step.substList_append,
      Step.substList, Step.subst, Option.map_some] at hsa' r1 r2 hre' ⊢
    exact .refArgs r1 r2 (by rw [resolve_wk E hk, hr]; rfl) hsa' hre'
      (by rw [Entry.typeOf_subst, he]; rfl)
  | .con (i := i) (st := st) (c := c) (P := P) (as := as) (as' := as') h hr hc hP has hd =>
    fun k hk hE => by
    have hPl := HasTypes.length hP
    have hal := HasTypes.length has
    rw [conFieldTele_length] at hal
    have ihP := HasTypes.wk E hP k hk hE
    have iha := HasTypes.wk E has k hk hE
    have ihd := DefEqs.wk E hd k hk hE
    rw [conFieldTele_subst] at iha ihd
    simp only [Tm.subst, Tm.substList_eq_map, apps_subst, List.map_append]
    have ht := conTarget_subst 0 (wk k) (.ref i st) P c as hal
    simp only [Sb.liftN_zero] at ht
    rw [ht, hPl]
    rw [hPl] at iha ihd
    refine .con (RefOK.wk E h k hk hE) (by rw [resolve_wk E hk, hr]; rfl) ?_ ihP iha ihd
    simp [hc]
  | .recT h1 h2 hf => fun k hk hE =>
    .recT (HasType.wk E h1 k hk hE) (HasType.wk E h2 k hk hE) (FixEq.wk E hf k hk hE)
  | .new h1 h2 hr hsa => fun k hk hE => by
    have := SegArgsEq.wk E hsa k hk hE
    simp only [List.map_nil, List.length_nil, Sb.liftN_zero, Arg.substList_map_tm] at this
    have g1 := HasType.wk E h1 k hk hE
    have g2 := HasType.wk E h2 k hk hE
    simp only [Tm.subst, Tm.substList_eq_map] at this g1 g2 ⊢
    exact .new g1 g2 (by rw [resolve_wk E hk, hr]; rfl) this
  | .proj h hr hs he => fun k hk hE => by
    rw [memberTy_subst]
    exact .proj (DefEq.wk E h k hk hE) (by rw [resolve_wk E hk, hr]; rfl)
      (by rw [substList_getElem?, hs]; rfl) (by rw [Entry.typeOf_subst, he]; rfl)
  | .beta h1 h2 h3 => fun k hk hE => by
    have ih2 := HasType.wk E h2 (k + 1) (by simp; omega) hE
    rw [← wk_lift] at ih2
    rw [Tm.inst_subst, Tm.inst_subst]
    exact .beta (IsType.wk E h1 k hk hE) ih2 (HasType.wk E h3 k hk hE)
  | .eta (f := f) h => fun k hk hE => by
    have e : (Tm.lam (.app (Tm.shift 1 f) (.var 0))).subst (wk k)
        = .lam (.app (Tm.shift 1 (f.subst (wk k))) (.var 0)) := by
      show Tm.lam (.app ((Tm.shift 1 f).subst (wk k).lift) ((Tm.var 0).subst (wk k).lift)) = _
      rw [Tm.shift1_subst]; rfl
    rw [e]
    exact .eta (HasType.wk E h k hk hE)
  | .fstBeta h => fun k hk hE => .fstBeta (HasType.wk E h k hk hE)
  | .sndBeta h => fun k hk hE => by
    rw [Tm.inst_subst]
    exact .sndBeta (HasType.wk E h k hk hE)
  | .pairEta h => fun k hk hE => .pairEta (HasType.wk E h k hk hE)
  | .jBeta h => fun k hk hE => .jBeta (HasType.wk E h k hk hE)
  | .lbeta h hl => fun k hk hE => by
    have ih := HasType.wk E h (k + 1) (by simp; omega) hE
    rw [← wk_lift] at ih
    rw [Tm.instL_subst, Tm.instL_subst]
    exact .lbeta ih (LvWF.wk E hk hl)
  | .leta (t := t) h => fun k hk hE => by
    have e : (Tm.llam (.lapp (Tm.shift 1 t) (.var 0))).subst (wk k)
        = .llam (.lapp (Tm.shift 1 (t.subst (wk k))) (.var 0)) := by
      show Tm.llam (.lapp ((Tm.shift 1 t).subst (wk k).lift) ((Lvl.var 0).subst (wk k).lift)) = _
      rw [Tm.shift1_subst]; rfl
    rw [e]
    exact .leta (HasType.wk E h k hk hE)
  | .delta h hr => fun k hk hE =>
    .delta (RefOK.wk E h k hk hE) (by rw [resolve_wk E hk, hr]; rfl)
  | .zeta h1 h2 => fun k hk hE => by
    have ih2 := HasType.wk E h2 (k + 1) (by simp; omega) hE
    rw [← wk_lift] at ih2
    rw [Tm.inst_subst, Tm.inst_subst]
    exact .zeta (HasType.wk E h1 k hk hE) ih2
  | .projNew h hr hs hn ha => fun k hk hE => by
    rw [memberTy_subst]
    exact .projNew (HasType.wk E h k hk hE) (by rw [resolve_wk E hk, hr]; rfl)
      (by rw [substList_getElem?, hs]; rfl) (by rw [hypPositions_subst]; exact hn)
      (by rw [Tm.substList_eq_map, List.getElem?_map, ha]; rfl)
  | .projDefn h hr hs => fun k hk hE => by
    rw [memberTy_subst, memberTy_subst]
    exact .projDefn (HasType.wk E h k hk hE) (by rw [resolve_wk E hk, hr]; rfl)
      (by rw [substList_getElem?, hs]; rfl)
  | .projFix h hr hs hf => fun k hk hE => by
    rw [memberTy_subst]
    exact .projFix (HasType.wk E h k hk hE) (by rw [resolve_wk E hk, hr]; rfl)
      (by rw [substList_getElem?, hs]; rfl) (by rw [fixedAt_subst, hf]; rfl)
  | .recEta (a := a) (i := i) (st := st) (s := s) h hr => fun k hk hE => by
    have e : (Tm.new (.ref i st) ((hypPositions s).map (.proj a))).subst (wk k)
        = .new ((Tm.ref i st).subst (wk k))
            ((hypPositions (Entry.substList (wk k) s)).map (.proj (a.subst (wk k)))) := by
      show Tm.new _ (Tm.substList (wk k) _) = _
      rw [Tm.substList_eq_map, List.map_map, hypPositions_subst]; rfl
    rw [e]
    exact .recEta (HasType.wk E h k hk hE) (by rw [resolve_wk E hk, hr]; rfl)
  | .split (ix := ix) (cs := cs) (P := P) (C := C) (bs := bs) (bs' := bs')
      h1 h2 hr hP hnb hnb' hb => fun k hk hE => by
    have hsh := h1.valid.data_shape hr
    have hPl := HasTypes.length hP
    have hIL : (ixInst P ix).length = ix.length := teleSubst_length _ _
    have g1 := HasType.wk E h1 k hk hE
    have g2 := HasType.wk E h2 k hk hE
    rw [splitTy_subst, ixInst_subst, hPl, hIL] at g1 g2
    rw [splitTy_subst, ixInst_subst, hPl, hIL]
    refine .split g1 g2 (by rw [resolve_wk E hk, hr]; rfl) (HasTypes.wk E hP k hk hE) ?_ ?_ ?_
    · intro n c' nb b' hc' hb'
      obtain ⟨c, hcn, rfl⟩ := Ctor.map_getElem?_inv hc'
      obtain ⟨b0, hbn, rfl⟩ := Br.substList_getElem?_inv hb'
      rw [fieldsSubst_length', Ctor.recFields_length_subst]
      exact hnb n c nb b0 hcn hbn
    · intro n c' nb b' hc' hb'
      obtain ⟨c, hcn, rfl⟩ := Ctor.map_getElem?_inv hc'
      obtain ⟨b0, hbn, rfl⟩ := Br.substList_getElem?_inv hb'
      rw [fieldsSubst_length', Ctor.recFields_length_subst]
      exact hnb' n c nb b0 hcn hbn
    · intro n c' nb b' nb' b'' hc' hb' hb''
      obtain ⟨c, hcn, rfl⟩ := Ctor.map_getElem?_inv hc'
      obtain ⟨b0, hbn, rfl⟩ := Br.substList_getElem?_inv hb'
      obtain ⟨b1, hbn', rfl⟩ := Br.substList_getElem?_inv hb''
      have hcm : c ∈ cs := List.mem_of_getElem? hcn
      have hbt := DefEq.wk E (hb n c nb b0 nb' b1 hcn hbn hbn')
        (c.fields.length + c.recFields.length + k)
        (by rw [branchCtx_length]; omega) (by rw [branchCtx_drop]; exact hE)
      rw [branchCtx_wk E hk _ _ _ c ix.length (hsh c hcm).2, ← wk_liftN,
        branchTy_subst _ _ _ _ _ c (hsh c hcm).1, hPl] at hbt
      rw [hnb n c nb b0 hcn hbn, hnb' n c nb' b1 hcn hbn']
      exact hbt
  | .splitBeta (ps := ps) (ix := ix) (cs := cs) (P := P) (C := C) (bs := bs) (c := c) (n := n) (nb := nb)
      (b := b) (as := as) (ixs := ixs) (i := i) (st := st)
      h1 hr hP hc hb hcon hixs hnb has => fun k hk hE => by
    have hPl := HasTypes.length hP
    have hIL : (ixInst P ix).length = ix.length := teleSubst_length _ _
    have g1 := HasType.wk E h1 k hk hE
    rw [splitTy_subst, ixInst_subst, hPl, hIL] at g1
    have gc := HasType.wk E hcon k hk hE
    rw [Tm.con_subst, apps_subst, List.map_append] at gc
    have hj : ∀ x ∈ c.recFields, x.1 ≤ as.length := fun x hx => by
      have := Ctor.recFields_lt c x hx; omega
    have hrv := recVals_subst (wk k) (.ref i st) P c (.split bs) as hj
    rw [hPl] at hrv
    have hvl : ((as ++ recVals (.ref i st) P c (.split bs) as).map Sv.t).length = nb := by
      simp [recVals, has, hnb]
    have hm := motiveAt_subst 0 (wk k) C ixs (.con n as)
    simp only [Sb.liftN_zero] at hm
    rw [apps_subst, List.map_append, List.map_cons, List.map_nil, Tm.con_subst,
      Tm.subst_prepend_comm0, hvl, hm, Tm.con_subst, hixs]
    have hvs : ((as ++ recVals (.ref i st) P c (.split bs) as).map Sv.t).map (Sv.subst (wk k))
        = ((as.map (·.subst (wk k))) ++ recVals ((Tm.ref i st).subst (wk k))
            (P.map (·.subst (wk k))) (c.subst (Sb.liftN (ps.length + 1) (wk k)))
            ((Tm.split bs).subst (wk k)) (as.map (·.subst (wk k)))).map Sv.t := by
      rw [← hrv, ← List.map_append, List.map_map, List.map_map]; rfl
    rw [hvs]
    refine .splitBeta g1 (by rw [resolve_wk E hk, hr]; rfl) (HasTypes.wk E hP k hk hE)
      (by rw [List.getElem?_map, hc]; rfl) (by rw [Br.substList_getElem?, hb]; rfl) gc
      (by rw [List.length_map, teleSubst_length, hixs])
      (by rw [fieldsSubst_length', Ctor.recFields_length_subst]; exact hnb)
      (by rw [List.length_map, fieldsSubst_length', has])

theorem HasTypes.wk (E : Entry) {Γ : Ctx} {ts Θ : List Tm} : HasTypes Γ ts Θ → ∀ (k : Nat),
    k ≤ Γ.length → ValidContext (E :: Γ.drop k) →
    HasTypes (Γ.ins E k) (ts.map (·.subst (wk k))) (teleSubst (wk k) Θ)
  | .nil => fun _ _ _ => .nil
  | .cons h1 h2 => fun k hk hE => by
    have ih2 := HasTypes.wk E h2 k hk hE
    rw [teleSubst_inst] at ih2
    exact .cons (HasType.wk E h1 k hk hE) ih2

theorem DefEqs.wk (E : Entry) {Γ : Ctx} {ts ts' Θ : List Tm} : DefEqs Γ ts ts' Θ →
    ∀ (k : Nat), k ≤ Γ.length → ValidContext (E :: Γ.drop k) →
    DefEqs (Γ.ins E k) (ts.map (·.subst (wk k))) (ts'.map (·.subst (wk k))) (teleSubst (wk k) Θ)
  | .nil => fun _ _ _ => .nil
  | .cons h1 h2 => fun k hk hE => by
    have ih2 := DefEqs.wk E h2 k hk hE
    rw [teleSubst_inst] at ih2
    exact .cons (DefEq.wk E h1 k hk hE) ih2

theorem TeleSmall.wk (E : Entry) {Γ : Ctx} {Δ : List Tm} {l : Lvl} : TeleSmall Γ Δ l →
    ∀ (k : Nat), k ≤ Γ.length → ValidContext (E :: Γ.drop k) →
    TeleSmall (Γ.ins E k) (teleSubst (wk k) Δ) (l.subst (wk k))
  | .nil => fun _ _ _ => .nil
  | .cons h1 h2 => fun k hk hE => by
    have ih2 := TeleSmall.wk E h2 (k + 1) (by simp; omega) hE
    rw [← wk_lift, Lvl.shift1_subst] at ih2
    exact .cons (HasType.wk E h1 k hk hE) ih2

theorem FixEq.wk (E : Entry) {Γ : Ctx} {fs fs' : List Fix} : FixEq Γ fs fs' →
    ∀ (k : Nat), k ≤ Γ.length → ValidContext (E :: Γ.drop k) →
    FixEq (Γ.ins E k) (Fix.substList (wk k) fs) (Fix.substList (wk k) fs')
  | .nil => fun _ _ _ => .nil
  | .cons h1 h2 => fun k hk hE => .cons (DefEq.wk E h1 k hk hE) (FixEq.wk E h2 k hk hE)

theorem SegArgs.wk (E : Entry) {Γ : Ctx} {self : Nat → Tm} {fs : List Fix} {acc : List Sv}
    {s : Segment} {as : List Arg} : SegArgs Γ self fs acc s as →
    ∀ (k : Nat), k ≤ Γ.length → ValidContext (E :: Γ.drop k) →
    SegArgs (Γ.ins E k) (fun j => (self j).subst (wk k)) (Fix.substList (wk k) fs)
      (acc.map (Sv.subst (wk k))) (Entry.substList (Sb.liftN acc.length (wk k)) s)
      (Arg.substList (wk k) as)
  | .nil => fun _ _ _ => .nil
  | @SegArgs.hyp _ a acc A fs self s as h1 h2 h3 => fun k hk hE => by
    have ih3 := SegArgs.wk E h3 k hk hE
    simp only [List.map_append, List.length_append, List.length_cons, List.length_nil,
      List.map_cons, List.map_nil, Sv.subst] at ih3
    have hA := Tm.subst_prepend_comm0 acc (wk k) A
    refine .hyp (by have := HasType.wk E h1 k hk hE; rw [hA] at this; simpa using this) ?_ ?_
    · intro v hv
      rw [List.length_map, fixedAt_subst] at hv
      cases hf : fixedAt fs acc.length with
      | none => simp [hf] at hv
      | some v0 =>
        simp only [hf, Option.map_some, Option.some.injEq] at hv
        subst hv
        have := DefEq.wk E (h2 v0 hf) k hk hE
        rw [hA] at this
        simpa using this
    · simpa [Sb.liftN_succ] using ih3
  | .lvl hl h => fun k hk hE => by
    have ih := SegArgs.wk E h k hk hE
    simp only [List.map_append, List.length_append, List.length_cons, List.length_nil,
      List.map_cons, List.map_nil, Sv.subst] at ih
    exact .lvl (LvWF.wk E hk hl) (by simpa [Sb.liftN_succ] using ih)
  | @SegArgs.cstr _ acc c fs self s as hc h => fun k hk hE => by
    have ih := SegArgs.wk E h k hk hE
    simp only [List.map_append, List.length_append, List.length_cons, List.length_nil,
      List.map_cons, List.map_nil, Sv.subst] at ih
    have hh := Holds.wk E hk hc
    rw [Cstr.subst_prepend_comm0] at hh
    exact .cstr (by simpa using hh) (by simpa [Sb.liftN_succ, Tm.subst, Lvl.subst] using ih)
  | .defn (acc := acc) (t := t) h => fun k hk hE => by
    have ih := SegArgs.wk E h k hk hE
    simp only [List.map_append, List.length_append, List.length_cons, List.length_nil,
      List.map_cons, List.map_nil, Sv.subst] at ih
    rw [Tm.subst_prepend_comm0 acc (wk k) t] at ih
    exact .defn (by simpa [Sb.liftN_succ] using ih)
  | .decl hd h => fun k hk hE => by
    have ih := SegArgs.wk E h k hk hE
    simp only [List.map_append, List.length_append, List.length_cons, List.length_nil,
      List.map_cons, List.map_nil, Sv.subst] at ih
    exact .decl (by rw [Entry.isOpaque_subst]; exact hd) (by simpa [Sb.liftN_succ] using ih)

theorem SegArgsEq.wk (E : Entry) {Γ : Ctx} {self : Nat → Tm} {acc : List Sv}
    {s : Segment} {as as' : List Arg} : SegArgsEq Γ self acc s as as' →
    ∀ (k : Nat), k ≤ Γ.length → ValidContext (E :: Γ.drop k) →
    SegArgsEq (Γ.ins E k) (fun j => (self j).subst (wk k))
      (acc.map (Sv.subst (wk k))) (Entry.substList (Sb.liftN acc.length (wk k)) s)
      (Arg.substList (wk k) as) (Arg.substList (wk k) as')
  | .nil => fun _ _ _ => .nil
  | @SegArgsEq.hyp _ a a' acc A self s as as' h1 h3 => fun k hk hE => by
    have ih3 := SegArgsEq.wk E h3 k hk hE
    simp only [List.map_append, List.length_append, List.length_cons, List.length_nil,
      List.map_cons, List.map_nil, Sv.subst] at ih3
    have hA := Tm.subst_prepend_comm0 acc (wk k) A
    exact .hyp (by have := DefEq.wk E h1 k hk hE; rw [hA] at this; simpa using this)
      (by simpa [Sb.liftN_succ] using ih3)
  | .lvl hl hl' heq h => fun k hk hE => by
    have ih := SegArgsEq.wk E h k hk hE
    simp only [List.map_append, List.length_append, List.length_cons, List.length_nil,
      List.map_cons, List.map_nil, Sv.subst] at ih
    exact .lvl (LvWF.wk E hk hl) (LvWF.wk E hk hl') (LvEq.wk E hk heq)
      (by simpa [Sb.liftN_succ] using ih)
  | .cstr h => fun k hk hE => by
    have ih := SegArgsEq.wk E h k hk hE
    simp only [List.map_append, List.length_append, List.length_cons, List.length_nil,
      List.map_cons, List.map_nil, Sv.subst] at ih
    exact .cstr (by simpa [Sb.liftN_succ, Tm.subst, Lvl.subst] using ih)
  | .defn (acc := acc) (t := t) h => fun k hk hE => by
    have ih := SegArgsEq.wk E h k hk hE
    simp only [List.map_append, List.length_append, List.length_cons, List.length_nil,
      List.map_cons, List.map_nil, Sv.subst] at ih
    rw [Tm.subst_prepend_comm0 acc (wk k) t] at ih
    exact .defn (by simpa [Sb.liftN_succ] using ih)
  | .decl hd h => fun k hk hE => by
    have ih := SegArgsEq.wk E h k hk hE
    simp only [List.map_append, List.length_append, List.length_cons, List.length_nil,
      List.map_cons, List.map_nil, Sv.subst] at ih
    exact .decl (by rw [Entry.isOpaque_subst]; exact hd) (by simpa [Sb.liftN_succ] using ih)

theorem RecForm.wk (E : Entry) {Δ : Ctx} {f : Nat} {acc : List Sv} {s : Segment}
    {fs : List Fix} {l : Lvl} : RecForm Δ f acc s fs l →
    ∀ (k : Nat), f + k ≤ Δ.length → ValidContext (E :: Δ.drop (f + k)) →
    RecForm (Δ.ins E (f + k)) f (acc.map (Sv.subst (Sb.liftN f (wk k))))
      (Entry.substList (Sb.liftN acc.length (wk k)) s) (Fix.substList (wk k) fs) (l.subst (wk k))
  | .nil => fun _ _ _ => .nil
  | .fixed hf h1 h2 => fun k hk hE => by
    have ih2 := RecForm.wk E h2 k hk hE
    have ih1 := HasType.wk E h1 (f + k) hk hE
    rw [← wk_liftN k f, Tm.shift_subst, Tm.subst_prepend_comm] at ih1
    simp only [List.map_append, List.length_append, List.length_cons, List.length_nil,
      List.map_cons, List.map_nil, Sv.subst, Tm.shift_subst, Sb.liftN_succ] at ih2
    exact .fixed (by rw [List.length_map, fixedAt_subst, hf]; rfl) ih1 ih2
  | .free hf h1 h2 => fun k hk hE => by
    have ih2 := RecForm.wk E h2 k (by simp; omega)
      (by rw [show f + 1 + k = (f + k) + 1 by omega]; exact hE)
    have ih1 := HasType.wk E h1 (f + k) hk hE
    rw [← wk_liftN k f, Tm.subst_prepend_comm] at ih1
    simp only [Tm.subst, Lvl.shift_subst] at ih1
    rw [show f + 1 + k = (f + k) + 1 by omega] at ih2
    simp only [List.map_append, List.length_append, List.length_cons, List.length_nil,
      List.map_cons, List.map_nil, Sb.liftN_succ, List.map_map, Function.comp_def,
      Sv.shift1_subst, List.length_map] at ih2
    refine .free (by rw [List.length_map, fixedAt_subst, hf]; rfl) ih1 ?_
    have e : ∀ τ : Sb, Sv.subst τ.lift (.v 0) = .v 0 := fun _ => rfl
    rw [e, Ctx.ins_succ_hyp, ← wk_liftN k f, Tm.subst_prepend_comm] at ih2
    simpa [List.map_map, Function.comp_def] using ih2
  | .defn h => fun k hk hE => by
    have ih := RecForm.wk E h k hk hE
    simp only [List.map_append, List.length_append, List.length_cons, List.length_nil,
      List.map_cons, List.map_nil, Sv.subst, Tm.subst_prepend_comm, Sb.liftN_succ] at ih
    exact .defn ih

theorem ValidSegment.wk (E : Entry) {Γ : Ctx} {s : Segment} : ValidSegment Γ s →
    ∀ (k : Nat), k ≤ Γ.length → ValidContext (E :: Γ.drop k) →
    ValidSegment (Γ.ins E k) (Entry.substList (wk k) s)
  | .mk h => fun k hk hE => by
    have := ValidContext.wk E h (k := s.length + k) (by rw [Ctx.length_extend]; omega)
      (by rw [Ctx.drop_extend]; exact hE)
    rw [Ctx.ins_extend_wk E s hk] at this
    exact .mk this

theorem FieldsOK.wk (E : Entry) {Γc : Ctx} {np j : Nat} {ix : List Tm} {l : Lvl}
    {fs : List Field} {tgt : List Tm} : FieldsOK Γc np j ix l fs tgt →
    ∀ (k : Nat), j + (np + 1) + k ≤ Γc.length → ValidContext (E :: Γc.drop (j + (np + 1) + k)) →
    FieldsOK (Γc.ins E (j + (np + 1) + k)) np j (teleSubst (Sb.liftN np (wk k)) ix) (l.subst (wk k))
      (fieldsSubst (Sb.liftN (j + (np + 1)) (wk k)) fs)
      (tgt.map (·.subst (Sb.liftN (fs.length + (j + (np + 1))) (wk k))))
  | .nil h hp => fun k hk hE => by
    have h' := HasTypes.wk E h _ hk hE
    have hix : teleSubst (wk (j + (np + 1) + k)) (ixInCtor np j ix)
        = ixInCtor np j (teleSubst (Sb.liftN np (wk k)) ix) := by
      rw [← wk_liftN k (j + (np + 1)), Sb.liftN_congr (show j + (np + 1) = np + 1 + j by omega),
        ixInCtor_subst]
    rw [hix, ← wk_liftN k (j + (np + 1))] at h'
    refine .nil (by simpa using h') ?_
    intro e he
    simp only [List.length_nil, Nat.zero_add, List.mem_map] at he
    obtain ⟨e0, he0, rfl⟩ := he
    rw [Sb.liftN_congr (show j + (np + 1) = np + j + 1 by omega)]
    exact (hp e0 he0).subst _
  | .arg (A := A) (fs := fs') h hp hr => fun k hk hE => by
    have h1 := HasType.wk E h _ hk hE
    have hl : (l.shift (1 + np + j)).subst (wk (j + (np + 1) + k))
        = (l.subst (wk k)).shift (1 + np + j) := by
      rw [← wk_liftN k (j + (np + 1)), Sb.liftN_congr (show j + (np + 1) = 1 + np + j by omega),
        Lvl.shift_subst]
    simp only [Tm.subst] at h1
    rw [hl, ← wk_liftN k (j + (np + 1))] at h1
    have ih := FieldsOK.wk E hr k (by simp; omega)
      (by rw [show j + 1 + (np + 1) + k = (j + (np + 1) + k) + 1 by omega]; exact hE)
    rw [show j + 1 + (np + 1) + k = (j + (np + 1) + k) + 1 by omega, Ctx.ins_succ_hyp,
      ← wk_liftN k (j + (np + 1)),
      Sb.liftN_congr (show j + 1 + (np + 1) = (j + (np + 1)) + 1 by omega), Sb.liftN_succ] at ih
    have hp' := hp.subst (wk k)
    rw [Sb.liftN_congr (show np + j + 1 = j + (np + 1) by omega)] at hp'
    refine .arg h1 hp' ?_
    rw [Sb.liftN_congr (show fs'.length + (j + 1 + (np + 1))
      = (Field.arg A :: fs').length + (j + (np + 1)) by simp; omega)] at ih
    exact ih
  | .recur (Δ := Δ) (es := es) (fs := fs') hts hpos hes hespos hr => fun k hk hE => by
    have hw0 : wk (j + (np + 1) + k) = Sb.liftN (j + (np + 1)) (wk k) := (wk_liftN _ _).symm
    have t1 := TeleSmall.wk E hts _ hk hE
    have hl : (l.shift (1 + np + j)).subst (wk (j + (np + 1) + k))
        = (l.subst (wk k)).shift (1 + np + j) := by
      rw [hw0, Sb.liftN_congr (show j + (np + 1) = 1 + np + j by omega), Lvl.shift_subst]
    rw [hl, hw0] at t1
    have hlen : (hyps Δ).length = Δ.length := List.length_map _
    have t3 := HasTypes.wk E hes ((hyps Δ).length + (j + (np + 1) + k))
      (by rw [Ctx.length_extend]; omega) (by rw [Ctx.drop_extend]; exact hE)
    rw [Ctx.ins_extend_wk E _ hk, hyps_subst, hlen] at t3
    have hw : wk (Δ.length + (j + (np + 1) + k))
        = Sb.liftN Δ.length (Sb.liftN (j + (np + 1)) (wk k)) := by
      rw [Sb.liftN_add, wk_liftN]; congr 1; omega
    have hix : teleSubst (Sb.liftN Δ.length (Sb.liftN (j + (np + 1)) (wk k)))
          (ixInCtor np (j + Δ.length) ix)
        = ixInCtor np (j + Δ.length) (teleSubst (Sb.liftN np (wk k)) ix) := by
      rw [Sb.liftN_add, Sb.liftN_congr (show Δ.length + (j + (np + 1)) = np + 1 + (j + Δ.length) by omega),
        ixInCtor_subst]
    rw [hw, hw0, hix] at t3
    have ih := FieldsOK.wk E hr k (by simp; omega)
      (by rw [show j + 1 + (np + 1) + k = (j + (np + 1) + k) + 1 by omega]; exact hE)
    rw [show j + 1 + (np + 1) + k = (j + (np + 1) + k) + 1 by omega, Ctx.ins_succ_hyp, hw0,
      ← rawFieldTy_subst,
      Sb.liftN_congr (show j + 1 + (np + 1) = (j + (np + 1)) + 1 by omega), Sb.liftN_succ] at ih
    rw [Sb.liftN_congr (show fs'.length + (j + 1 + (np + 1))
      = (Field.recur Δ es :: fs').length + (j + (np + 1)) by simp; omega)] at ih
    refine .recur t1 ?_ (by rw [teleSubst_length]; exact t3) ?_ ih
    · intro m hm
      have hm' : m < Δ.length := by rwa [teleSubst_length] at hm
      have hg := teleSubst_getElem? (Sb.liftN (j + (np + 1)) (wk k)) Δ m
      rw [List.getElem?_eq_getElem hm, List.getElem?_eq_getElem hm', Option.map_some,
        Option.some.injEq] at hg
      rw [hg, Sb.liftN_add, Sb.liftN_congr (show m + (j + (np + 1)) = np + j + m + 1 by omega)]
      exact (hpos m hm').subst _
    · intro e he
      rw [teleSubst_length]
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
      rw [Sb.liftN_add, Sb.liftN_congr (show Δ.length + (j + (np + 1)) = np + j + Δ.length + 1 by omega)]
      exact (hespos e0 he0).subst _

theorem DataOK.wk (E : Entry) {Γ : Ctx} {ps ix : List Tm} {l : Lvl} {cs : List Ctor} :
    DataOK Γ ps ix l cs → ∀ (k : Nat), k ≤ Γ.length → ValidContext (E :: Γ.drop k) →
    DataOK (Γ.ins E k) (teleSubst (wk k) ps) (teleSubst (Sb.liftN ps.length (wk k)) ix)
      (l.subst (wk k)) (cs.map (·.subst (Sb.liftN (ps.length + 1) (wk k))))
  | .mk h1 h2 hl hc => fun k hk hE => by
    have v1 := ValidSegment.wk E h1 k hk hE
    rw [hyps_subst] at v1
    have hlen : (hyps ps).length = ps.length := List.length_map _
    have v2 := ValidSegment.wk E h2 ((hyps ps).length + k) (by rw [Ctx.length_extend]; omega)
      (by rw [Ctx.drop_extend]; exact hE)
    rw [Ctx.ins_extend_wk E _ hk, hyps_subst, hyps_subst, ← wk_liftN, hlen] at v2
    refine .mk v1 v2 (LvWF.wk E hk hl) ?_
    intro c' hc'
    obtain ⟨c, hc0, rfl⟩ := List.mem_map.mp hc'
    have hk1 : [Entry.hyp (dataTy ps ix l)].length + k ≤ (Γ.extend [.hyp (dataTy ps ix l)]).length := by
      rw [Ctx.length_extend]; simp; omega
    have hd : 0 + (ps.length + 1) + k
        = (hyps (psInCtor ps)).length + ([Entry.hyp (dataTy ps ix l)].length + k) := by
      simp [hyps, psInCtor, teleSubst_length]; omega
    have f := FieldsOK.wk E (hc c hc0) k
      (by rw [hd]; unfold ctorCtx; rw [Ctx.length_extend, Ctx.length_extend]; simp; omega)
      (by rw [hd]; unfold ctorCtx; rw [Ctx.drop_extend, Ctx.drop_extend]; exact hE)
    rw [hd] at f
    unfold ctorCtx at f
    rw [Ctx.ins_extend_wk E _ hk1, Ctx.ins_extend_wk E _ hk, hyps_subst, ← wk_liftN] at f
    simp only [List.length_cons, List.length_nil, Nat.zero_add] at f
    rw [psInCtor_subst] at f
    have e1 : Entry.substList (wk k) [Entry.hyp (dataTy ps ix l)]
        = [Entry.hyp (dataTy (teleSubst (wk k) ps) (teleSubst (Sb.liftN ps.length (wk k)) ix)
            (l.subst (wk k)))] := by
      rw [← dataTy_subst]; rfl
    rw [e1] at f
    unfold ctorCtx
    simp only [Ctor.subst, teleSubst_length, Sb.liftN_add]
    exact f

theorem RefOK.wk (E : Entry) {Γ : Ctx} {i : Nat} {st : List Step} : RefOK Γ i st →
    ∀ (k : Nat), k ≤ Γ.length → ValidContext (E :: Γ.drop k) →
    RefOK (Γ.ins E k) (skipAt k i) (Step.substList (wk k) st)
  | .root hv hi => fun k hk hE => .root (ValidContext.wk E hv hk hE) (skipAt_lt_length hk hi)
  | .step h hr hsa hj => fun k hk hE => by
    have ih := RefOK.wk E h k hk hE
    have hsa' := SegArgs.wk E hsa k hk hE
    simp only [List.map_nil, List.length_nil, Sb.liftN_zero, Tm.ref_wk, Step.substList_append,
      Fix.substList, Step.substList, Step.subst] at hsa'
    rw [Step.substList_append]
    exact .step ih (by rw [resolve_wk E hk, hr]; rfl) hsa' (by rw [substList_length]; exact hj)

theorem ValidContext.wk (E : Entry) {Δ : Ctx} :
    ValidContext Δ → ∀ {k : Nat}, k ≤ Δ.length → ValidContext (E :: Δ.drop k) →
      ValidContext (Δ.ins E k)
  | _, 0, _, hE => hE
  | .hyp h, k + 1, hk, hE => .hyp (IsType.wk E h k (by simp at hk; omega) hE)
  | .defn h1 h2, k + 1, hk, hE =>
    .defn (IsType.wk E h1 k (by simp at hk; omega) hE) (HasType.wk E h2 k (by simp at hk; omega) hE)
  | .lvl h, k + 1, hk, hE => .lvl (ValidContext.wk E h (by simp at hk; omega) hE)
  | .cstr h hc, k + 1, hk, hE =>
    .cstr (ValidContext.wk E h (by simp at hk; omega) hE) (CstrWF.wk E (by simp at hk; omega) hc)
  | .data hv hd, k + 1, hk, hE =>
    .data (ValidContext.wk E hv (by simp at hk; omega) hE)
      (DataOK.wk E hd k (by simp at hk; omega) hE)
  | .seg hs hr, k + 1, hk, hE =>
    .seg (ValidSegment.wk E hs k (by simp at hk; omega) hE)
      (fun h => by rw [isRecord_subst]; exact hr h)
end

end Unit.Kernel
