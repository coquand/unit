module

public import UnitProof.Kernel.Morph

/-!
# Substitution

UnitProof/Kernel/Substitution.lean -- every judgement is preserved by a
substitution `σ` from `Γ` to `Δ` (`SbOK Δ σ Γ`).

## Main results

* `Unit.Kernel.HasType.subst` and its companions for every judgement of the
  kernel: if `Γ ⊢ J` and `SbOK Δ σ Γ`, then `Δ ⊢ J[σ]`.
-/

@[expose] public section

namespace Unit.Kernel

/-! ## Going under binders -/

theorem SbOK.liftHyp {Δ : Ctx} {σ : Sb} {Γ : Ctx} (hs : SbOK Δ σ Γ) {A : Tm} :
    SbOK (.hyp (A.subst σ) :: Δ) σ.lift (.hyp A :: Γ) := by
  have h := hs.lift (e := .hyp A); rw [Entry.subst] at h; exact h

theorem SbOK.liftLvl {Δ : Ctx} {σ : Sb} {Γ : Ctx} (hs : SbOK Δ σ Γ) :
    SbOK (.lvl :: Δ) σ.lift (.lvl :: Γ) := by
  have h := hs.lift (e := .lvl); rw [Entry.subst] at h; exact h

theorem SbOK.liftCstr {Δ : Ctx} {σ : Sb} {Γ : Ctx} (hs : SbOK Δ σ Γ) {c : Cstr} :
    SbOK (.cstr (c.subst σ) :: Δ) σ.lift (.cstr c :: Γ) := by
  have h := hs.lift (e := .cstr c); rw [Entry.subst] at h; exact h

theorem SbOK.liftDefn {Δ : Ctx} {σ : Sb} {Γ : Ctx} (hs : SbOK Δ σ Γ) {A t : Tm} :
    SbOK (.defn (A.subst σ) (t.subst σ) :: Δ) σ.lift (.defn A t :: Γ) := by
  have h := hs.lift (e := .defn A t); rw [Entry.subst] at h; exact h

/-! ## The scopes of the rules -/

/-- the context of the motive of a split, under a substitution -/
theorem SbOK.motive {Δ : Ctx} {σ : Sb} {Γ : Ctx} (hs : SbOK Δ σ Γ) (D : Tm) (P ixT : List Tm) :
    SbOK (motiveCtx Δ (D.subst σ) (P.map (·.subst σ)) (teleSubst σ ixT))
      (Sb.liftN (ixT.length + 1) σ) (motiveCtx Γ D P ixT) := by
  have hl : (hyps ixT).length = ixT.length := List.length_map _
  have h := (hs.extend (hyps ixT)).lift
    (e := .hyp (apps (D.shift ixT.length) (P.map (·.shift ixT.length) ++ vars ixT.length 0)))
  rw [hl, hyps_subst] at h
  have hX : (Entry.hyp (apps (D.shift ixT.length) (P.map (·.shift ixT.length) ++ vars ixT.length 0))).subst
        (Sb.liftN ixT.length σ)
      = .hyp (apps ((D.subst σ).shift ixT.length)
          ((P.map (·.subst σ)).map (·.shift ixT.length) ++ vars ixT.length 0)) := by
    simp only [Entry.subst]
    rw [apps_subst, List.map_append, Tm.shift_subst, vars_subst _ (by omega)]
    simp only [List.map_map, Function.comp_def, Tm.shift_subst]
  rw [hX] at h
  simp only [motiveCtx, teleSubst_length]
  exact h

/-- the context of a branch of a split, under a substitution -/
theorem SbOK.branch {Δ : Ctx} {σ : Sb} {Γ : Ctx} (hs : SbOK Δ σ Γ) (D : Tm) (P : List Tm)
    (C : Tm) (c : Ctor) (m : Nat) (hm : ∀ x ∈ c.recFields, x.2.2.length = m) :
    SbOK (Δ.extend (hyps (conFieldTele (D.subst σ) (P.map (·.subst σ))
            (c.subst (Sb.liftN (P.length + 1) σ))
          ++ recTele (D.subst σ) (P.map (·.subst σ)) (C.subst (Sb.liftN (m + 1) σ))
            (c.subst (Sb.liftN (P.length + 1) σ)))))
      (Sb.liftN (c.fields.length + c.recFields.length) σ)
      (Γ.extend (hyps (conFieldTele D P c ++ recTele D P C c))) := by
  have h := hs.extend (hyps (conFieldTele D P c ++ recTele D P C c))
  have hL : (hyps (conFieldTele D P c ++ recTele D P C c)).length
      = c.fields.length + c.recFields.length := by
    simp [hyps, conFieldTele_length, recTele_length]
  rw [hL, hyps_subst, teleSubst_append, conFieldTele_subst, conFieldTele_length,
    recTele_subst _ _ _ _ m c hm] at h
  exact h

/-- the scope of the constructors of a data type, under a substitution -/
theorem SbOK.ctor {Δ : Ctx} {σ : Sb} {Γ : Ctx} (hs : SbOK Δ σ Γ) (ps ix : List Tm) (l : Lvl) :
    SbOK (ctorCtx Δ (teleSubst σ ps) (teleSubst (Sb.liftN ps.length σ) ix) (l.subst σ))
      (Sb.liftN (ps.length + 1) σ) (ctorCtx Γ ps ix l) := by
  have h := (hs.extend [.hyp (dataTy ps ix l)]).extend (hyps (psInCtor ps))
  have e1 : Entry.substList σ [Entry.hyp (dataTy ps ix l)]
      = [Entry.hyp (dataTy (teleSubst σ ps) (teleSubst (Sb.liftN ps.length σ) ix) (l.subst σ))] := by
    rw [← dataTy_subst]; rfl
  have hl : (hyps (psInCtor ps)).length = ps.length := by
    simp [hyps, psInCtor, teleSubst_length]
  rw [e1, hyps_subst] at h
  simp only [List.length_cons, List.length_nil, Nat.zero_add] at h
  rw [psInCtor_subst, hl, Sb.liftN_add] at h
  exact h

mutual
theorem IsType.subst {Γ : Ctx} {A : Tm} : IsType Γ A → ∀ (Δ : Ctx) (σ : Sb), SbOK Δ σ Γ →
    IsType Δ (A.subst σ)
  | .collapse hv hl hle => fun _ _ hs => .collapse (ValidContext.subst hv _ _ hs) (LvWF.subst hs hl) (LvLe.subst hs hle)
  | .univ h => fun _ _ hs => .univ (HasType.subst h _ _ hs)
  | .pi h1 h2 => fun _ _ hs => .pi (IsType.subst h1 _ _ hs) (IsType.subst h2 _ _ hs.liftHyp)
  | .sig h1 h2 => fun _ _ hs => .sig (IsType.subst h1 _ _ hs) (IsType.subst h2 _ _ hs.liftHyp)
  | .lpi h => fun _ _ hs => .lpi (IsType.subst h _ _ hs.liftLvl)
  | .cpi hc h => fun _ _ hs => .cpi (CstrWF.subst hs hc) (IsType.subst h _ _ hs.liftCstr)
  | .letE h1 h2 => fun _ _ hs => .letE (HasType.subst h1 _ _ hs) (IsType.subst h2 _ _ hs.liftDefn)

theorem HasType.subst {Γ : Ctx} {t A : Tm} : HasType Γ t A → ∀ (Δ : Ctx) (σ : Sb),
    SbOK Δ σ Γ → HasType Δ (t.subst σ) (A.subst σ)
  | .ref (i := i) (st := st) h hr he => fun Δ σ hs => by
    obtain ⟨hv, hj⟩ := RefOK.subst h _ _ hs
    rcases hs.resolve_cases hv hr with ⟨j, st0, hσ, hrj, hrok⟩ | ⟨rfl, hslot⟩
    · rw [hσ.ref_subst]
      exact .ref (hj j st0 hσ hrok) hrj (by rw [Entry.typeOf_subst, he]; rfl)
    · rcases hslot with ⟨j, hσ, hlj⟩ | ⟨A0, u, rfl, _, ht⟩ | ⟨A0, t0, u, rfl, _, ht, _⟩ |
          ⟨l, rfl, _, _⟩ | ⟨c, rfl, _, _⟩ | ⟨A0, A', j, rfl, hσ, hlj, hT⟩ | hσ7
      · rw [Tm.ref_subst_v hσ]
        exact .ref (by simpa using hj j [] (.inl ⟨hσ, rfl⟩) (.root hv (Ctx.lookup_lt hlj)))
          (by rw [Step.substList, resolve_nil, hlj]) (by rw [Entry.typeOf_subst, he]; rfl)
      · simp only [Entry.typeOf, Option.some.injEq] at he
        subst he; exact ht
      · simp only [Entry.typeOf, Option.some.injEq] at he
        subst he; exact ht
      · cases he
      · cases he
      · simp only [Entry.typeOf, Option.some.injEq] at he
        subst he
        rw [Tm.ref_subst_v hσ]
        exact .conv (.ref (by simpa using hj j [] (.inl ⟨hσ, rfl⟩) (.root hv (Ctx.lookup_lt hlj)))
          (by rw [Step.substList, resolve_nil, hlj]) rfl) hT
      · obtain ⟨j, st0, _, hσ, hrok, hres⟩ := hσ7
        rw [ScopeVal.ref_subst (σ := σ) (i := i) (j := j) (st := st0) (.inr hσ)]
        simp only [Step.substList, List.append_nil]
        exact .ref hrok hres (by rw [Entry.typeOf_subst, he]; rfl)
  | .collapse hv hl hle => fun _ _ hs => .collapse (ValidContext.subst hv _ _ hs) (LvWF.subst hs hl) (LvLe.subst hs hle)
  | .univ hv hl => fun _ _ hs => .univ (ValidContext.subst hv _ _ hs) (LvWF.subst hs hl)
  | .pi h1 h2 => fun _ _ hs => by
    have ih2 := HasType.subst h2 _ _ hs.liftHyp
    simp only [Tm.subst, Lvl.shift1_subst] at ih2 ⊢
    exact .pi (HasType.subst h1 _ _ hs) ih2
  | .lam h1 h2 => fun _ _ hs => .lam (IsType.subst h1 _ _ hs) (HasType.subst h2 _ _ hs.liftHyp)
  | .app h1 h2 => fun _ _ hs => by
    rw [Tm.inst_subst]
    exact .app (HasType.subst h1 _ _ hs) (HasType.subst h2 _ _ hs)
  | .sig h1 h2 => fun _ _ hs => by
    have ih2 := HasType.subst h2 _ _ hs.liftHyp
    simp only [Tm.subst, Lvl.shift1_subst] at ih2 ⊢
    exact .sig (HasType.subst h1 _ _ hs) ih2
  | .pair h1 h2 h3 => fun _ _ hs => by
    have ih3 := HasType.subst h3 _ _ hs
    rw [Tm.inst_subst] at ih3
    exact .pair (IsType.subst h1 _ _ hs.liftHyp) (HasType.subst h2 _ _ hs) ih3
  | .fst h => fun _ _ hs => .fst (HasType.subst h _ _ hs)
  | .snd h => fun _ _ hs => by
    rw [Tm.inst_subst]
    exact .snd (HasType.subst h _ _ hs)
  | .id h1 h2 h3 => fun _ _ hs =>
    .id (HasType.subst h1 _ _ hs) (HasType.subst h2 _ _ hs) (HasType.subst h3 _ _ hs)
  | .refl h1 h2 => fun _ _ hs => .refl (HasType.subst h1 _ _ hs) (HasType.subst h2 _ _ hs)
  | .J h1 h2 h3 h4 h5 h6 => fun _ _ hs => by
    have ih3 := HasType.subst h3 _ _ hs
    have ih4 := HasType.subst h4 _ _ hs
    simp only [Tm.subst, Tm.shift1_subst, Lvl.shift2_subst, apps_subst, List.map,
      Sb.lift, Step.substList] at ih3 ih4 ⊢
    exact .J (HasType.subst h1 _ _ hs) (HasType.subst h2 _ _ hs) ih3 ih4
      (HasType.subst h5 _ _ hs) (HasType.subst h6 _ _ hs)
  | .llam h => fun _ _ hs => .llam (HasType.subst h _ _ hs.liftLvl)
  | .lapp h hl => fun _ _ hs => by
    rw [Tm.instL_subst]
    exact .lapp (HasType.subst h _ _ hs) (LvWF.subst hs hl)
  | .cpiIntro hc h => fun _ _ hs => by
    have ih := HasType.subst h _ _ hs.liftCstr
    rw [Tm.shift1_subst] at ih
    exact .cpiIntro (CstrWF.subst hs hc) ih
  | .cpiElim h hc => fun _ _ hs => by
    rw [Tm.unbind_subst]
    exact .cpiElim (HasType.subst h _ _ hs) (Holds.subst hs hc)
  | .letE h1 h2 => fun _ _ hs => by
    rw [Tm.inst_subst]
    exact .letE (HasType.subst h1 _ _ hs) (HasType.subst h2 _ _ hs.liftDefn)
  | .con (i := i) (st := st) (c := c) (P := P) (as := as) h hr hc hP has => fun Δ σ hs => by
    obtain ⟨j, st0, hσ, hrok, hres⟩ := hs.resolve_scope hr rfl
    have hR := hσ.ref_subst st
    have hPl := HasTypes.length hP
    have hal := HasTypes.length has
    rw [conFieldTele_length] at hal
    have ihP := HasTypes.subst hP _ _ hs
    have iha := HasTypes.subst has _ _ hs
    rw [conFieldTele_subst, hR, hPl] at iha
    have ht := conTarget_subst 0 σ (.ref i st) P c as hal
    simp only [Sb.liftN_zero] at ht
    rw [Tm.con_subst, apps_subst, List.map_append, ht, hR, hPl]
    exact .con ((RefOK.subst h _ _ hs).2 j st0 hσ (hrok (RefOK.subst h _ _ hs).1)) (by rw [hres, hr]; rfl) (by simp [hc]) ihP iha
  | .cumul h hle hm => fun _ _ hs =>
    .cumul (HasType.subst h _ _ hs) (LvLe.subst hs hle) (LvWF.subst hs hm)
  | .conv h1 h2 => fun _ _ hs => .conv (HasType.subst h1 _ _ hs) (TyEq.subst h2 _ _ hs)
  | .proj (i := i) (st := st) h hr hsk he => fun Δ σ hs => by
    obtain ⟨j, st0, hσ, hrok, hres⟩ := hs.resolve_scope hr rfl
    have g := HasType.subst h _ _ hs
    rw [Tm.recT_subst, hσ.ref_subst] at g
    rw [memberTy_subst]
    exact .proj g (by rw [hres, hr]; rfl)
      (by rw [substList_getElem?, hsk]; rfl) (by rw [Entry.typeOf_subst, he]; rfl)
  | .fixVal (i := i) (st := st) (fs' := fs') (s := s) h hT hr hsub hd => fun Δ σ hs => by
    obtain ⟨j0, st0, hσ, hrok, hres⟩ := hs.resolve_scope hr rfl
    have g := HasType.subst h _ _ hs
    have gT := HasType.subst hT _ _ hs
    rw [Tm.recT_subst, hσ.ref_subst] at g gT
    rw [Tm.recT_subst, hσ.ref_subst]
    refine .fixVal g gT (by rw [hres, hr]; rfl) ?_ ?_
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
            have := DefEq.subst (hd j A0 v0 hsj hfj) _ _ hs
            rw [memberTy_subst] at this
            exact this
          | _ => simp [hsj, Entry.subst] at hA
  | .recT (i := i) (st := st) h hr hfs hl hrf => fun Δ σ hs => by
    obtain ⟨j, st0, hσ, hrok, hres⟩ := hs.resolve_scope hr rfl
    rw [Tm.recT_subst, hσ.ref_subst]
    refine .recT ((RefOK.subst h _ _ hs).2 j st0 hσ (hrok (RefOK.subst h _ _ hs).1)) (by rw [hres, hr]; rfl) ?_ (LvWF.subst hs hl) ?_
    · intro k v hv
      obtain ⟨v0, hv0⟩ := Fix.mem_substList hv
      rw [hypPositions_subst]
      exact hfs k v0 hv0
    · have := RecForm.subst hrf _ σ (by simpa [Sb.liftN_zero] using hs)
      simpa [Sb.liftN_zero] using this
  | .new (i := i) (st := st) h hr hsa => fun Δ σ hs => by
    obtain ⟨j, st0, hσ, hrok, hres⟩ := hs.resolve_scope hr rfl
    have := SegArgs.subst hsa _ _ hs
    simp only [List.map_nil, List.length_nil, Sb.liftN_zero, Arg.substList_map_tm] at this
    have g := HasType.subst h _ _ hs
    rcases hσ with ⟨hσ, rfl⟩ | hσ <;>
      simp only [Tm.subst, Tm.substList_eq_map, hσ, List.nil_append] at this g hres ⊢ <;>
      exact .new g (by rw [hres, hr]; rfl) this
  | .split (i := i) (st := st) (ps := ps) (ix := ix) (cs := cs) (P := P) (C := C) (bs := bs)
      h hr hP hC hlen hnb hb => fun Δ σ hs => by
    obtain ⟨j, st0, hσ, hrok, hres⟩ := hs.resolve_scope hr rfl
    have hR := hσ.ref_subst st
    have hsh := RefOK.data_shape h hr
    have hPl := HasTypes.length hP
    have hIL : (ixInst P ix).length = ix.length := teleSubst_length _ _
    have hC' := IsType.subst hC _ _ (hs.motive (.ref i st) P (ixInst P ix))
    rw [hIL, ixInst_subst, hPl, hR] at hC'
    rw [splitTy_subst, ixInst_subst, hPl, hIL, hR]
    refine .split ((RefOK.subst h _ _ hs).2 j st0 hσ (hrok (RefOK.subst h _ _ hs).1)) (by rw [hres, hr]; rfl) (HasTypes.subst hP _ _ hs)
      hC' (by rw [Br.substList_length, List.length_map, hlen]) ?_ ?_
    · intro n c' nb b' hc' hb'
      obtain ⟨c, hcn, rfl⟩ := Ctor.map_getElem?_inv hc'
      obtain ⟨b0, hbn, rfl⟩ := Br.substList_getElem?_inv hb'
      rw [fieldsSubst_length', Ctor.recFields_length_subst]
      exact hnb n c nb b0 hcn hbn
    · intro n c' nb b' hc' hb'
      obtain ⟨c, hcn, rfl⟩ := Ctor.map_getElem?_inv hc'
      obtain ⟨b0, hbn, rfl⟩ := Br.substList_getElem?_inv hb'
      have hcm : c ∈ cs := List.mem_of_getElem? hcn
      have hbt := HasType.subst (hb n c nb b0 hcn hbn) _ _
        (hs.branch (.ref i st) P C c ix.length (hsh c hcm).2)
      rw [branchTy_subst _ _ _ _ _ c (hsh c hcm).1, hPl, hR] at hbt
      rw [hnb n c nb b0 hcn hbn]
      exact hbt

theorem TyEq.subst {Γ : Ctx} {A B : Tm} : TyEq Γ A B → ∀ (Δ : Ctx) (σ : Sb),
    SbOK Δ σ Γ → TyEq Δ (A.subst σ) (B.subst σ)
  | .collapse hv hl hle => fun _ _ hs => .collapse (ValidContext.subst hv _ _ hs) (LvWF.subst hs hl) (LvLe.subst hs hle)
  | .univ h => fun _ _ hs => .univ (DefEq.subst h _ _ hs)
  | .refl h => fun _ _ hs => .refl (IsType.subst h _ _ hs)
  | .symm h => fun _ _ hs => .symm (TyEq.subst h _ _ hs)
  | .trans h1 h2 => fun _ _ hs => .trans (TyEq.subst h1 _ _ hs) (TyEq.subst h2 _ _ hs)
  | .pi h1 h2 => fun _ _ hs => .pi (TyEq.subst h1 _ _ hs) (TyEq.subst h2 _ _ hs.liftHyp)
  | .sig h1 h2 => fun _ _ hs => .sig (TyEq.subst h1 _ _ hs) (TyEq.subst h2 _ _ hs.liftHyp)
  | .lpi h => fun _ _ hs => .lpi (TyEq.subst h _ _ hs.liftLvl)
  | .cpi hc h => fun _ _ hs => .cpi (CstrWF.subst hs hc) (TyEq.subst h _ _ hs.liftCstr)
  | .zeta h1 h2 => fun _ _ hs => by
    rw [Tm.inst_subst]
    exact .zeta (HasType.subst h1 _ _ hs) (IsType.subst h2 _ _ hs.liftDefn)

theorem DefEq.subst {Γ : Ctx} {a b A : Tm} : DefEq Γ a b A → ∀ (Δ : Ctx) (σ : Sb),
    SbOK Δ σ Γ → DefEq Δ (a.subst σ) (b.subst σ) (A.subst σ)
  | .refl h => fun _ _ hs => .refl (HasType.subst h _ _ hs)
  | .symm h => fun _ _ hs => .symm (DefEq.subst h _ _ hs)
  | .trans h1 h2 => fun _ _ hs => .trans (DefEq.subst h1 _ _ hs) (DefEq.subst h2 _ _ hs)
  | .conv h1 h2 => fun _ _ hs => .conv (DefEq.subst h1 _ _ hs) (TyEq.subst h2 _ _ hs)
  | .cumul h hle hm => fun _ _ hs =>
    .cumul (DefEq.subst h _ _ hs) (LvLe.subst hs hle) (LvWF.subst hs hm)
  | .collapse hv hl hle => fun _ _ hs => .collapse (ValidContext.subst hv _ _ hs) (LvWF.subst hs hl) (LvLe.subst hs hle)
  | .univ hv hl hm heq => fun _ _ hs =>
    .univ (ValidContext.subst hv _ _ hs) (LvWF.subst hs hl) (LvWF.subst hs hm) (LvEq.subst hs heq)
  | .pi h1 h2 => fun _ _ hs => by
    have ih2 := DefEq.subst h2 _ _ hs.liftHyp
    simp only [Tm.subst, Lvl.shift1_subst] at ih2 ⊢
    exact .pi (DefEq.subst h1 _ _ hs) ih2
  | .lam h1 h2 => fun _ _ hs => .lam (IsType.subst h1 _ _ hs) (DefEq.subst h2 _ _ hs.liftHyp)
  | .app h1 h2 => fun _ _ hs => by
    rw [Tm.inst_subst]
    exact .app (DefEq.subst h1 _ _ hs) (DefEq.subst h2 _ _ hs)
  | .sig h1 h2 => fun _ _ hs => by
    have ih2 := DefEq.subst h2 _ _ hs.liftHyp
    simp only [Tm.subst, Lvl.shift1_subst] at ih2 ⊢
    exact .sig (DefEq.subst h1 _ _ hs) ih2
  | .pair h1 h2 h3 => fun _ _ hs => by
    have ih3 := DefEq.subst h3 _ _ hs
    rw [Tm.inst_subst] at ih3
    exact .pair (IsType.subst h1 _ _ hs.liftHyp) (DefEq.subst h2 _ _ hs) ih3
  | .fst h => fun _ _ hs => .fst (DefEq.subst h _ _ hs)
  | .snd h => fun _ _ hs => by
    rw [Tm.inst_subst]
    exact .snd (DefEq.subst h _ _ hs)
  | .id h1 h2 h3 => fun _ _ hs =>
    .id (DefEq.subst h1 _ _ hs) (DefEq.subst h2 _ _ hs) (DefEq.subst h3 _ _ hs)
  | .refl' h1 h2 => fun _ _ hs => .refl' (HasType.subst h1 _ _ hs) (DefEq.subst h2 _ _ hs)
  | .J h1 h2 h3 h4 h5 h6 => fun _ _ hs => by
    have ih3 := DefEq.subst h3 _ _ hs
    have ih4 := DefEq.subst h4 _ _ hs
    simp only [Tm.subst, Tm.shift1_subst, Lvl.shift2_subst, apps_subst, List.map,
      Sb.lift, Step.substList] at ih3 ih4 ⊢
    exact .J (DefEq.subst h1 _ _ hs) (DefEq.subst h2 _ _ hs) ih3 ih4
      (DefEq.subst h5 _ _ hs) (DefEq.subst h6 _ _ hs)
  | .llam h => fun _ _ hs => .llam (DefEq.subst h _ _ hs.liftLvl)
  | .lapp h hl hl' heq => fun _ _ hs => by
    rw [Tm.instL_subst]
    exact .lapp (DefEq.subst h _ _ hs) (LvWF.subst hs hl) (LvWF.subst hs hl') (LvEq.subst hs heq)
  | .cpiIntro hc h => fun _ _ hs => by
    have ih := DefEq.subst h _ _ hs.liftCstr
    rw [Tm.shift1_subst, Tm.shift1_subst] at ih
    exact .cpiIntro (CstrWF.subst hs hc) ih
  | .cpiElim h hc => fun _ _ hs => by
    rw [Tm.unbind_subst]
    exact .cpiElim (DefEq.subst h _ _ hs) (Holds.subst hs hc)
  | .refArgs (i := i) (st := st) (as := as) (k := k0) (rest := rest) h1 h2 hr hsa hre he =>
    fun Δ σ hs => by
    obtain ⟨j, st0, hσ, hrok, hres⟩ := hs.resolve_scope hr rfl
    have r1 := (RefOK.subst h1 _ _ hs).2 j st0 hσ (hrok (RefOK.subst h1 _ _ hs).1)
    have r2 := (RefOK.subst h2 _ _ hs).2 j st0 hσ (hrok (RefOK.subst h2 _ _ hs).1)
    have hsa' := SegArgsEq.subst hsa _ _ hs
    have hre' := hres (st ++ Step.mk as k0 :: rest)
    rw [hre] at hre'
    simp only [List.map_nil, List.length_nil, Sb.liftN_zero, hσ.ref_subst,
      Step.substList_append, Step.substList, Step.subst, Option.map_some] at hsa' r1 r2 hre' ⊢
    simp only [← List.append_assoc] at hsa' r1 r2 hre' ⊢
    exact .refArgs (st := st0 ++ Step.substList σ st) r1 r2 (by rw [hres, hr]; rfl) hsa' hre'
      (by rw [Entry.typeOf_subst, he]; rfl)
  | .con (i := i) (st := st) (c := c) (P := P) (as := as) (as' := as') h hr hc hP has hd =>
    fun Δ σ hs => by
    obtain ⟨j, st0, hσ, hrok, hres⟩ := hs.resolve_scope hr rfl
    have hR := hσ.ref_subst st
    have hPl := HasTypes.length hP
    have hal := HasTypes.length has
    rw [conFieldTele_length] at hal
    have ihP := HasTypes.subst hP _ _ hs
    have iha := HasTypes.subst has _ _ hs
    have ihd := DefEqs.subst hd _ _ hs
    rw [conFieldTele_subst, hR, hPl] at iha ihd
    have ht := conTarget_subst 0 σ (.ref i st) P c as hal
    simp only [Sb.liftN_zero] at ht
    rw [Tm.con_subst, Tm.con_subst, apps_subst, List.map_append, ht, hR, hPl]
    exact .con ((RefOK.subst h _ _ hs).2 j st0 hσ (hrok (RefOK.subst h _ _ hs).1)) (by rw [hres, hr]; rfl) (by simp [hc]) ihP iha ihd
  | .recT h1 h2 hf => fun _ _ hs =>
    .recT (HasType.subst h1 _ _ hs) (HasType.subst h2 _ _ hs) (FixEq.subst hf _ _ hs)
  | .new (i := i) (st := st) h1 h2 hr hsa => fun Δ σ hs => by
    obtain ⟨j, st0, hσ, hrok, hres⟩ := hs.resolve_scope hr rfl
    have := SegArgsEq.subst hsa _ _ hs
    simp only [List.map_nil, List.length_nil, Sb.liftN_zero, Arg.substList_map_tm] at this
    have g1 := HasType.subst h1 _ _ hs
    have g2 := HasType.subst h2 _ _ hs
    rcases hσ with ⟨hσ, rfl⟩ | hσ <;>
      simp only [Tm.subst, Tm.substList_eq_map, hσ, List.nil_append] at this g1 g2 hres ⊢ <;>
      exact .new g1 g2 (by rw [hres, hr]; rfl) this
  | .proj (i := i) (st := st) h hr hsk he => fun Δ σ hs => by
    obtain ⟨j, st0, hσ, hrok, hres⟩ := hs.resolve_scope hr rfl
    have g := DefEq.subst h _ _ hs
    rw [Tm.recT_subst, hσ.ref_subst] at g
    rw [memberTy_subst]
    exact .proj g (by rw [hres, hr]; rfl)
      (by rw [substList_getElem?, hsk]; rfl) (by rw [Entry.typeOf_subst, he]; rfl)
  | .split (i := i) (st := st) (ix := ix) (cs := cs) (P := P) (C := C) (bs := bs) (bs' := bs')
      h1 h2 hr hP hnb hnb' hb => fun Δ σ hs => by
    obtain ⟨j, st0, hσ, hrok, hres⟩ := hs.resolve_scope hr rfl
    have hR := hσ.ref_subst st
    have hsh := h1.valid.data_shape hr
    have hPl := HasTypes.length hP
    have hIL : (ixInst P ix).length = ix.length := teleSubst_length _ _
    have g1 := HasType.subst h1 _ _ hs
    have g2 := HasType.subst h2 _ _ hs
    rw [splitTy_subst, ixInst_subst, hPl, hIL, hR] at g1 g2
    rw [splitTy_subst, ixInst_subst, hPl, hIL, hR]
    refine .split g1 g2 (by rw [hres, hr]; rfl) (HasTypes.subst hP _ _ hs) ?_ ?_ ?_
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
      have hbt := DefEq.subst (hb n c nb b0 nb' b1 hcn hbn hbn') _ _
        (hs.branch (.ref i st) P C c ix.length (hsh c hcm).2)
      rw [branchTy_subst _ _ _ _ _ c (hsh c hcm).1, hPl, hR] at hbt
      rw [hnb n c nb b0 hcn hbn, hnb' n c nb' b1 hcn hbn']
      exact hbt
  | .splitBeta (ps := ps) (ix := ix) (cs := cs) (P := P) (C := C) (bs := bs) (c := c) (n := n)
      (nb := nb) (b := b) (as := as) (ixs := ixs) (i := i) (st := st)
      h1 hr hP hc hb hcon hixs hnb has => fun Δ σ hs => by
    obtain ⟨j, st0, hσ, hrok, hres⟩ := hs.resolve_scope hr rfl
    have hR := hσ.ref_subst st
    have hPl := HasTypes.length hP
    have hIL : (ixInst P ix).length = ix.length := teleSubst_length _ _
    have g1 := HasType.subst h1 _ _ hs
    rw [splitTy_subst, ixInst_subst, hPl, hIL, hR] at g1
    have gc := HasType.subst hcon _ _ hs
    rw [Tm.con_subst, apps_subst, List.map_append, hR] at gc
    have hj : ∀ x ∈ c.recFields, x.1 ≤ as.length := fun x hx => by
      have := Ctor.recFields_lt c x hx; omega
    have hrv := recVals_subst σ (.ref i st) P c (.split bs) as hj
    rw [hPl] at hrv
    have hvl : ((as ++ recVals (.ref i st) P c (.split bs) as).map Sv.t).length = nb := by
      simp [recVals, has, hnb]
    have hm := motiveAt_subst 0 σ C ixs (.con n as)
    simp only [Sb.liftN_zero] at hm
    rw [apps_subst, List.map_append, List.map_cons, List.map_nil, Tm.con_subst,
      Tm.subst_prepend_comm0, hvl, hm, Tm.con_subst, hixs]
    have hvs : ((as ++ recVals (.ref i st) P c (.split bs) as).map Sv.t).map (Sv.subst σ)
        = ((as.map (·.subst σ)) ++ recVals ((Tm.ref i st).subst σ)
            (P.map (·.subst σ)) (c.subst (Sb.liftN (ps.length + 1) σ))
            ((Tm.split bs).subst σ) (as.map (·.subst σ))).map Sv.t := by
      rw [← hrv, ← List.map_append, List.map_map, List.map_map]; rfl
    rw [hvs, hR]
    refine .splitBeta g1 (by rw [hres, hr]; rfl) (HasTypes.subst hP _ _ hs)
      (by rw [List.getElem?_map, hc]; rfl) (by rw [Br.substList_getElem?, hb]; rfl) gc
      (by rw [List.length_map, teleSubst_length, hixs])
      (by rw [fieldsSubst_length', Ctor.recFields_length_subst]; exact hnb)
      (by rw [List.length_map, fieldsSubst_length', has])
  | .beta h1 h2 h3 => fun _ _ hs => by
    rw [Tm.inst_subst, Tm.inst_subst]
    exact .beta (IsType.subst h1 _ _ hs) (HasType.subst h2 _ _ hs.liftHyp) (HasType.subst h3 _ _ hs)
  | .eta (f := f) h => fun Δ σ hs => by
    have e : (Tm.lam (.app (Tm.shift 1 f) (.var 0))).subst σ
        = .lam (.app (Tm.shift 1 (f.subst σ)) (.var 0)) := by
      show Tm.lam (.app ((Tm.shift 1 f).subst σ.lift) ((Tm.var 0).subst σ.lift)) = _
      rw [Tm.shift1_subst]; rfl
    rw [e]
    exact .eta (HasType.subst h _ _ hs)
  | .fstBeta h => fun _ _ hs => .fstBeta (HasType.subst h _ _ hs)
  | .sndBeta h => fun _ _ hs => by
    rw [Tm.inst_subst]
    exact .sndBeta (HasType.subst h _ _ hs)
  | .pairEta h => fun _ _ hs => .pairEta (HasType.subst h _ _ hs)
  | .jBeta h => fun _ _ hs => .jBeta (HasType.subst h _ _ hs)
  | .lbeta h hl => fun _ _ hs => by
    rw [Tm.instL_subst, Tm.instL_subst]
    exact .lbeta (HasType.subst h _ _ hs.liftLvl) (LvWF.subst hs hl)
  | .leta (t := t) h => fun Δ σ hs => by
    have e : (Tm.llam (.lapp (Tm.shift 1 t) (.var 0))).subst σ
        = .llam (.lapp (Tm.shift 1 (t.subst σ)) (.var 0)) := by
      show Tm.llam (.lapp ((Tm.shift 1 t).subst σ.lift) ((Lvl.var 0).subst σ.lift)) = _
      rw [Tm.shift1_subst]; rfl
    rw [e]
    exact .leta (HasType.subst h _ _ hs)
  | .delta (i := i) (st := st) h hr => fun Δ σ hs => by
    obtain ⟨hv, hj⟩ := RefOK.subst h _ _ hs
    rcases hs.resolve_cases hv hr with ⟨j, st0, hσ, hrj, hrok⟩ | ⟨rfl, hslot⟩
    · rw [hσ.ref_subst]
      exact .delta (hj j st0 hσ hrok) hrj
    · rcases hslot with ⟨j, hσ, hlj⟩ | ⟨_, _, he, _⟩ | ⟨A0, t0, u, he, _, _, hd⟩ |
          ⟨_, he, _⟩ | ⟨_, he, _⟩ | ⟨_, _, _, he, _⟩ | ⟨_, _, hsc, _⟩
      · rw [Tm.ref_subst_v hσ]
        exact .delta (by simpa using hj j [] (.inl ⟨hσ, rfl⟩) (.root hv (Ctx.lookup_lt hlj)))
          (by rw [Step.substList, resolve_nil, hlj]; rfl)
      · cases he
      · cases he; exact hd
      · cases he
      · cases he
      · cases he
      · simp [Entry.isScope] at hsc
  | .zeta h1 h2 => fun _ _ hs => by
    rw [Tm.inst_subst, Tm.inst_subst]
    exact .zeta (HasType.subst h1 _ _ hs) (HasType.subst h2 _ _ hs.liftDefn)
  | .projNew (i := i) (st := st) h hr hsk hn ha => fun Δ σ hs => by
    obtain ⟨j, st0, hσ, hrok, hres⟩ := hs.resolve_scope hr rfl
    have g := HasType.subst h _ _ hs
    rw [memberTy_subst]
    rcases hσ with ⟨hσ, rfl⟩ | hσ <;>
      simp only [Tm.subst, Tm.substList_eq_map, hσ, List.nil_append] at g hres ⊢ <;>
      exact .projNew g (by rw [hres, hr]; rfl)
        (by rw [substList_getElem?, hsk]; rfl) (by rw [hypPositions_subst]; exact hn)
        (by rw [List.getElem?_map, ha]; rfl)
  | .projDefn (i := i) (st := st) h hr hsk => fun Δ σ hs => by
    obtain ⟨j, st0, hσ, hrok, hres⟩ := hs.resolve_scope hr rfl
    have g := HasType.subst h _ _ hs
    rw [Tm.recT_subst, hσ.ref_subst] at g
    rw [memberTy_subst, memberTy_subst]
    exact .projDefn g (by rw [hres, hr]; rfl) (by rw [substList_getElem?, hsk]; rfl)
  | .projFix (i := i) (st := st) h hr hsk hf => fun Δ σ hs => by
    obtain ⟨j, st0, hσ, hrok, hres⟩ := hs.resolve_scope hr rfl
    have g := HasType.subst h _ _ hs
    rw [Tm.recT_subst, hσ.ref_subst] at g
    rw [memberTy_subst]
    exact .projFix g (by rw [hres, hr]; rfl)
      (by rw [substList_getElem?, hsk]; rfl) (by rw [fixedAt_subst, hf]; rfl)
  | .recEta (a := a) (i := i) (st := st) (s := s) h hr => fun Δ σ hs => by
    obtain ⟨j, st0, hσ, hrok, hres⟩ := hs.resolve_scope hr rfl
    have g := HasType.subst h _ _ hs
    rw [Tm.recT_subst, hσ.ref_subst] at g
    have e : (Tm.new (.ref i st) ((hypPositions s).map (.proj a))).subst σ
        = .new (.ref j (st0 ++ Step.substList σ st))
            ((hypPositions (Entry.substList σ s)).map (.proj (a.subst σ))) := by
      rw [Tm.new_subst, hσ.ref_subst, List.map_map, hypPositions_subst]; rfl
    rw [e, Tm.recT_subst, hσ.ref_subst]
    exact .recEta g (by rw [hres, hr]; rfl)

theorem HasTypes.subst {Γ : Ctx} {ts Θ : List Tm} : HasTypes Γ ts Θ → ∀ (Δ : Ctx) (σ : Sb),
    SbOK Δ σ Γ → HasTypes Δ (ts.map (·.subst σ)) (teleSubst σ Θ)
  | .nil => fun _ _ _ => .nil
  | .cons h1 h2 => fun _ _ hs => by
    have ih2 := HasTypes.subst h2 _ _ hs
    rw [teleSubst_inst] at ih2
    exact .cons (HasType.subst h1 _ _ hs) ih2

theorem DefEqs.subst {Γ : Ctx} {ts ts' Θ : List Tm} : DefEqs Γ ts ts' Θ →
    ∀ (Δ : Ctx) (σ : Sb), SbOK Δ σ Γ →
    DefEqs Δ (ts.map (·.subst σ)) (ts'.map (·.subst σ)) (teleSubst σ Θ)
  | .nil => fun _ _ _ => .nil
  | .cons h1 h2 => fun _ _ hs => by
    have ih2 := DefEqs.subst h2 _ _ hs
    rw [teleSubst_inst] at ih2
    exact .cons (DefEq.subst h1 _ _ hs) ih2

theorem TeleSmall.subst {Γ : Ctx} {Θ : List Tm} {l : Lvl} : TeleSmall Γ Θ l →
    ∀ (Δ : Ctx) (σ : Sb), SbOK Δ σ Γ → TeleSmall Δ (teleSubst σ Θ) (l.subst σ)
  | .nil => fun _ _ _ => .nil
  | .cons h1 h2 => fun _ _ hs => by
    have ih2 := TeleSmall.subst h2 _ _ hs.liftHyp
    rw [Lvl.shift1_subst] at ih2
    exact .cons (HasType.subst h1 _ _ hs) ih2

theorem FixEq.subst {Γ : Ctx} {fs fs' : List Fix} : FixEq Γ fs fs' →
    ∀ (Δ : Ctx) (σ : Sb), SbOK Δ σ Γ → FixEq Δ (Fix.substList σ fs) (Fix.substList σ fs')
  | .nil => fun _ _ _ => .nil
  | .cons h1 h2 => fun _ _ hs => .cons (DefEq.subst h1 _ _ hs) (FixEq.subst h2 _ _ hs)

theorem SegArgs.subst {Γ : Ctx} {self : Nat → Tm} {fs : List Fix} {acc : List Sv}
    {s : Segment} {as : List Arg} : SegArgs Γ self fs acc s as →
    ∀ (Δ : Ctx) (σ : Sb), SbOK Δ σ Γ →
    SegArgs Δ (fun j => (self j).subst σ) (Fix.substList σ fs)
      (acc.map (Sv.subst σ)) (Entry.substList (Sb.liftN acc.length σ) s)
      (Arg.substList σ as)
  | .nil => fun _ _ _ => .nil
  | @SegArgs.hyp _ a acc A fs self s as h1 h2 h3 => fun _ σ hs => by
    have ih3 := SegArgs.subst h3 _ _ hs
    simp only [List.map_append, List.length_append, List.length_cons, List.length_nil,
      List.map_cons, List.map_nil, Sv.subst] at ih3
    have hA := Tm.subst_prepend_comm0 acc σ A
    refine .hyp (by have := HasType.subst h1 _ _ hs; rw [hA] at this; simpa using this) ?_ ?_
    · intro v hv
      rw [List.length_map, fixedAt_subst] at hv
      cases hf : fixedAt fs acc.length with
      | none => simp [hf] at hv
      | some v0 =>
        simp only [hf, Option.map_some, Option.some.injEq] at hv
        subst hv
        have := DefEq.subst (h2 v0 hf) _ _ hs
        rw [hA] at this
        simpa using this
    · simpa [Sb.liftN_succ] using ih3
  | .lvl hl h => fun _ _ hs => by
    have ih := SegArgs.subst h _ _ hs
    simp only [List.map_append, List.length_append, List.length_cons, List.length_nil,
      List.map_cons, List.map_nil, Sv.subst] at ih
    exact .lvl (LvWF.subst hs hl) (by simpa [Sb.liftN_succ] using ih)
  | @SegArgs.cstr _ acc c fs self s as hc h => fun _ _ hs => by
    have ih := SegArgs.subst h _ _ hs
    simp only [List.map_append, List.length_append, List.length_cons, List.length_nil,
      List.map_cons, List.map_nil, Sv.subst] at ih
    have hh := Holds.subst hs hc
    rw [Cstr.subst_prepend_comm0] at hh
    exact .cstr (by simpa using hh) (by simpa [Sb.liftN_succ, Tm.subst, Lvl.subst] using ih)
  | .defn (acc := acc) (t := t) h => fun _ σ hs => by
    have ih := SegArgs.subst h _ _ hs
    simp only [List.map_append, List.length_append, List.length_cons, List.length_nil,
      List.map_cons, List.map_nil, Sv.subst] at ih
    rw [Tm.subst_prepend_comm0 acc σ t] at ih
    exact .defn (by simpa [Sb.liftN_succ] using ih)
  | .decl hd h => fun _ _ hs => by
    have ih := SegArgs.subst h _ _ hs
    simp only [List.map_append, List.length_append, List.length_cons, List.length_nil,
      List.map_cons, List.map_nil, Sv.subst] at ih
    exact .decl (by rw [Entry.isOpaque_subst]; exact hd) (by simpa [Sb.liftN_succ] using ih)

theorem SegArgsEq.subst {Γ : Ctx} {self : Nat → Tm} {acc : List Sv}
    {s : Segment} {as as' : List Arg} : SegArgsEq Γ self acc s as as' →
    ∀ (Δ : Ctx) (σ : Sb), SbOK Δ σ Γ →
    SegArgsEq Δ (fun j => (self j).subst σ)
      (acc.map (Sv.subst σ)) (Entry.substList (Sb.liftN acc.length σ) s)
      (Arg.substList σ as) (Arg.substList σ as')
  | .nil => fun _ _ _ => .nil
  | @SegArgsEq.hyp _ a a' acc A self s as as' h1 h3 => fun _ σ hs => by
    have ih3 := SegArgsEq.subst h3 _ _ hs
    simp only [List.map_append, List.length_append, List.length_cons, List.length_nil,
      List.map_cons, List.map_nil, Sv.subst] at ih3
    have hA := Tm.subst_prepend_comm0 acc σ A
    exact .hyp (by have := DefEq.subst h1 _ _ hs; rw [hA] at this; simpa using this)
      (by simpa [Sb.liftN_succ] using ih3)
  | .lvl hl hl' heq h => fun _ _ hs => by
    have ih := SegArgsEq.subst h _ _ hs
    simp only [List.map_append, List.length_append, List.length_cons, List.length_nil,
      List.map_cons, List.map_nil, Sv.subst] at ih
    exact .lvl (LvWF.subst hs hl) (LvWF.subst hs hl') (LvEq.subst hs heq)
      (by simpa [Sb.liftN_succ] using ih)
  | .cstr h => fun _ _ hs => by
    have ih := SegArgsEq.subst h _ _ hs
    simp only [List.map_append, List.length_append, List.length_cons, List.length_nil,
      List.map_cons, List.map_nil, Sv.subst] at ih
    exact .cstr (by simpa [Sb.liftN_succ, Tm.subst, Lvl.subst] using ih)
  | .defn (acc := acc) (t := t) h => fun _ σ hs => by
    have ih := SegArgsEq.subst h _ _ hs
    simp only [List.map_append, List.length_append, List.length_cons, List.length_nil,
      List.map_cons, List.map_nil, Sv.subst] at ih
    rw [Tm.subst_prepend_comm0 acc σ t] at ih
    exact .defn (by simpa [Sb.liftN_succ] using ih)
  | .decl hd h => fun _ _ hs => by
    have ih := SegArgsEq.subst h _ _ hs
    simp only [List.map_append, List.length_append, List.length_cons, List.length_nil,
      List.map_cons, List.map_nil, Sv.subst] at ih
    exact .decl (by rw [Entry.isOpaque_subst]; exact hd) (by simpa [Sb.liftN_succ] using ih)

theorem RecForm.subst {Θ : Ctx} {f : Nat} {acc : List Sv} {s : Segment}
    {fs : List Fix} {l : Lvl} : RecForm Θ f acc s fs l →
    ∀ (Δ : Ctx) (σ : Sb), SbOK Δ (Sb.liftN f σ) Θ →
    RecForm Δ f (acc.map (Sv.subst (Sb.liftN f σ)))
      (Entry.substList (Sb.liftN acc.length σ) s) (Fix.substList σ fs) (l.subst σ)
  | .nil => fun _ _ _ => .nil
  | .fixed hf h1 h2 => fun _ _ hs => by
    have ih2 := RecForm.subst h2 _ _ hs
    have ih1 := HasType.subst h1 _ _ hs
    rw [Tm.shift_subst, Tm.subst_prepend_comm] at ih1
    simp only [List.map_append, List.length_append, List.length_cons, List.length_nil,
      List.map_cons, List.map_nil, Sv.subst, Tm.shift_subst, Sb.liftN_succ] at ih2
    exact .fixed (by rw [List.length_map, fixedAt_subst, hf]; rfl) ih1 ih2
  | .free (f := f) (acc := acc) (A := A) hf h1 h2 => fun _ σ hs => by
    have hs' := hs.lift (e := .hyp (Tm.subst (Sb.prepend acc f) A))
    rw [← Sb.liftN_succ] at hs'
    have ih2 := RecForm.subst h2 _ _ hs'
    have ih1 := HasType.subst h1 _ _ hs
    rw [Tm.subst_prepend_comm] at ih1
    simp only [Tm.subst, Lvl.shift_subst] at ih1
    simp only [List.map_append, List.length_append, List.length_cons, List.length_nil,
      List.map_cons, List.map_nil, Sb.liftN_succ, List.map_map, Function.comp_def,
      Sv.shift1_subst, List.length_map] at ih2
    refine .free (by rw [List.length_map, fixedAt_subst, hf]; rfl) ih1 ?_
    have e : ∀ τ : Sb, Sv.subst τ.lift (.v 0) = .v 0 := fun _ => rfl
    have e2 : Entry.subst (Sb.liftN f σ) (.hyp (Tm.subst (Sb.prepend acc f) A))
        = .hyp ((A.subst (Sb.liftN acc.length σ)).subst
            (Sb.prepend (acc.map (Sv.subst (Sb.liftN f σ))) f)) := by
      simp only [Entry.subst, Tm.subst_prepend_comm]
    rw [e, e2] at ih2
    simpa [List.map_map, Function.comp_def] using ih2
  | .defn h => fun _ _ hs => by
    have ih := RecForm.subst h _ _ hs
    simp only [List.map_append, List.length_append, List.length_cons, List.length_nil,
      List.map_cons, List.map_nil, Sv.subst, Tm.subst_prepend_comm, Sb.liftN_succ] at ih
    exact .defn ih

theorem ValidSegment.subst {Γ : Ctx} {s : Segment} : ValidSegment Γ s →
    ∀ (Δ : Ctx) (σ : Sb), SbOK Δ σ Γ → ValidSegment Δ (Entry.substList σ s)
  | .mk h => fun _ _ hs => .mk (ValidContext.subst h _ _ (hs.extend s))

theorem FieldsOK.subst {Γc : Ctx} {np j : Nat} {ix : List Tm} {l : Lvl}
    {fs : List Field} {tgt : List Tm} : FieldsOK Γc np j ix l fs tgt →
    ∀ (Δc : Ctx) (σ : Sb), SbOK Δc (Sb.liftN (j + (np + 1)) σ) Γc →
    FieldsOK Δc np j (teleSubst (Sb.liftN np σ) ix) (l.subst σ)
      (fieldsSubst (Sb.liftN (j + (np + 1)) σ) fs)
      (tgt.map (·.subst (Sb.liftN (fs.length + (j + (np + 1))) σ)))
  | .nil h hp => fun _ σ hs => by
    have h' := HasTypes.subst h _ _ hs
    have hix : teleSubst (Sb.liftN (j + (np + 1)) σ) (ixInCtor np j ix)
        = ixInCtor np j (teleSubst (Sb.liftN np σ) ix) := by
      rw [Sb.liftN_congr (show j + (np + 1) = np + 1 + j by omega), ixInCtor_subst]
    rw [hix] at h'
    refine .nil (by simpa using h') ?_
    intro e he
    simp only [List.length_nil, Nat.zero_add, List.mem_map] at he
    obtain ⟨e0, he0, rfl⟩ := he
    rw [Sb.liftN_congr (show j + (np + 1) = np + j + 1 by omega)]
    exact (hp e0 he0).subst _
  | .arg (A := A) (fs := fs') h hp hr => fun _ σ hs => by
    have h1 := HasType.subst h _ _ hs
    have hl : (l.shift (1 + np + j)).subst (Sb.liftN (j + (np + 1)) σ)
        = (l.subst σ).shift (1 + np + j) := by
      rw [Sb.liftN_congr (show j + (np + 1) = 1 + np + j by omega), Lvl.shift_subst]
    simp only [Tm.subst] at h1
    rw [hl] at h1
    have hs' := hs.lift (e := .hyp A)
    rw [← Sb.liftN_succ, Sb.liftN_congr (show j + (np + 1) + 1 = (j + 1) + (np + 1) by omega)]
      at hs'
    have ih := FieldsOK.subst hr _ _ hs'
    rw [Sb.liftN_congr (show j + 1 + (np + 1) = (j + (np + 1)) + 1 by omega), Sb.liftN_succ,
      Sb.liftN_congr (show fs'.length + (j + 1 + (np + 1))
        = (Field.arg A :: fs').length + (j + (np + 1)) by simp; omega)] at ih
    have hp' := hp.subst σ
    rw [Sb.liftN_congr (show np + j + 1 = j + (np + 1) by omega)] at hp'
    exact .arg h1 hp' ih
  | .recur (Δ := Δ) (es := es) (fs := fs') hts hpos hes hespos hr => fun _ σ hs => by
    have t1 := TeleSmall.subst hts _ _ hs
    have hl : (l.shift (1 + np + j)).subst (Sb.liftN (j + (np + 1)) σ)
        = (l.subst σ).shift (1 + np + j) := by
      rw [Sb.liftN_congr (show j + (np + 1) = 1 + np + j by omega), Lvl.shift_subst]
    rw [hl] at t1
    have hlen : (hyps Δ).length = Δ.length := List.length_map _
    have t3 := HasTypes.subst hes _ _ (hs.extend (hyps Δ))
    rw [hyps_subst, hlen] at t3
    have hix : teleSubst (Sb.liftN Δ.length (Sb.liftN (j + (np + 1)) σ))
          (ixInCtor np (j + Δ.length) ix)
        = ixInCtor np (j + Δ.length) (teleSubst (Sb.liftN np σ) ix) := by
      rw [Sb.liftN_add,
        Sb.liftN_congr (show Δ.length + (j + (np + 1)) = np + 1 + (j + Δ.length) by omega),
        ixInCtor_subst]
    rw [hix] at t3
    have hs' := hs.lift (e := .hyp (rawFieldTy np j (.recur Δ es)))
    have e2 : Entry.subst (Sb.liftN (j + (np + 1)) σ) (.hyp (rawFieldTy np j (.recur Δ es)))
        = .hyp (rawFieldTy np j (Field.subst (Sb.liftN (j + (np + 1)) σ) (.recur Δ es))) := by
      rw [rawFieldTy_subst]; rfl
    rw [e2, ← Sb.liftN_succ, Sb.liftN_congr (show j + (np + 1) + 1 = (j + 1) + (np + 1) by omega)]
      at hs'
    have ih := FieldsOK.subst hr _ _ hs'
    rw [Sb.liftN_congr (show j + 1 + (np + 1) = (j + (np + 1)) + 1 by omega), Sb.liftN_succ,
      Sb.liftN_congr (show fs'.length + (j + 1 + (np + 1))
        = (Field.recur Δ es :: fs').length + (j + (np + 1)) by simp; omega)] at ih
    refine .recur t1 ?_ (by rw [teleSubst_length]; exact t3) ?_ ih
    · intro m hm
      have hm' : m < Δ.length := by rwa [teleSubst_length] at hm
      have hg := teleSubst_getElem? (Sb.liftN (j + (np + 1)) σ) Δ m
      rw [List.getElem?_eq_getElem hm, List.getElem?_eq_getElem hm', Option.map_some,
        Option.some.injEq] at hg
      rw [hg, Sb.liftN_add, Sb.liftN_congr (show m + (j + (np + 1)) = np + j + m + 1 by omega)]
      exact (hpos m hm').subst _
    · intro e he
      rw [teleSubst_length]
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
      rw [Sb.liftN_add,
        Sb.liftN_congr (show Δ.length + (j + (np + 1)) = np + j + Δ.length + 1 by omega)]
      exact (hespos e0 he0).subst _

theorem DataOK.subst {Γ : Ctx} {ps ix : List Tm} {l : Lvl} {cs : List Ctor} :
    DataOK Γ ps ix l cs → ∀ (Δ : Ctx) (σ : Sb), SbOK Δ σ Γ →
    DataOK Δ (teleSubst σ ps) (teleSubst (Sb.liftN ps.length σ) ix)
      (l.subst σ) (cs.map (·.subst (Sb.liftN (ps.length + 1) σ)))
  | .mk h1 h2 hl hc => fun _ σ hs => by
    have v1 := ValidSegment.subst h1 _ _ hs
    rw [hyps_subst] at v1
    have hlen : (hyps ps).length = ps.length := List.length_map _
    have v2 := ValidSegment.subst h2 _ _ (hs.extend (hyps ps))
    rw [hyps_subst, hyps_subst, hlen] at v2
    refine .mk v1 v2 (LvWF.subst hs hl) ?_
    intro c' hc'
    obtain ⟨c, hc0, rfl⟩ := List.mem_map.mp hc'
    have hctor := hs.ctor ps ix l
    rw [show ps.length + 1 = 0 + (ps.length + 1) by omega] at hctor
    have f := FieldsOK.subst (hc c hc0) _ _ hctor
    simp only [Nat.zero_add] at f
    simp only [Ctor.subst, teleSubst_length, Sb.liftN_add]
    exact f

theorem RefOK.subst {Γ : Ctx} {i : Nat} {st : List Step} : RefOK Γ i st →
    ∀ (Δ : Ctx) (σ : Sb), SbOK Δ σ Γ →
    ValidContext Δ ∧ ∀ j st0, ScopeVal σ i j st0 → RefOK Δ j st0 →
      RefOK Δ j (st0 ++ Step.substList σ st)
  | .root hv _ => fun Δ σ hs =>
    ⟨ValidContext.subst hv _ _ hs, fun _ _ _ h0 => by simpa [Step.substList] using h0⟩
  | .step (i := i) (st := st) h hr hsa hj => fun Δ σ hs => by
    obtain ⟨hv, ih⟩ := RefOK.subst h _ _ hs
    refine ⟨hv, fun j st0 hσ h0 => ?_⟩
    obtain ⟨j', st0', hσ', -, hres⟩ := hs.resolve_scope hr rfl
    obtain ⟨rfl, rfl⟩ := hσ.unique hσ'
    have hsa' := SegArgs.subst hsa _ _ hs
    simp only [List.map_nil, List.length_nil, Sb.liftN_zero, hσ.ref_subst,
      Step.substList_append, Fix.substList, Step.substList, Step.subst] at hsa'
    rw [Step.substList_append, ← List.append_assoc]
    exact .step (ih j st0 hσ h0) (by rw [hres, hr]; rfl) (by simpa [List.append_assoc] using hsa')
      (by rw [substList_length]; exact hj)

theorem ValidContext.subst {Γ : Ctx} : ValidContext Γ → ∀ (Δ : Ctx) (σ : Sb),
    SbOK Δ σ Γ → ValidContext Δ
  | .nil => fun _ _ hs => by
    cases hs with
    | base hv _ => exact hv
  | .hyp h => fun _ _ hs => by
    cases hs with
    | base hv _ => exact hv
    | lift hs' => exact .hyp (IsType.subst h _ _ hs')
  | .defn h1 h2 => fun _ _ hs => by
    cases hs with
    | base hv _ => exact hv
    | lift hs' => exact .defn (IsType.subst h1 _ _ hs') (HasType.subst h2 _ _ hs')
  | .lvl h => fun _ _ hs => by
    cases hs with
    | base hv _ => exact hv
    | lift hs' => exact .lvl (ValidContext.subst h _ _ hs')
  | .cstr h hc => fun _ _ hs => by
    cases hs with
    | base hv _ => exact hv
    | lift hs' => exact .cstr (ValidContext.subst h _ _ hs') (CstrWF.subst hs' hc)
  | .data hv hd => fun _ _ hs => by
    cases hs with
    | base hv _ => exact hv
    | lift hs' => exact .data (ValidContext.subst hv _ _ hs') (DataOK.subst hd _ _ hs')
  | .seg hsg hr => fun _ _ hs => by
    cases hs with
    | base hv _ => exact hv
    | lift hs' =>
      exact .seg (ValidSegment.subst hsg _ _ hs') (fun h => by rw [isRecord_subst]; exact hr h)
end

end Unit.Kernel
