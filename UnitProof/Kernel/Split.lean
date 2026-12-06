module

public import UnitProof.Kernel.Data

/-!
# Presupposition for splits

UnitProof/Kernel/Split.lean -- ι for data types: a split at a constructor,
and the branch at the fields and the recursive results, have the motive at
the constructor.

## Main results

* `Unit.Kernel.DefEq.splitBeta_typed`: both sides of ι are typed.
-/

@[expose] public section

namespace Unit.Kernel

/-- the body of a product over a telescope that is a type is a type -/
theorem IsType.piTele_inv (M : ModelFacts) : ∀ (Θ : List Tm) {Γ : Ctx} {B : Tm},
    IsType Γ (Unit.Kernel.piTele Θ B) → Collapsed Γ ∨ IsType (Γ.extend (hyps Θ)) B
  | [], _, _, h => .inr (by simpa [Ctx.extend, hyps, Unit.Kernel.piTele] using h)
  | A :: Θ, Γ, B, h => by
    rcases M.piInv h with hc | ⟨_, hB⟩
    · exact .inl hc
    rcases IsType.piTele_inv M Θ hB with hc | hB'
    · exact .inl (hc.strip (fun _ h => by cases h))
    · exact .inr (by simpa [hyps, Ctx.extend_cons] using hB')

/-- the domain of the element of a split, at the indices -/
theorem splitDom_inst (D : Tm) (P ixs : List Tm) :
    (apps (D.shift ixs.length) (P.map (·.shift ixs.length) ++ vars ixs.length 0)).subst
        (Sb.prepend (ixs.map .t) 0) = apps D (P ++ ixs) := by
  rw [apps_subst, Tm.shift_subst_prepend _ (by simp), List.map_append, List.map_map,
    vars_subst_below 0 ixs]
  congr 2
  conv => rhs; rw [← List.map_id P]
  apply List.map_congr_left
  intro p _
  exact Tm.shift_subst_prepend _ (by simp) p

/-- a split as a product over its indices and its element -/
theorem splitTy_eq (D : Tm) (P ixT : List Tm) (C : Tm) :
    splitTy D P ixT C = piTele (ixT ++ [apps (D.shift ixT.length)
      (P.map (·.shift ixT.length) ++ vars ixT.length 0)]) C := by
  rw [piTele_append]; rfl

/-- the motive context as an extension by a telescope -/
theorem motiveCtx_eq (Γ : Ctx) (D : Tm) (P ixT : List Tm) :
    motiveCtx Γ D P ixT = Γ.extend (hyps (ixT ++ [apps (D.shift ixT.length)
      (P.map (·.shift ixT.length) ++ vars ixT.length 0)])) := by
  rw [hyps_append, Ctx.extend_append]; simp [motiveCtx, hyps, Ctx.extend]

/-- the target of a constructor is at the index telescope -/
theorem conTarget_typed (M : ModelFacts) {Γ : Ctx} {i : Nat} {st : List Step}
    {ps ix : List Tm} {l : Lvl} {cs : List Ctor} {n : Nat} {c : Ctor} {P as : List Tm}
    (h : RefOK Γ i st) (hr : resolve Γ i st = some (.data ps ix l cs)) (hc : cs[n]? = some c)
    (hP : HasTypes Γ P ps) (ha : HasTypes Γ as (conFieldTele (.ref i st) P c)) :
    HasTypes Γ (conTarget 0 (.ref i st) P c as) (ixInst P ix) := by
  have hv := RefOK.resolve_valid M h hr
  cases hv with
  | data _ hd =>
    obtain ⟨_, _, _, hcs⟩ := hd
    have hfo := hcs c (List.mem_of_getElem? hc)
    have hP' := HasTypes.length hP
    have ha' := HasTypes.length ha
    rw [conFieldTele_length] at ha'
    have ht := FieldsOK.target hfo
    have htg := HasTypes.subst ht _ _ (ctorSb_ok h hr hP ha)
    rw [Nat.zero_add, ← ha', ← hP', ixInCtor_ctorSb] at htg
    exact htg

/-- equal terms of a telescope extend equal substitutions -/
theorem SbEqv.ofDefEqs {Γ : Ctx} : ∀ {Θ ts ts' : List Tm} {vs ws : List Sv} {Δ : Ctx},
    SbEqv Γ (Sb.prepend vs 0) (Sb.prepend ws 0) Δ → DefEqs Γ ts ts' (teleSubst (Sb.prepend vs 0) Θ) →
    SbEqv Γ (Sb.prepend (vs ++ ts.map .t) 0) (Sb.prepend (ws ++ ts'.map .t) 0) (Δ.extend (hyps Θ))
  | [], ts, ts', vs, ws, Δ, heq, hd => by
    cases hd; simpa [Ctx.extend, hyps] using heq
  | A :: Θ, ts, ts', vs, ws, Δ, heq, hd => by
    simp only [teleSubst] at hd
    match hd with
    | .cons (t := t) (t' := t') hdq hrest =>
      rw [teleSubst_subst_of Θ (prepend_lift_comp vs 0 t)] at hrest
      have heq' : SbEqv Γ (Sb.prepend (vs ++ [.t t]) 0) (Sb.prepend (ws ++ [.t t']) 0) (.hyp A :: Δ) := by
        refine SbEqv.snoc heq (.inr (.inl ⟨A.rename (· + 1), by rw [Entry.rename_hyp]; rfl,
          by rw [Entry.rename_hyp]; rfl, ?_⟩))
        rw [Tm.var_subst_t (prepend_snoc_zero _ _), Tm.var_subst_t (prepend_snoc_zero _ _),
          Tm.rename_subst_shift (prepend_snoc_succ _ _)]
        exact hdq
      have := SbEqv.ofDefEqs heq' hrest
      simp only [hyps, List.map_cons, Ctx.extend_cons] at this ⊢
      simpa [List.append_assoc] using this

theorem vars_subst_prepend_left (as rv : List Tm) :
    (vars as.length rv.length).map (·.subst (Sb.prepend ((as ++ rv).map .t) 0)) = as := by
  apply List.ext_getElem (by simp [vars_length])
  intro q h1 h2
  simp only [vars, List.map_map, List.getElem_map, List.getElem_range, Function.comp_apply]
  apply Tm.var_subst_t
  simp only [Sb.prepend, List.length_map, List.length_append]
  simp only [List.length_map, List.length_range] at h1
  rw [if_pos (by omega), List.getD_eq_getElem?_getD, List.getElem?_map,
    show as.length + rv.length - 1 - (rv.length + as.length - 1 - q) = q by omega,
    List.getElem?_append_left h2]
  simp [List.getElem?_eq_getElem h2]

/-- the type of a branch, at fields and recursive results -/
theorem branchTy_inst (D : Tm) (P : List Tm) (C : Tm) (n : Nat) (c : Ctor) (as rv : List Tm)
    (ha : as.length = c.fields.length) (hr : rv.length = c.recFields.length) :
    (branchTy D P C n c).subst (Sb.prepend ((as ++ rv).map .t) 0)
      = motiveAt 0 C (conTarget 0 D P c as) (.con n as) := by
  have hv := vars_subst_prepend_left as rv
  rw [ha, hr] at hv
  have hl : ((as ++ rv).map Sv.t).length = c.fields.length + c.recFields.length := by simp [ha, hr]
  have e1 : (conTarget (c.fields.length + c.recFields.length) D P c
      (vars c.fields.length c.recFields.length)).map (·.subst (Sb.prepend ((as ++ rv).map .t) 0))
      = conTarget 0 D P c as := by
    simp only [conTarget, List.map_map]
    apply List.map_congr_left
    intro x _
    simp only [Function.comp_apply]
    rw [Tm.subst_subst, ctorSb, ctorSb, prepend_comp_prepend _ _ hl]
    have fD := Tm.shift_subst_prepend _ hl D
    have fP : ∀ p : Tm, (p.shift (c.fields.length + c.recFields.length)).subst
        (Sb.prepend ((as ++ rv).map .t) 0) = p := fun p => Tm.shift_subst_prepend _ hl p
    generalize Sb.prepend ((as ++ rv).map .t) 0 = σ at fD fP hv ⊢
    congr 2
    simp only [List.map_cons, List.map_append, List.map_map, Function.comp_def, Sv.subst, fD, fP,
      Tm.shift_zero]
    rw [← hv]; simp [List.map_map, Function.comp_def]
  have e2 : (Tm.con n (vars c.fields.length c.recFields.length)).subst
      (Sb.prepend ((as ++ rv).map .t) 0) = .con n as := by
    rw [Tm.con_subst, hv]
  unfold branchTy motiveAt
  rw [Tm.subst_prepend_prepend _ _ hl, ← e1, ← e2]
  simp [List.map_map, Function.comp_def, Sv.subst]

/-! ## The recursive results of a branch -/

theorem Tm.shift_eq_prepend (m : Nat) (t : Tm) : t.shift m = t.subst (Sb.prepend [] m) := by
  rw [prepend_nil, Tm.shift, Tm.rename_eq_subst]

theorem liftN_prepend_nil_comp (vs : List Sv) (m : Nat) {n : Nat} (hn : vs.length = n) :
    CompH (Sb.liftN n (Sb.prepend [] m)) (Sb.prepend vs 0) (Sb.prepend vs m) := by
  subst hn
  intro i
  rw [Sb.liftN_apply]
  by_cases h : i < vs.length
  · rw [if_pos h]; simp [Sv.subst, Sb.prepend, h]
  · rw [if_neg h]
    simp only [Sb.prepend, List.length_nil, Nat.not_lt_zero, if_false, Sv.rename, Sv.subst]
    rw [if_neg (by omega), if_neg h]
    congr 1; omega

/-- abstractions over a telescope -/
theorem HasType.lamsTele : ∀ (Θ : List Tm) {Γ : Ctx} {b T : Tm},
    ValidContext (Γ.extend (hyps Θ)) → HasType (Γ.extend (hyps Θ)) b T →
      HasType Γ (lams Θ.length b) (Unit.Kernel.piTele Θ T)
  | [], _, _, _, _, h => by simpa [Ctx.extend, hyps, lams, Unit.Kernel.piTele] using h
  | A :: Θ, Γ, b, T, hv, h => by
    simp only [hyps, List.map_cons, Ctx.extend_cons] at hv h
    rw [← hyps] at hv h
    have ih := HasType.lamsTele Θ hv h
    have hA : IsType Γ A := by
      cases hv.of_extend with
      | hyp hA => exact hA
    exact .lam hA ih

/-- **A recursive result of a branch is typed**: the split at the indices of
a recursive field, at the field applied to its telescope. -/
theorem recVal_typed (M : ModelFacts) {Γ : Ctx} {sp D C a : Tm} {P ixT Δ' es' : List Tm}
    (hsp : HasType Γ sp (splitTy D P ixT C))
    (hv : ValidContext (Γ.extend (hyps Δ')))
    (ha : HasType Γ a (Unit.Kernel.piTele Δ'
      (apps (D.shift Δ'.length) (P.map (·.shift Δ'.length) ++ es'))))
    (hB : IsType (Γ.extend (hyps Δ')) (apps (D.shift Δ'.length) (P.map (·.shift Δ'.length) ++ es')))
    (hes : HasTypes (Γ.extend (hyps Δ')) es' (teleSubst (Sb.prepend [] Δ'.length) ixT)) :
    HasType Γ (lams Δ'.length (apps (sp.shift Δ'.length)
        (es' ++ [apps (a.shift Δ'.length) (vars Δ'.length 0)])))
      (Unit.Kernel.piTele Δ' (motiveAt Δ'.length C es' (apps (a.shift Δ'.length) (vars Δ'.length 0)))) := by
  refine HasType.lamsTele Δ' hv ?_
  have hw := SbOK.weaken (hyps Δ') hv
  rw [hyps_length] at hw
  have hsp' := HasType.subst hsp _ _ hw
  rw [splitTy_subst, ← Tm.shift_eq_prepend, splitTy_eq] at hsp'
  have hx := HasType.appsVars M Δ' ha hB
  have hesl : es'.length = (teleSubst (Sb.prepend [] Δ'.length) ixT).length := HasTypes.length hes
  have hx' : HasType (Γ.extend (hyps Δ')) (apps (a.shift Δ'.length) (vars Δ'.length 0))
      ((apps ((D.subst (Sb.prepend [] Δ'.length)).shift (teleSubst (Sb.prepend [] Δ'.length) ixT).length)
        ((P.map (·.subst (Sb.prepend [] Δ'.length))).map
          (·.shift (teleSubst (Sb.prepend [] Δ'.length) ixT).length) ++
          vars (teleSubst (Sb.prepend [] Δ'.length) ixT).length 0)).subst (Sb.prepend (es'.map .t) 0)) := by
    rw [← hesl, splitDom_inst]
    simpa [← Tm.shift_eq_prepend] using hx
  have happ := HasType.appsTele hsp' (HasTypes.append hes (.cons hx' .nil))
  rw [Tm.subst_subst_of (liftN_prepend_nil_comp _ _ (by simp [hesl, teleSubst_length]))] at happ
  exact happ

/-! ## Telescopes, by position -/

theorem teleSubst_take : ∀ (σ : Sb) (Θ : List Tm) (j : Nat),
    teleSubst σ (Θ.take j) = (teleSubst σ Θ).take j
  | _, [], _ => by simp [teleSubst]
  | _, _ :: _, 0 => by simp [teleSubst]
  | σ, A :: Θ, j + 1 => by simp [teleSubst, teleSubst_take σ.lift Θ j]

theorem HasTypes.take : ∀ {Γ : Ctx} {ts Θ : List Tm}, HasTypes Γ ts Θ → ∀ j : Nat,
    HasTypes Γ (ts.take j) (Θ.take j)
  | _, [], _, .nil, _ => by simpa using HasTypes.nil
  | _, _ :: _, _, .cons _ _, 0 => by simpa using HasTypes.nil
  | _, _ :: _, _ :: Θ, .cons h hs, j + 1 => by
    simp only [List.take_succ_cons]
    refine .cons h ?_
    rw [teleSubst_take]
    exact HasTypes.take hs j

/-- a term of a telescope, at its type at the earlier terms -/
theorem HasTypes.get {Γ : Ctx} : ∀ {Θ ts : List Tm} {vs : List Sv},
    HasTypes Γ ts (teleSubst (Sb.prepend vs 0) Θ) → ∀ (j : Nat) (h : j < ts.length) (hΘ : j < Θ.length),
      HasType Γ ts[j] (Θ[j].subst (Sb.prepend (vs ++ (ts.take j).map .t) 0))
  | [], _, _, _, _, _, hΘ => absurd hΘ (by simp)
  | A :: Θ, ts, vs, hts, j, h, hΘ => by
    simp only [teleSubst] at hts
    match ts, hts, j with
    | _ :: _, .cons (t := t) ht _, 0 => simpa using ht
    | _ :: _, .cons (t := t) (ts := ts') _ hrest, j + 1 =>
      rw [teleSubst_subst_of Θ (prepend_lift_comp vs 0 t)] at hrest
      have := HasTypes.get hrest j (by simpa using h) (by simpa using hΘ)
      simpa [List.append_assoc] using this

/-- a substitution under the hypotheses of a telescope -/
theorem SbOK.liftTele {Δ : Ctx} {σ : Sb} {Γ : Ctx} (hs : SbOK Δ σ Γ) : ∀ Θ : List Tm,
    SbOK (Δ.extend (hyps (teleSubst σ Θ))) (Sb.liftN Θ.length σ) (Γ.extend (hyps Θ))
  | [] => by simpa [Ctx.extend, hyps, teleSubst, Sb.liftN_zero] using hs
  | A :: Θ => by
    have h1 : SbOK (.hyp (A.subst σ) :: Δ) σ.lift (.hyp A :: Γ) := by
      simpa [Entry.subst] using (SbOK.lift (e := .hyp A) hs)
    have := SbOK.liftTele h1 Θ
    simp only [teleSubst, hyps, List.map_cons, Ctx.extend_cons, List.length_cons]
    rw [← Sb.liftN_lift]
    simpa [hyps] using this

/-! ## Recursive fields, by position -/

theorem recFieldsFrom_mem : ∀ {k : Nat} {fs : List Field} {j : Nat} {Δ es : List Tm},
    (j, Δ, es) ∈ recFieldsFrom k fs → ∃ q, j = k + q ∧ fs[q]? = some (.recur Δ es)
  | _, [], _, _, _, h => by simp [recFieldsFrom] at h
  | k, .arg _ :: fs, j, Δ, es, h => by
    simp only [recFieldsFrom] at h
    obtain ⟨q, rfl, hq⟩ := recFieldsFrom_mem h
    exact ⟨q + 1, by omega, by simpa using hq⟩
  | k, .recur Δ0 es0 :: fs, j, Δ, es, h => by
    simp only [recFieldsFrom, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | h
    · exact ⟨0, by omega, rfl⟩
    · obtain ⟨q, rfl, hq⟩ := recFieldsFrom_mem h
      exact ⟨q + 1, by omega, by simpa using hq⟩

theorem rawFieldTeleFrom_take : ∀ (np j : Nat) (fs : List Field) (q : Nat),
    (rawFieldTeleFrom np j fs).take q = rawFieldTeleFrom np j (fs.take q)
  | _, _, [], _ => by simp [rawFieldTeleFrom]
  | _, _, _ :: _, 0 => by simp [rawFieldTeleFrom]
  | np, j, f :: fs, q + 1 => by
    simp [rawFieldTeleFrom, rawFieldTeleFrom_take np (j + 1) fs q]

theorem rawFieldTeleFrom_getElem? : ∀ (np j : Nat) (fs : List Field) (q : Nat),
    (rawFieldTeleFrom np j fs)[q]? = fs[q]?.map (rawFieldTy np (j + q))
  | _, _, [], _ => by simp [rawFieldTeleFrom]
  | _, _, _ :: _, 0 => by simp [rawFieldTeleFrom]
  | np, j, f :: fs, q + 1 => by
    simp only [rawFieldTeleFrom, List.getElem?_cons_succ, rawFieldTeleFrom_getElem? np (j + 1) fs q]
    congr 2; omega

/-- the premises of a recursive field at a position -/
theorem FieldsOK.at : ∀ {Γc : Ctx} {np j : Nat} {ix : List Tm} {l : Lvl} {fs : List Field}
    {tgt : List Tm}, FieldsOK Γc np j ix l fs tgt → ∀ {q : Nat} {Δ es : List Tm},
    fs[q]? = some (.recur Δ es) →
    ∃ lv, TeleSmall (Γc.extend (hyps (rawFieldTeleFrom np j (fs.take q)))) Δ lv ∧
      HasTypes ((Γc.extend (hyps (rawFieldTeleFrom np j (fs.take q)))).extend (hyps Δ)) es
        (ixInCtor np (j + q + Δ.length) ix)
  | _, _, _, _, _, _, _, .nil _ _, _, _, _, hq => by simp at hq
  | _, _, j, _, _, _, _, .arg (A := A) _ _ h, q, Δ, es, hq => by
    cases q with
    | zero => simp at hq
    | succ q =>
      obtain ⟨lv, h1, h2⟩ := FieldsOK.at h (q := q) (by simpa using hq)
      refine ⟨lv, ?_, ?_⟩
      · simpa [rawFieldTeleFrom, hyps, Ctx.extend_cons, rawFieldTy] using h1
      · rw [show j + (q + 1) = j + 1 + q by omega]
        simpa [rawFieldTeleFrom, hyps, Ctx.extend_cons, rawFieldTy] using h2
  | _, _, j, _, _, _, _, .recur (Δ := Δ0) (es := es0) hT _ hes _ h, q, Δ, es, hq => by
    cases q with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Field.recur.injEq] at hq
      obtain ⟨rfl, rfl⟩ := hq
      exact ⟨_, by simpa [rawFieldTeleFrom, hyps, Ctx.extend] using hT,
        by simpa [rawFieldTeleFrom, hyps, Ctx.extend] using hes⟩
    | succ q =>
      obtain ⟨lv, h1, h2⟩ := FieldsOK.at h (q := q) (by simpa using hq)
      refine ⟨lv, ?_, ?_⟩
      · simpa [rawFieldTeleFrom, hyps, Ctx.extend_cons] using h1
      · rw [show j + (q + 1) = j + 1 + q by omega]
        simpa [rawFieldTeleFrom, hyps, Ctx.extend_cons] using h2

/-! ## Instantiating a recursive field -/

theorem prepend_lt (vs : List Sv) (k i : Nat) (h : i < vs.length) :
    Sb.prepend vs k i = vs[vs.length - 1 - i] := by
  simp only [Sb.prepend, if_pos h]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  rfl

theorem prepend_lt' (vs : List Sv) (k i p : Nat) (hp : p = vs.length - 1 - i) (hi : i < vs.length) :
    Sb.prepend vs k i = vs[p]'(by omega) := by
  subst hp; exact prepend_lt vs k i hi

theorem prepend_ge (vs : List Sv) (k i : Nat) (h : vs.length ≤ i) :
    Sb.prepend vs k i = .v (i - vs.length + k) := by
  simp only [Sb.prepend]
  rw [if_neg (by omega)]

/-- the type of a recursive field, at the data type, the parameters and the
earlier fields -/
theorem recFieldTy_inst (D : Tm) (P as : List Tm) (j : Nat) (Δ es : List Tm) (hj : j ≤ as.length) :
    (rawFieldTy P.length j (.recur Δ es)).subst (ctorSb 0 D P (as.take j))
      = Unit.Kernel.piTele (teleSubst (ctorSb 0 D P (as.take j)) Δ)
          (apps (D.shift Δ.length) (P.map (·.shift Δ.length) ++
            es.map (·.subst ((ctorSb 0 D P (as.take j)).liftN Δ.length)))) := by
  have hlen : ([Sv.t D] ++ P.map Sv.t ++ (as.take j).map Sv.t).length = 1 + P.length + j := by
    simp; omega
  unfold rawFieldTy paramVars
  rw [piTele_subst, apps_subst, List.map_append]
  congr 2
  · apply Tm.var_subst_t
    rw [Sb.liftN_apply, if_neg (by omega), ctorSb_zero,
      prepend_lt' _ _ _ 0 (by rw [hlen]; omega) (by rw [hlen]; omega)]
    simp [Sv.rename, Tm.shift]
  · congr 1
    apply List.ext_getElem (by simp [vars_length])
    intro q h1 h2
    simp only [vars, List.length_map, List.length_range] at h1
    simp only [vars, List.map_map, List.getElem_map, List.getElem_range, Function.comp_apply]
    apply Tm.var_subst_t
    rw [Sb.liftN_apply, if_neg (by omega), ctorSb_zero,
      prepend_lt' _ _ _ (q + 1) (by rw [hlen]; omega) (by rw [hlen]; omega)]
    simp only [List.singleton_append, List.cons_append, List.getElem_cons_succ]
    rw [List.getElem_append_left (by simp; omega)]
    simp [Sv.rename, Tm.shift]

/-- the index telescope seen after a recursive field's telescope, at the
earlier fields -/
theorem ixInCtor_lift (D : Tm) (P as : List Tm) (j m : Nat) (ix : List Tm) (hj : j ≤ as.length) :
    teleSubst (Sb.liftN m (ctorSb 0 D P (as.take j))) (ixInCtor P.length (j + m) ix)
      = teleSubst (Sb.prepend [] m) (ixInst P ix) := by
  have hlen : ([Sv.t D] ++ P.map Sv.t ++ (as.take j).map Sv.t).length = 1 + P.length + j := by
    simp; omega
  rw [ixInCtor, ixInst, teleSubst_subst_of ix (CompH.comp _ _),
    teleSubst_subst_of ix (CompH.comp (Sb.prepend (P.map .t) 0) (Sb.prepend [] m))]
  congr 1
  funext i
  simp only [Sb.comp, Sb.ren, Sv.subst]
  by_cases h : i < P.length
  · rw [if_pos h, Sb.liftN_apply, if_neg (by omega), ctorSb_zero,
      prepend_lt' _ _ _ ((P.length - 1 - i) + 1) (by rw [hlen]; omega) (by rw [hlen]; omega),
      prepend_lt' _ _ _ (P.length - 1 - i) (by simp) (by simp; omega)]
    simp only [List.singleton_append, List.cons_append, List.getElem_cons_succ]
    rw [List.getElem_append_left (by simp; omega)]
    simp [Sv.rename, Sv.subst, prepend_nil, Tm.rename_eq_subst]
  · rw [if_neg h, Sb.liftN_apply, if_neg (by omega), ctorSb_zero,
      prepend_ge _ _ _ (by rw [hlen]; omega), prepend_ge _ _ _ (by simp; omega)]
    simp only [hlen, List.length_map, Sv.rename, Sv.subst, prepend_nil, Sb.ren]
    congr 1; omega

theorem prepend_comp_prepend_lift (vs vals : List Sv) {o : Nat} (ho : vals.length = o) (m : Nat) :
    Sb.comp (Sb.prepend vs (o + m)) (Sb.liftN m (Sb.prepend vals 0))
      = Sb.prepend (vs.map (Sv.subst (Sb.liftN m (Sb.prepend vals 0)))) m := by
  funext i
  by_cases h : i < vs.length
  · rw [Sb.comp, prepend_lt _ _ _ h, prepend_lt _ _ _ (by simp; omega)]; simp
  · rw [Sb.comp, prepend_ge _ _ _ (by omega), prepend_ge _ _ _ (by simp; omega)]
    simp only [Sv.subst, List.length_map]
    rw [Sb.liftN_apply, if_neg (by omega), prepend_ge _ _ _ (by omega)]
    simp only [Sv.rename]; congr 1; omega

/-- the substitution of a recursive field's scope, at the fields and the
earlier recursive results, is the substitution at the earlier fields -/
theorem recCtorSb_comp (D : Tm) (P as rvp : List Tm) (r j : Nat) (hr : rvp.length = r)
    (hj : j < as.length) :
    CompH (ctorSb (as.length + r) D P ((List.range j).map fun j' => .var (r + as.length - 1 - j')))
      (Sb.prepend ((as ++ rvp).map .t) 0) (ctorSb 0 D P (as.take j)) := by
  intro i
  have hl : ((as ++ rvp).map Sv.t).length = as.length + r := by simp [hr]
  have fD := Tm.shift_subst_prepend _ hl D
  have fP : ∀ p : Tm, (p.shift (as.length + r)).subst (Sb.prepend ((as ++ rvp).map .t) 0) = p :=
    fun p => Tm.shift_subst_prepend _ hl p
  have fV : ∀ q (hq : q < j), (Tm.var (r + as.length - 1 - q)).subst (Sb.prepend ((as ++ rvp).map .t) 0)
      = (as.take j)[q]'(by simp; omega) := by
    intro q hq
    apply Tm.var_subst_t
    rw [prepend_lt' _ _ _ q (by simp [hr]; omega) (by simp [hr]; omega)]
    simp only [List.map_append]
    rw [List.getElem_append_left (by simp; omega)]
    simp
  rw [show (ctorSb (as.length + r) D P ((List.range j).map fun j' => .var (r + as.length - 1 - j'))) i
      = Sb.prepend _ (as.length + r) i from rfl]
  rw [← Sb.comp, prepend_comp_prepend _ _ hl, ctorSb_zero]
  generalize Sb.prepend ((as ++ rvp).map .t) 0 = τ at fD fP fV
  congr 1
  simp only [List.map_cons, List.map_append, List.map_map, Function.comp_def, Sv.subst, fD, fP,
    List.singleton_append, List.cons_append, List.nil_append]
  congr 2
  apply List.ext_getElem (by simp; omega)
  intro q h1 h2
  simp only [List.length_map, List.length_range] at h1
  simp only [List.getElem_map, List.getElem_range]
  rw [fV q h1]

/-- the type of a recursive result, at the fields and the earlier results -/
theorem recTeleHead_inst (D : Tm) (P : List Tm) (C : Tm) (as rvp : List Tm) (r j : Nat)
    (Δ es : List Tm) (hr : rvp.length = r) (hj : j < as.length) :
    (Unit.Kernel.piTele
      (teleSubst (ctorSb (as.length + r) D P ((List.range j).map fun j' => .var (r + as.length - 1 - j'))) Δ)
      (motiveAt (as.length + r + Δ.length) C
        (es.map (·.subst ((ctorSb (as.length + r) D P
          ((List.range j).map fun j' => .var (r + as.length - 1 - j'))).liftN Δ.length)))
        (apps (.var (Δ.length + r + as.length - 1 - j)) (vars Δ.length 0)))).subst
        (Sb.prepend ((as ++ rvp).map .t) 0)
    = Unit.Kernel.piTele (teleSubst (ctorSb 0 D P (as.take j)) Δ)
        (motiveAt Δ.length C (es.map (·.subst ((ctorSb 0 D P (as.take j)).liftN Δ.length)))
          (apps (as[j].shift Δ.length) (vars Δ.length 0))) := by
  have hcomp := recCtorSb_comp D P as rvp r j hr hj
  have hl : ((as ++ rvp).map Sv.t).length = as.length + r := by simp [hr]
  have fvar : (Tm.var (Δ.length + r + as.length - 1 - j)).subst
      (Sb.liftN Δ.length (Sb.prepend ((as ++ rvp).map .t) 0)) = as[j].shift Δ.length := by
    apply Tm.var_subst_t
    rw [Sb.liftN_apply, if_neg (by omega),
      prepend_lt' _ _ _ j (by simp [hr]; omega) (by simp [hr]; omega)]
    simp only [List.map_append]
    rw [List.getElem_append_left (by simp; omega)]
    simp [Sv.rename, Tm.shift]
  rw [piTele_subst, teleSubst_subst_of Δ hcomp, teleSubst_length]
  congr 1
  unfold motiveAt
  rw [Tm.subst_subst, prepend_comp_prepend_lift _ _ hl]
  generalize Sb.prepend ((as ++ rvp).map .t) 0 = τ at hcomp fvar
  congr 2
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, Function.comp_def, Sv.subst]
  congr 1
  · apply List.map_congr_left; intro e _
    rw [Tm.subst_subst_of (hcomp.liftN Δ.length)]
  · rw [apps_subst, vars_subst _ (by omega), fvar]

/-! ## The recursive results of a branch are typed -/

/-- the recursive result for a recursive field -/
def recVal (D : Tm) (P : List Tm) (sp : Tm) (as : List Tm) (x : Nat × List Tm × List Tm) : Tm :=
  lams x.2.1.length (apps (sp.shift x.2.1.length)
    (x.2.2.map (·.subst ((ctorSb 0 D P (as.take x.1)).liftN x.2.1.length)) ++
      [apps ((as.getD x.1 (.U .zero)).shift x.2.1.length) (vars x.2.1.length 0)]))

theorem recVals_eq (D : Tm) (P : List Tm) (c : Ctor) (sp : Tm) (as : List Tm) :
    recVals D P c sp as = c.recFields.map (recVal D P sp as) := by
  unfold recVals
  apply List.map_congr_left
  rintro ⟨j, Δ, es⟩ _
  rfl

/-- **The recursive results of a branch are typed**, walking along the
recursive fields. -/
theorem recVals_walk (M : ModelFacts) {Γ : Ctx} {i : Nat} {st : List Step} {ps ix : List Tm}
    {l : Lvl} {cs : List Ctor} {n : Nat} {c : Ctor} {P as : List Tm} {C : Tm} {bs : List Br}
    (hsp : HasType Γ (.split bs) (splitTy (.ref i st) P (ixInst P ix) C))
    (hrok : RefOK Γ i st) (hr : resolve Γ i st = some (.data ps ix l cs)) (hc : cs[n]? = some c)
    (hP : HasTypes Γ P ps) (has : HasTypes Γ as (conFieldTele (.ref i st) P c)) :
    ∀ (L : List (Nat × List Tm × List Tm)) (r : Nat) (rvp : List Tm), (∀ x ∈ L, x ∈ c.recFields) →
      rvp.length = r →
      HasTypes Γ (L.map (recVal (.ref i st) P (.split bs) as))
        (teleSubst (Sb.prepend ((as ++ rvp).map .t) 0) (recTeleFrom (.ref i st) P C c.fields.length r L))
  | [], _, _, _, _ => by simp only [recTeleFrom, teleSubst, List.map_nil]; exact .nil
  | (j, Δ, es) :: L, r, rvp, hL, hrl => by
    have hv := hrok.valid
    have hP' : P.length = ps.length := HasTypes.length hP
    have hal : as.length = c.fields.length := by
      have := HasTypes.length has; rwa [conFieldTele_length] at this
    simp only [recTeleFrom, teleSubst, List.map_cons]
    refine .cons ?_ ?_
    · have hvd := RefOK.resolve_valid M hrok hr
      cases hvd with
      | data _ hdata =>
      have hfo : FieldsOK (ctorCtx Γ ps ix l) ps.length 0 ix l c.fields c.target := by
        obtain ⟨_, _, _, hcs⟩ := hdata; exact hcs c (List.mem_of_getElem? hc)
      obtain ⟨hvix, _⟩ := DataOK.appsVars M hdata
      have hvF := FieldsOK.valid M hdata hfo [] (by simp [Ctx.extend, hyps]) rfl rfl rfl hvix.of_extend
      obtain ⟨q, hjq, hq⟩ := recFieldsFrom_mem (hL _ List.mem_cons_self)
      simp only [Nat.zero_add] at hjq
      rw [← hjq] at hq
      have hjlt : j < c.fields.length := (List.getElem?_eq_some_iff.mp hq).1
      obtain ⟨lv, hT, hes⟩ := FieldsOK.at hfo hq
      have has0 := has
      rw [conFieldTele_eq, hP'] at has0
      have hraw : (rawFieldTele ps.length c.fields).take j = rawFieldTeleFrom ps.length 0 (c.fields.take j) := by
        rw [rawFieldTele, rawFieldTeleFrom_take]
      have hasj := HasTypes.take has0 j
      rw [← teleSubst_take, hraw] at hasj
      have hσj := SbOK.tele hv (ctorSb_base hrok hr hP) hasj
      rw [← ctorSb_zero] at hσj
      have hlraw : (rawFieldTele ps.length c.fields).length = c.fields.length := by
        rw [rawFieldTele, rawFieldTeleFrom_length]
      have hlraw' : (rawFieldTeleFrom ps.length 0 c.fields).length = c.fields.length :=
        rawFieldTeleFrom_length _ _ _
      have hrj : (rawFieldTele ps.length c.fields)[j]'(by rw [hlraw]; exact hjlt)
          = rawFieldTy ps.length j (.recur Δ es) := by
        have := rawFieldTeleFrom_getElem? ps.length 0 c.fields j
        rw [hq, List.getElem?_eq_getElem (by first | rw [hlraw']; exact hjlt | rw [hlraw]; exact hjlt)] at this
        simpa [rawFieldTele] using this
      have haj := HasTypes.get has0 j (by omega) (by first | rw [hlraw]; exact hjlt | rw [hlraw']; exact hjlt)
      rw [hrj, ← ctorSb_zero, ← hP', recFieldTy_inst _ _ _ _ _ _ (by omega)] at haj
      have hAj : IsType Γ (Unit.Kernel.piTele (teleSubst (ctorSb 0 (.ref i st) P (as.take j)) Δ)
          (apps ((Tm.ref i st).shift Δ.length) (P.map (·.shift Δ.length) ++
            es.map (·.subst ((ctorSb 0 (.ref i st) P (as.take j)).liftN Δ.length))))) := by
        have hvj0 := hvF.extend_succ (p := j) (by simp [hyps, hlraw']; exact hjlt)
        have hvj : ValidContext (.hyp (rawFieldTy ps.length j (.recur Δ es)) ::
            (ctorCtx Γ ps ix l).extend (hyps (rawFieldTeleFrom ps.length 0 (c.fields.take j)))) := by
          have e1 : (hyps (rawFieldTeleFrom ps.length 0 c.fields)).take j
              = hyps (rawFieldTeleFrom ps.length 0 (c.fields.take j)) := by
            have h2 := hraw; simp only [rawFieldTele] at h2
            simp only [hyps, ← List.map_take, h2]
          rw [e1] at hvj0
          have hrj' := hrj; simp only [rawFieldTele] at hrj'
          simpa [hyps, hrj'] using hvj0
        cases hvj with
        | hyp hA =>
          have := IsType.subst hA _ _ hσj
          rw [← hP', recFieldTy_inst _ _ _ _ _ _ (by omega)] at this
          exact this
      rcases IsType.piTele_inv M _ hAj with hcol | hB
      · exact hcol.hasType
      have hesub := HasTypes.subst hes _ _ (SbOK.liftTele hσj Δ)
      rw [Nat.zero_add, ← hP', ixInCtor_lift _ _ _ _ _ _ (by omega)] at hesub
      have hm : (teleSubst (ctorSb 0 (.ref i st) P (as.take j)) Δ).length = Δ.length := teleSubst_length _ _
      have key := recVal_typed M hsp hB.valid (by rw [hm]; exact haj) (by rw [hm]; exact hB)
        (by rw [hm]; exact hesub)
      rw [hm] at key
      rw [← hal, recTeleHead_inst _ _ _ _ _ _ _ _ _ hrl (by omega)]
      simp only [recVal, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show j < as.length by omega),
        Option.getD_some]
      exact key
    · rw [teleSubst_subst_of _ (prepend_lift_comp _ 0 _)]
      have := recVals_walk M hsp hrok hr hc hP has L (r + 1) (rvp ++ [recVal (.ref i st) P (.split bs) as (j, Δ, es)])
        (fun x hx => hL x (List.mem_cons_of_mem _ hx)) (by simp [hrl])
      simpa [List.append_assoc] using this

/-! ## ι for splits -/

/-- **ι for data types is typed**: the split at a constructor and the branch
at its fields and recursive results have the motive at the constructor. -/
theorem DefEq.splitBeta_typed (M : ModelFacts) {Γ : Ctx} {bs : List Br} {i : Nat} {st : List Step}
    {P ixs as : List Tm} {ps ix : List Tm} {l : Lvl} {cs : List Ctor} {C b : Tm} {c : Ctor}
    {n nb : Nat}
    (h1 : HasType Γ (.split bs) (splitTy (.ref i st) P (ixInst P ix) C))
    (hr : resolve Γ i st = some (.data ps ix l cs)) (hP : HasTypes Γ P ps)
    (hc : cs[n]? = some c) (hb : bs[n]? = some (Br.mk nb b))
    (hcon : HasType Γ (.con n as) (apps (.ref i st) (P ++ ixs))) (hixs : ixs.length = ix.length)
    (has : as.length = c.fields.length)
    (hsT : IsType Γ (splitTy (.ref i st) P (ixInst P ix) C)) :
    HasType Γ (apps (.split bs) (ixs ++ [.con n as])) (motiveAt 0 C ixs (.con n as)) ∧
    HasType Γ (b.subst (Sb.prepend ((as ++ recVals (.ref i st) P c (.split bs) as).map .t) 0))
      (motiveAt 0 C ixs (.con n as)) ∧
    IsType Γ (motiveAt 0 C ixs (.con n as)) := by
  have hv := h1.valid
  rcases M.conInv hcon hr hc hP hixs with hcol | ⟨hrok, has', hixT, hdq⟩
  · exact ⟨hcol.hasType, hcol.hasType, hcol.isType⟩
  have htgT := conTarget_typed M hrok hr hc hP has'
  have htl : (conTarget 0 (.ref i st) P c as).length = (ixInst P ix).length := HasTypes.length htgT
  have hP' := HasTypes.length hP
  -- the constructor at its target
  have hD : HasType Γ (.ref i st) (dataTy ps ix l) := .ref hrok hr rfl
  rw [dataTy_eq] at hD
  have heqD := DefEq.appsTele (.refl hD) (DefEqs.append (DefEqs.refl hP) hdq)
  rw [U_shift_subst l _ (by simp [hP', htl, ixInst, teleSubst_length])] at heqD
  have hcon' : HasType Γ (.con n as) (apps (.ref i st) (P ++ conTarget 0 (.ref i st) P c as)) :=
    .conv hcon (.symm (.univ heqD))
  -- the motive context, at indices and an element
  have edom : ∀ xs : List Tm, xs.length = (ixInst P ix).length →
      (apps ((Tm.ref i st).shift (ixInst P ix).length)
        (P.map (·.shift (ixInst P ix).length) ++ vars (ixInst P ix).length 0)).subst
        (Sb.prepend (xs.map .t) 0) = apps (.ref i st) (P ++ xs) := by
    intro xs hx; rw [← hx]; exact splitDom_inst _ _ _
  have hts : ∀ xs, HasTypes Γ xs (ixInst P ix) →
      HasType Γ (.con n as) (apps (.ref i st) (P ++ xs)) →
      HasTypes Γ (xs ++ [Tm.con n as]) (ixInst P ix ++ [apps ((Tm.ref i st).shift (ixInst P ix).length)
        (P.map (·.shift (ixInst P ix).length) ++ vars (ixInst P ix).length 0)]) := by
    intro xs hxs hx
    refine HasTypes.append hxs ?_
    simp only [teleSubst]
    rw [edom xs (HasTypes.length hxs)]
    exact .cons hx .nil
  have hbase : SbOK Γ (Sb.prepend [] 0) Γ := by rw [prepend_nil_id]; exact SbOK.id hv
  have hσ : ∀ xs, HasTypes Γ xs (ixInst P ix) →
      HasType Γ (.con n as) (apps (.ref i st) (P ++ xs)) →
      SbOK Γ (Sb.prepend ((xs ++ [Tm.con n as]).map .t) 0)
        (Γ.extend (hyps (ixInst P ix ++ [apps ((Tm.ref i st).shift (ixInst P ix).length)
          (P.map (·.shift (ixInst P ix).length) ++ vars (ixInst P ix).length 0)]))) := by
    intro xs hxs hx
    have := SbOK.tele hv hbase (by rw [prepend_nil_id, teleSubst_sbId]; exact hts xs hxs hx)
    simpa using this
  have h1' := h1
  rw [splitTy_eq] at hsT h1'
  rcases IsType.piTele_inv M _ hsT with hcol | hC
  · exact ⟨hcol.hasType, hcol.hasType, hcol.isType⟩
  have g1 := HasType.appsTele h1' (hts ixs hixT hcon)
  have g3 := IsType.subst hC Γ _ (hσ ixs hixT hcon)
  refine ⟨g1, ?_, g3⟩
  -- the branch
  rcases M.splitInv h1 hr hP with hcol | hB
  · exact hcol.hasType
  have hb' := hB n c nb b hc hb
  have hrv := recVals_walk M h1 hrok hr hc hP has' c.recFields 0 [] (fun _ h => h) rfl
  rw [← recVals_eq] at hrv
  simp only [List.append_nil] at hrv
  have hall := HasTypes.append has' hrv
  have hσb := SbOK.tele hv hbase (by rw [prepend_nil_id, teleSubst_sbId]; exact hall)
  simp only [List.nil_append] at hσb
  have hbs := HasType.subst hb' Γ _ hσb
  rw [branchTy_inst _ _ _ _ _ _ _ has (by simp [recVals_eq])] at hbs
  have hd : DefEqs Γ (conTarget 0 (.ref i st) P c as ++ [Tm.con n as]) (ixs ++ [Tm.con n as])
      (teleSubst (Sb.prepend [] 0) (ixInst P ix ++ [apps ((Tm.ref i st).shift (ixInst P ix).length)
          (P.map (·.shift (ixInst P ix).length) ++ vars (ixInst P ix).length 0)])) := by
    rw [prepend_nil_id, teleSubst_sbId]
    refine DefEqs.append hdq ?_
    simp only [teleSubst]
    rw [edom _ htl]
    exact .cons (.refl hcon') .nil
  have heqv := SbEqv.ofDefEqs (Δ := Γ) (vs := []) (ws := []) (fun _ _ _ => .inl rfl) hd
  simp only [List.nil_append] at heqv
  have hT := M.funct (hσ _ htgT hcon') heqv hC
  exact .conv hbs hT

end Unit.Kernel
