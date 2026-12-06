module

public import UnitProof.Kernel.Records

/-!
# Presupposition for data types

UnitProof/Kernel/Data.lean -- telescopes of terms as substitutions,
applications along telescopes, and the types of constructors and splits.

## Main results

* `Unit.Kernel.HasType.appsTele`: an application along a telescope.
* `Unit.Kernel.SbOK.tele`: terms of a telescope extend a substitution.
* `Unit.Kernel.HasType.con_isType`, `Unit.Kernel.HasType.split_isType`:
  the types of a constructor and of a split are types.
-/

@[expose] public section

namespace Unit.Kernel

/-! ## Telescopes of terms -/

theorem Sv.subst_sbId : ∀ x : Sv, x.subst Sb.id = x
  | .v _ => rfl
  | .t u => by simp only [Sv.subst, Tm.subst_sbId]
  | .l m => by
    simp only [Sv.subst]
    congr 1
    have := Tm.subst_sbId (.U m)
    simpa [Tm.subst] using this

/-- instantiating the first slot of a telescope, under the `n` slots of the
rest of the telescope, then the rest -/
theorem prepend_cons_comp (t : Tm) (vs : List Sv) {n : Nat} (hn : vs.length = n) :
    CompH (Sb.liftN n (Sb.prepend [.t t] 0)) (Sb.prepend vs 0) (Sb.prepend (.t t :: vs) 0) := by
  subst hn
  intro i
  rw [Sb.liftN_apply]
  by_cases h1 : i < vs.length
  · rw [if_pos h1]
    simp only [Sv.subst, Sb.prepend, List.length_cons]
    rw [if_pos h1, if_pos (by omega), show vs.length + 1 - 1 - i = (vs.length - 1 - i) + 1 by omega]
    rfl
  · rw [if_neg h1]
    by_cases h2 : i = vs.length
    · subst h2
      simp only [Nat.sub_self, Sb.prepend, if_true, List.length_cons, Nat.lt_add_one, Sv.rename,
        Sv.subst]
      rw [show vs.length + 1 - 1 - vs.length = 0 by omega]
      exact congrArg Sv.t (Tm.shift_subst_prepend vs rfl t)
    · have : Sb.prepend [.t t] 0 (i - vs.length) = .v (i - vs.length - 1) := by
        simp only [Sb.prepend, List.length_singleton]
        rw [if_neg (by omega)]; rfl
      rw [this]
      simp only [Sv.rename, Sv.subst, Sb.prepend, List.length_cons]
      rw [if_neg (by omega), if_neg (by omega)]
      congr 1
      omega

theorem DefEqs.length {Γ : Ctx} {ts ts' Θ : List Tm} (h : DefEqs Γ ts ts' Θ) :
    ts.length = Θ.length ∧ ts'.length = Θ.length := by
  induction ts generalizing ts' Θ with
  | nil => cases h; simp
  | cons t ts ih =>
    cases h with
    | cons _ h =>
      have := ih h
      simp only [teleSubst_length] at this
      simp [this]

/-- **An application along a telescope.** -/
theorem HasType.appsTele : ∀ {Γ : Ctx} {Θ : List Tm} {f B : Tm} {ts : List Tm},
    HasType Γ f (piTele Θ B) → HasTypes Γ ts Θ →
      HasType Γ (apps f ts) (B.subst (Sb.prepend (ts.map .t) 0))
  | _, [], f, B, ts, hf, hts => by
    cases hts
    simpa [Unit.Kernel.apps, Unit.Kernel.piTele, prepend_nil_id, Tm.subst_sbId] using hf
  | _, A :: Θ, f, B, ts, hf, hts => by
    cases hts with
    | cons ht hrest =>
      have h1 := HasType.app hf ht
      rw [Tm.inst, piTele_subst] at h1
      have ih := HasType.appsTele h1 hrest
      have hl := HasTypes.length hrest
      rw [teleSubst_length] at hl
      rw [Tm.subst_subst_of (prepend_cons_comp _ _ (by simp [hl]))] at ih
      exact ih

/-- **Equal applications along a telescope.** -/
theorem DefEq.appsTele : ∀ {Γ : Ctx} {Θ : List Tm} {f f' B : Tm} {ts ts' : List Tm},
    DefEq Γ f f' (piTele Θ B) → DefEqs Γ ts ts' Θ →
      DefEq Γ (apps f ts) (apps f' ts') (B.subst (Sb.prepend (ts.map .t) 0))
  | _, [], f, f', B, ts, ts', hf, hts => by
    cases hts
    simpa [Unit.Kernel.apps, Unit.Kernel.piTele, prepend_nil_id, Tm.subst_sbId] using hf
  | _, A :: Θ, f, f', B, ts, ts', hf, hts => by
    cases hts with
    | cons ht hrest =>
      have h1 := DefEq.app hf ht
      rw [Tm.inst, piTele_subst] at h1
      have ih := DefEq.appsTele h1 hrest
      have hl := (DefEqs.length hrest).1
      rw [teleSubst_length] at hl
      rw [Tm.subst_subst_of (prepend_cons_comp _ _ (by simp [hl]))] at ih
      exact ih

theorem teleSubst_sbId (Θ : List Tm) : teleSubst Sb.id Θ = Θ :=
  teleSubst_id_gen Sb.id (fun _ => rfl) Θ

theorem DefEqs.refl : ∀ {Γ : Ctx} {ts Θ : List Tm}, HasTypes Γ ts Θ → DefEqs Γ ts ts Θ
  | _, [], _, .nil => .nil
  | _, _ :: _, _, .cons h hs => .cons (.refl h) (DefEqs.refl hs)

/-- the terms of two telescopes, one after the other -/
theorem HasTypes.append : ∀ {Γ : Ctx} {P Q ps ix : List Tm}, HasTypes Γ P ps →
    HasTypes Γ Q (teleSubst (Sb.prepend (P.map .t) 0) ix) → HasTypes Γ (P ++ Q) (ps ++ ix)
  | _, [], Q, [], ix, .nil, hQ => by
    simpa [prepend_nil_id, teleSubst_sbId] using hQ
  | _, p :: P, Q, A :: ps, ix, .cons hp hP, hQ => by
    refine .cons hp ?_
    show HasTypes _ (P ++ Q) (teleSubst _ (ps ++ ix))
    rw [teleSubst_append]
    have hl := HasTypes.length hP
    rw [teleSubst_length] at hl
    refine HasTypes.append hP ?_
    rw [teleSubst_subst_of ix (prepend_cons_comp _ _ (by simp [hl]))]
    exact hQ

/-- the terms of two telescopes, split -/
theorem HasTypes.split : ∀ {Γ : Ctx} {P Q ps ix : List Tm}, P.length = ps.length →
    HasTypes Γ (P ++ Q) (ps ++ ix) → HasTypes Γ P ps ∧ HasTypes Γ Q (teleSubst (Sb.prepend (P.map .t) 0) ix)
  | _, [], Q, [], ix, _, h => ⟨.nil, by simpa [prepend_nil_id, teleSubst_sbId] using h⟩
  | _, p :: P, Q, A :: ps, ix, hl, h => by
    cases h with
    | cons hp hrest =>
      change HasTypes _ (P ++ Q) (teleSubst _ (ps ++ ix)) at hrest
      rw [teleSubst_append] at hrest
      have hl' : P.length = (teleSubst (Sb.prepend [.t p] 0) ps).length := by
        simp only [teleSubst_length]; simpa using hl
      obtain ⟨h1, h2⟩ := HasTypes.split hl' hrest
      refine ⟨.cons hp h1, ?_⟩
      rw [teleSubst_subst_of ix (prepend_cons_comp _ _ (by simp; simpa using hl))] at h2
      exact h2

/-! ## Telescopes of terms as substitutions -/

theorem prepend_snoc_zero' (vs : List Sv) (x : Sv) (k : Nat) : Sb.prepend (vs ++ [x]) k 0 = x := by
  simp [Sb.prepend]

theorem prepend_snoc_succ' (vs : List Sv) (x : Sv) (k i : Nat) :
    Sb.prepend (vs ++ [x]) k (i + 1) = Sb.prepend vs k i := by
  simp only [Sb.prepend, List.length_append, List.length_singleton]
  by_cases h : i < vs.length
  · rw [if_pos (by omega), if_pos h]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simp; omega)]
    congr 2; omega
  · rw [if_neg (by omega), if_neg h]
    congr 1; omega

theorem SlotsOK.snoc' {Δ Θ : Ctx} {vs : List Sv} {x : Sv} {k : Nat} {e : Entry}
    (h : SlotsOK Δ (Sb.prepend vs k) Θ) (h0 : SlotOK Δ (Sb.prepend (vs ++ [x]) k) 0 (e.rename (· + 1))) :
    SlotsOK Δ (Sb.prepend (vs ++ [x]) k) (e :: Θ) := by
  intro i e' hl
  obtain ⟨e0, hc, rfl⟩ := Ctx.lookup_cons_inv hl
  rcases hc with ⟨rfl, rfl⟩ | ⟨i', rfl, hl'⟩
  · exact h0
  · exact (h i' e0 hl').shift (prepend_snoc_succ' vs x k)

theorem prepend_lift_comp (vs : List Sv) (k : Nat) (t : Tm) :
    CompH (Sb.prepend vs k).lift (Sb.prepend [.t t] 0) (Sb.prepend (vs ++ [.t t]) k) := by
  intro i
  cases i with
  | zero => rw [prepend_snoc_zero']; rfl
  | succ i =>
    rw [prepend_snoc_succ']
    show ((Sb.prepend vs k i).rename (· + 1)).subst _ = _
    rw [Sv.rename_subst_shift (σ := Sb.id) (fun j => by simp [Sb.prepend, Sb.id]), Sv.subst_sbId]

/-- **Terms of a telescope extend a substitution.** -/
theorem SbOK.tele {Γ : Ctx} (hv : ValidContext Γ) : ∀ {Θ ts : List Tm} {vs : List Sv} {k : Nat} {Δ : Ctx},
    SbOK Γ (Sb.prepend vs k) Δ → HasTypes Γ ts (teleSubst (Sb.prepend vs k) Θ) →
      SbOK Γ (Sb.prepend (vs ++ ts.map .t) k) (Δ.extend (hyps Θ))
  | [], ts, vs, k, Δ, hs, hts => by
    cases hts; simpa [Ctx.extend, hyps] using hs
  | A :: Θ, ts, vs, k, Δ, hs, hts => by
    simp only [teleSubst] at hts
    match hts with
    | .cons (t := t) ht hrest =>
      rw [teleSubst_subst_of Θ (prepend_lift_comp vs k t)] at hrest
      have hs' : SbOK Γ (Sb.prepend (vs ++ [.t t]) k) (.hyp A :: Δ) := by
        refine .base hv (SlotsOK.snoc' (hs.slots hv) (.inr (.inl ⟨A.rename (· + 1), t,
          Entry.rename_hyp _ _, prepend_snoc_zero' _ _ _, ?_⟩)))
        rw [Tm.var_subst_t (prepend_snoc_zero' _ _ _), Tm.rename_subst_shift (prepend_snoc_succ' _ _ _)]
        exact ht
      have := SbOK.tele hv hs' hrest
      simp only [hyps, List.map_cons, Ctx.extend_cons] at this ⊢
      simpa [List.append_assoc] using this

/-- **Functionality for the terms of a telescope.** -/
theorem DefEqs.funct (M : ModelFacts) : ∀ {Ξ Γ : Ctx} {σ σ' : Sb} {ts Θ : List Tm},
    SbOK Γ σ Ξ → SbEqv Γ σ σ' Ξ → HasTypes Ξ ts Θ →
      DefEqs Γ (ts.map (·.subst σ)) (ts.map (·.subst σ')) (teleSubst σ Θ)
  | _, _, _, _, [], _, _, _, .nil => .nil
  | _, _, _, _, _ :: _, _, hs, heq, .cons ht hrest => by
    have ih := DefEqs.funct M hs heq hrest
    rw [teleSubst_inst] at ih
    exact .cons (M.functTm hs heq ht) ih

/-! ## Equal terms of a telescope, with their types -/

/-- each pair of terms is typed at its type, which is a type, and equal -/
inductive DefEqsTyped : Ctx → List Tm → List Tm → List Tm → Prop where
  /-- the empty telescope -/
  | nil : DefEqsTyped Γ [] [] []
  /-- the first pair, then the rest at the telescope instantiated with the first -/
  | cons : HasType Γ t A → HasType Γ t' A → IsType Γ A → DefEq Γ t t' A →
      DefEqsTyped Γ ts ts' (teleSubst (Sb.prepend [.t t] 0) Θ) →
      DefEqsTyped Γ (t :: ts) (t' :: ts') (A :: Θ)

/-- **Equal terms of a telescope**: the second terms are at the telescope
instantiated with themselves, and the substitutions are equal. -/
theorem DefEqsTyped.transport (M : ModelFacts) {Γ : Ctx} (hv : ValidContext Γ) :
    ∀ {Θ ts ts' : List Tm} {vs ws : List Sv} {Δ : Ctx},
    SbOK Γ (Sb.prepend vs 0) Δ → SbEqv Γ (Sb.prepend vs 0) (Sb.prepend ws 0) Δ →
    ValidContext (Δ.extend (hyps Θ)) →
    DefEqsTyped Γ ts ts' (teleSubst (Sb.prepend vs 0) Θ) →
      HasTypes Γ ts' (teleSubst (Sb.prepend ws 0) Θ) ∧
      SbOK Γ (Sb.prepend (vs ++ ts.map .t) 0) (Δ.extend (hyps Θ)) ∧
      SbEqv Γ (Sb.prepend (vs ++ ts.map .t) 0) (Sb.prepend (ws ++ ts'.map .t) 0) (Δ.extend (hyps Θ))
  | [], ts, ts', vs, ws, Δ, hs, heq, _, hd => by
    cases hd; simpa [Ctx.extend, hyps] using ⟨HasTypes.nil, hs, heq⟩
  | A :: Θ, ts, ts', vs, ws, Δ, hs, heq, hvΘ, hd => by
    simp only [teleSubst] at hd ⊢
    match hd with
    | .cons (t := t) (t' := t') ht ht' _ hdq hrest =>
      simp only [hyps, List.map_cons, Ctx.extend_cons] at hvΘ ⊢
      have hA : IsType Δ A := by
        have := hvΘ.of_extend
        cases this with
        | hyp hA => exact hA
      rw [teleSubst_subst_of Θ (prepend_lift_comp vs 0 t)] at hrest
      have hs' : SbOK Γ (Sb.prepend (vs ++ [.t t]) 0) (.hyp A :: Δ) := by
        refine .base hv (SlotsOK.snoc (hs.slots hv) (.inr (.inl ⟨A.rename (· + 1), t,
          Entry.rename_hyp _ _, prepend_snoc_zero _ _, ?_⟩)))
        rw [Tm.var_subst_t (prepend_snoc_zero _ _), Tm.rename_subst_shift (prepend_snoc_succ _ _)]
        exact ht
      have heq' : SbEqv Γ (Sb.prepend (vs ++ [.t t]) 0) (Sb.prepend (ws ++ [.t t']) 0) (.hyp A :: Δ) := by
        refine SbEqv.snoc heq (.inr (.inl ⟨A.rename (· + 1), by rw [Entry.rename_hyp]; rfl,
          by rw [Entry.rename_hyp]; rfl, ?_⟩))
        rw [Tm.var_subst_t (prepend_snoc_zero _ _), Tm.var_subst_t (prepend_snoc_zero _ _),
          Tm.rename_subst_shift (prepend_snoc_succ _ _)]
        exact hdq
      obtain ⟨h1, h2, h3⟩ := DefEqsTyped.transport M hv hs' heq' (by simpa [hyps] using hvΘ) hrest
      simp only [hyps] at h2 h3
      refine ⟨.cons (.conv ht' (M.funct hs heq hA)) ?_, ?_, ?_⟩
      · rw [teleSubst_subst_of Θ (prepend_lift_comp ws 0 t')]; exact h1
      · simpa [List.append_assoc] using h2
      · simpa [List.append_assoc] using h3

/-! ## Constructors -/

theorem piTele_append : ∀ (A B : List Tm) (C : Tm), piTele (A ++ B) C = piTele A (piTele B C)
  | [], _, _ => rfl
  | a :: A, B, C => by simp only [List.cons_append, Unit.Kernel.piTele, piTele_append A B C]

theorem Ctx.extend_append (Γ : Ctx) (a b : Segment) : Γ.extend (a ++ b) = (Γ.extend a).extend b := by
  simp [Ctx.extend]

theorem prepend_nil (k : Nat) : Sb.prepend [] k = Sb.ren (· + k) := by
  funext i; simp [Sb.prepend, Sb.ren]

theorem Ctx.lookup_extend (Γ : Ctx) (s : Segment) (i : Nat) :
    Ctx.lookup (Γ.extend s) (i + s.length) = (Ctx.lookup Γ i).map (·.rename (· + s.length)) := by
  unfold Ctx.lookup Ctx.extend
  rw [List.getElem?_append_right (by simp)]
  simp only [List.length_reverse, Nat.add_sub_cancel]
  cases Γ[i]? with
  | none => rfl
  | some e =>
    simp only [Option.map_some, Entry.rename_rename]
    congr 2; funext j; omega

/-- the weakening by a segment -/
theorem SbOK.weaken {Γ : Ctx} (s : Segment) (hv : ValidContext (Γ.extend s)) :
    SbOK (Γ.extend s) (Sb.prepend [] s.length) Γ := by
  refine .base hv fun i e hl => .inl ⟨i + s.length, by simp [Sb.prepend], ?_⟩
  rw [Ctx.lookup_extend, hl, prepend_nil]; rfl

theorem ctorSb_zero (D : Tm) (P as : List Tm) :
    ctorSb 0 D P as = Sb.prepend ([.t D] ++ P.map .t ++ as.map .t) 0 := by
  simp [ctorSb, Tm.shift_zero]

theorem conFieldTele_eq (D : Tm) (P : List Tm) (c : Ctor) :
    conFieldTele D P c
      = teleSubst (Sb.prepend ([.t D] ++ P.map .t) 0) (rawFieldTele P.length c.fields) := by
  simp [conFieldTele, ctorSb_zero]

theorem ren_succ_prepend (D : Tm) : CompH (Sb.ren (· + 1)) (Sb.prepend [.t D] 0) Sb.id := by
  intro i; simp [Sb.ren, Sv.subst, Sb.prepend, Sb.id]

/-- the substitution of the data type and the parameters of a constructor -/
theorem ctorSb_base {Γ : Ctx} {i : Nat} {st : List Step} {ps ix : List Tm} {l : Lvl} {cs : List Ctor}
    {P : List Tm} (h : RefOK Γ i st) (hr : resolve Γ i st = some (.data ps ix l cs))
    (hP : HasTypes Γ P ps) :
    SbOK Γ (Sb.prepend ([.t (.ref i st)] ++ P.map .t) 0) (ctorCtx Γ ps ix l) := by
  have hv := h.valid
  have hD : HasType Γ (.ref i st) (dataTy ps ix l) := .ref h hr rfl
  have s0 : SbOK Γ (Sb.prepend [] 0) Γ := by rw [prepend_nil_id]; exact SbOK.id hv
  have s1 := SbOK.tele hv s0 (Θ := [dataTy ps ix l]) (ts := [.ref i st]) (by
    rw [prepend_nil_id]; exact .cons (by rw [Tm.subst_sbId]; exact hD) .nil)
  simp only [List.map_cons, List.map_nil, List.nil_append] at s1
  have s2 := SbOK.tele hv s1 (Θ := psInCtor ps) (ts := P) (by
    rw [psInCtor, teleSubst_subst_of ps (ren_succ_prepend _), teleSubst_sbId]
    exact hP)
  simpa [ctorCtx, hyps] using s2

/-- **The substitution of a constructor**: its data type, parameters and
fields substitute the scope of its fields. -/
theorem ctorSb_ok {Γ : Ctx} {i : Nat} {st : List Step} {ps ix : List Tm} {l : Lvl} {cs : List Ctor}
    {c : Ctor} {P as : List Tm}
    (h : RefOK Γ i st) (hr : resolve Γ i st = some (.data ps ix l cs))
    (hP : HasTypes Γ P ps) (ha : HasTypes Γ as (conFieldTele (.ref i st) P c)) :
    SbOK Γ (ctorSb 0 (.ref i st) P as)
      ((ctorCtx Γ ps ix l).extend (hyps (rawFieldTele ps.length c.fields))) := by
  have hl : P.length = ps.length := HasTypes.length hP
  have s3 := SbOK.tele h.valid (ctorSb_base h hr hP) (Θ := rawFieldTele ps.length c.fields) (ts := as)
    (by rw [conFieldTele_eq, hl] at ha; exact ha)
  rw [ctorSb_zero]
  exact s3

/-- the target of a constructor, at the index telescope, after its fields -/
theorem FieldsOK.target : ∀ {Γc : Ctx} {np j : Nat} {ix : List Tm} {l : Lvl} {fs : List Field}
    {tgt : List Tm}, FieldsOK Γc np j ix l fs tgt →
      HasTypes (Γc.extend (hyps (rawFieldTeleFrom np j fs))) tgt (ixInCtor np (j + fs.length) ix)
  | _, _, _, _, _, _, _, .nil h _ => by simpa [rawFieldTeleFrom, hyps, Ctx.extend] using h
  | _, _, j, _, _, _, _, .arg (fs := fs) _ _ h => by
    have := FieldsOK.target h
    simp only [rawFieldTeleFrom, hyps, List.map_cons, Ctx.extend_cons, List.length_cons]
    rw [show j + (fs.length + 1) = j + 1 + fs.length by omega]
    simpa [hyps, rawFieldTy] using this
  | _, _, j, _, _, _, _, .recur (fs := fs) _ _ _ _ h => by
    have := FieldsOK.target h
    simp only [rawFieldTeleFrom, hyps, List.map_cons, Ctx.extend_cons, List.length_cons]
    rw [show j + (fs.length + 1) = j + 1 + fs.length by omega]
    simpa [hyps] using this

/-- the index telescope seen after the fields of a constructor, at its
substitution, is the index telescope at the parameters -/
theorem ixInCtor_ctorSb (D : Tm) (P as ix : List Tm) :
    teleSubst (ctorSb 0 D P as) (ixInCtor P.length as.length ix) = ixInst P ix := by
  rw [ixInCtor, ixInst, teleSubst_subst_of ix (θ := Sb.prepend (P.map .t) 0)]
  intro i
  simp only [Sb.ren, Sv.subst, ctorSb_zero, Sb.prepend, List.length_append, List.length_map,
    List.length_singleton]
  by_cases h : i < P.length
  · rw [if_pos h, if_pos (by omega), if_pos h]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.append_assoc,
      List.getElem?_append_right (by simp; omega), List.getElem?_append_left (by simp; omega)]
    simp only [List.length_singleton]
    congr 2; omega
  · rw [if_neg h, if_neg (by omega), if_neg h]
    congr 1; omega

/-- the sort of a data type, as a product over its parameters and indices -/
theorem dataTy_eq (ps ix : List Tm) (l : Lvl) :
    dataTy ps ix l = piTele (ps ++ ix) (.U (l.shift (ps.length + ix.length))) := by
  rw [dataTy, piTele_append]

/-- a universe weakened by the slots of a telescope, at its terms -/
theorem U_shift_subst (l : Lvl) (vs : List Sv) {n : Nat} (hn : vs.length = n) :
    (Tm.U (l.shift n)).subst (Sb.prepend vs 0) = .U l :=
  Tm.shift_subst_prepend vs hn (.U l)

/-- **The type of a constructor is a type.** -/
theorem HasType.con_isType (M : ModelFacts) {Γ : Ctx} {i : Nat} {st : List Step}
    {ps ix : List Tm} {l : Lvl} {cs : List Ctor} {n : Nat} {c : Ctor} {P as : List Tm}
    (h : RefOK Γ i st) (hr : resolve Γ i st = some (.data ps ix l cs)) (hc : cs[n]? = some c)
    (hP : HasTypes Γ P ps) (ha : HasTypes Γ as (conFieldTele (.ref i st) P c)) :
    IsType Γ (Unit.Kernel.apps (.ref i st) (P ++ conTarget 0 (.ref i st) P c as)) := by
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
    have hD : HasType Γ (.ref i st) (dataTy ps ix l) := .ref h hr rfl
    rw [dataTy_eq] at hD
    have happ := HasType.appsTele hD (HasTypes.append hP htg)
    have hlen := HasTypes.length htg
    rw [ixInst, teleSubst_length] at hlen
    rw [U_shift_subst l _ (by simp only [List.length_map] at hlen; simp [hP', hlen])] at happ
    exact .univ happ

/-- **The type of a split is a type.** -/
theorem HasType.split_isType {Γ : Ctx} {i : Nat} {st : List Step}
    {ix : List Tm} {P : List Tm} {C : Tm}
    (hC : IsType (motiveCtx Γ (.ref i st) P (ixInst P ix)) C) :
    IsType Γ (splitTy (.ref i st) P (ixInst P ix) C) := by
  unfold splitTy
  unfold motiveCtx at hC
  refine IsType.piTele _ ?_
  have hv := hC.valid
  cases hv with
  | hyp hX => exact .pi hX hC

/-! ## The scope of the fields of a constructor is valid -/

theorem vars_succ (n k : Nat) : vars (n + 1) k = .var (k + n) :: vars n k := by
  apply List.ext_getElem (by simp [vars_length])
  intro q h1 _
  simp only [vars, List.length_map, List.length_range] at h1
  cases q with
  | zero => simp only [vars, List.getElem_map, List.getElem_range, List.getElem_cons_zero]; exact congrArg Tm.var (by omega)
  | succ q =>
    simp only [vars, List.getElem_map, List.getElem_range, List.getElem_cons_succ]
    exact congrArg Tm.var (by omega)

theorem vars_add (a b : Nat) : vars (a + b) 0 = vars a b ++ vars b 0 := by
  simp only [vars, List.range_add, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left; intro j _; congr 1; omega
  · apply List.map_congr_left; intro j _; simp only [Function.comp_apply]; congr 1; omega

theorem var_subst_v {σ : Sb} {i j : Nat} (h : σ i = .v j) : (Tm.var i).subst σ = .var j := by
  rw [Tm.subst_ref, h]; rfl

theorem vars_subst_above (a k : Nat) (es : List Tm) :
    (vars a es.length).map (·.subst (Sb.prepend (es.map .t) k)) = vars a k := by
  simp only [vars, List.map_map]
  apply List.map_congr_left
  intro j hj
  simp only [List.mem_range] at hj
  simp only [Function.comp_apply]
  rw [var_subst_v (j := k + a - 1 - j)]
  simp only [Sb.prepend, List.length_map]
  rw [if_neg (by omega)]
  congr 1; omega

theorem vars_subst_below (k : Nat) (es : List Tm) :
    (vars es.length 0).map (·.subst (Sb.prepend (es.map .t) k)) = es := by
  apply List.ext_getElem (by simp [vars_length])
  intro q h1 h2
  simp only [vars, List.map_map, List.getElem_map, List.getElem_range, Function.comp_apply]
  apply Tm.var_subst_t
  simp only [Sb.prepend, List.length_map]
  rw [if_pos (by simp at h1; omega), List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by simp at h1; omega)]
  simp only [Option.map_some, Option.getD_some]
  congr 2; simp at h1; omega

theorem TeleSmall.valid : ∀ {Γ : Ctx} {Δ : List Tm} {l : Lvl}, TeleSmall Γ Δ l → ValidContext Γ →
    ValidContext (Γ.extend (hyps Δ))
  | _, [], _, .nil, hv => by simpa [Ctx.extend, hyps] using hv
  | _, _ :: _, _, .cons hA h, _ => by
    have := TeleSmall.valid h (.hyp (.univ hA))
    simpa [hyps, Ctx.extend_cons] using this

theorem ixInCtor_weaken (np k : Nat) (ix : List Tm) :
    teleSubst (Sb.prepend [] k) (teleSubst (Sb.liftN np (wk 0)) ix) = ixInCtor np k ix := by
  rw [ixInCtor, teleSubst_subst_of ix (θ := Sb.ren fun i => if i < np then i + k else i + k + 1)]
  intro i
  rw [Sb.liftN_apply]
  by_cases h : i < np
  · rw [if_pos h]; simp [Sv.subst, Sb.prepend, Sb.ren, h]
  · rw [if_neg h, wk_zero]; simp [Sv.subst, Sv.rename, Sb.prepend, Sb.ren, h]; omega

/-- **A function at the variables of its telescope.** -/
theorem HasType.appsVars (M : ModelFacts) : ∀ (Θ : List Tm) {Γ : Ctx} {f B : Tm},
    HasType Γ f (piTele Θ B) → IsType (Γ.extend (hyps Θ)) B →
      HasType (Γ.extend (hyps Θ)) (Unit.Kernel.apps (f.shift Θ.length) (vars Θ.length 0)) B
  | [], Γ, f, B, hf, _ => by
    simpa [Ctx.extend, hyps, Tm.shift_zero, vars, Unit.Kernel.apps, Unit.Kernel.piTele] using hf
  | A :: Θ, Γ, f, B, hf, hB => by
    simp only [hyps, List.map_cons, Ctx.extend_cons] at hB ⊢
    rw [← hyps] at hB ⊢
    have hP := IsType.piTele Θ hB
    have hv : ValidContext (.hyp A :: Γ) := hP.valid
    have hf' := HasType.wk (.hyp A) hf 0 (Nat.zero_le _) (by simpa using hv)
    simp only [Ctx.ins] at hf'
    have hvar : HasType (.hyp A :: Γ) (.var 0) (A.subst (Unit.Kernel.wk 0)) := by
      refine .ref (.root hv (by simp)) (by rw [resolve_nil, Ctx.lookup_zero, Entry.rename_hyp]) ?_
      rw [← Tm.shift1_eq]; rfl
    have happ := HasType.app (by simpa only [Unit.Kernel.piTele, Tm.subst] using hf') hvar
    have h2 : HasType (.hyp A :: Γ) (.app (f.subst (Unit.Kernel.wk 0)) (.var 0)) (piTele Θ B) :=
      .conv happ (M.selfHyp hP)
    have ih := HasType.appsVars M Θ h2 hB
    have e : (Tm.app (f.subst (Unit.Kernel.wk 0)) (.var 0)).shift Θ.length
        = .app (f.shift (Θ.length + 1)) (.var (0 + Θ.length)) := by
      rw [← Tm.shift1_eq]
      show Tm.app ((f.shift 1).shift Θ.length) _ = _
      rw [Tm.shift_shift, Nat.add_comm 1]
      rfl
    rw [e] at ih
    rw [List.length_cons, vars_succ]
    exact ih

/-- a hypothesis on top of a context -/
def Ctx.hyp' (A : Tm) (Γ : Ctx) : Ctx := .hyp A :: Γ

/-- the scope of the constructors of a data type, extended by its indices
(with the data type inserted below the parameters) -/
theorem ctorCtx_ix (Γ : Ctx) (ps ix : List Tm) (l : Lvl) :
    (Ctx.hyp' (dataTy ps ix l) Γ).extend (hyps (teleSubst (wk 0) (ps ++ ix)))
      = (ctorCtx Γ ps ix l).extend (hyps (teleSubst (Sb.liftN ps.length (wk 0)) ix)) := by
  rw [teleSubst_append, hyps_append, Ctx.extend_append, ctorCtx, psInCtor, wk_zero]
  simp [Ctx.hyp', Ctx.extend]

/-- **The data type at the variables of its parameters and indices** is
typed, in the scope of its constructors extended by its indices. -/
theorem DataOK.appsVars (M : ModelFacts) {Γ : Ctx} {ps ix : List Tm} {l : Lvl} {cs : List Ctor}
    (hd : DataOK Γ ps ix l cs) :
    ValidContext ((ctorCtx Γ ps ix l).extend (hyps (teleSubst (Sb.liftN ps.length (Unit.Kernel.wk 0)) ix))) ∧
    ∃ m, HasType ((ctorCtx Γ ps ix l).extend (hyps (teleSubst (Sb.liftN ps.length (Unit.Kernel.wk 0)) ix)))
      (Unit.Kernel.apps (.var (ps.length + ix.length)) (vars (ps.length + ix.length) 0)) (.U m) := by
  have hsort := hd.sort_isType
  obtain ⟨⟨_⟩, ⟨hvix⟩, hl, _⟩ := hd
  have hv1 : ValidContext (.hyp (dataTy ps ix l) :: Γ) := .hyp hsort
  have hx : ValidContext (Γ.extend (hyps (ps ++ ix))) := by
    rw [hyps_append, Ctx.extend_append]; exact hvix
  have hw := ValidContext.wk (.hyp (dataTy ps ix l)) hx (k := (hyps (ps ++ ix)).length + 0)
    (by simp [Ctx.extend]) (by rw [Nat.add_zero, Ctx.extend, List.drop_left' (by simp)]; exact hv1)
  rw [Ctx.ins_extend _ _ (Nat.zero_le _)] at hw
  simp only [Ctx.ins, skipAt_zero, hyps_subst, ← wk_zero] at hw
  rw [← ctorCtx_ix]
  have hvar : HasType (.hyp (dataTy ps ix l) :: Γ) (.var 0) ((dataTy ps ix l).subst (Unit.Kernel.wk 0)) := by
    refine .ref (.root hv1 (by simp)) (by rw [resolve_nil, Ctx.lookup_zero, Entry.rename_hyp]) ?_
    rw [← Tm.shift1_eq]; rfl
  have hlen : (teleSubst (Unit.Kernel.wk 0) (ps ++ ix)).length = ps.length + ix.length := by
    simp [teleSubst_length]
  have e : (dataTy ps ix l).subst (Unit.Kernel.wk 0) = piTele (teleSubst (Unit.Kernel.wk 0) (ps ++ ix))
      (.U ((l.subst (Unit.Kernel.wk 0)).shift (ps.length + ix.length))) := by
    rw [dataTy_eq, piTele_subst, List.length_append]
    simp only [Tm.subst]
    rw [Lvl.shift_subst]
  rw [e] at hvar
  refine ⟨by simpa [Ctx.hyp'] using hw, (l.subst (Unit.Kernel.wk 0)).shift (ps.length + ix.length), ?_⟩
  have hU : IsType ((Ctx.hyp' (dataTy ps ix l) Γ).extend (hyps (teleSubst (Unit.Kernel.wk 0) (ps ++ ix))))
      (.U ((l.subst (Unit.Kernel.wk 0)).shift (ps.length + ix.length))) := by
    refine IsType.U (by simpa [Ctx.hyp'] using hw) ?_
    have h1 := LvWF.extend hl [.hyp (dataTy ps ix l)]
    have h2 := LvWF.extend h1 (hyps (teleSubst (Unit.Kernel.wk 0) (ps ++ ix)))
    rw [Lvl.shift_shift, hyps_length, hlen] at h2
    rw [← Lvl.shift1_eq, Lvl.shift_shift, Nat.add_comm 1]
    simpa [Ctx.hyp', Ctx.extend, Nat.add_comm 1] using h2
  have := HasType.appsVars M _ hvar (by simpa [Ctx.hyp'] using hU)
  rw [hlen] at this
  have e2 : (Tm.var 0).shift (ps.length + ix.length) = .var (ps.length + ix.length) := by
    show Tm.var (0 + _) = _; rw [Nat.zero_add]
  rw [e2] at this
  simpa [Ctx.hyp'] using this

/-- **A recursive field is a type**, in the scope of the fields before it. -/
theorem recField_isType (M : ModelFacts) {Γ : Ctx} {ps ix : List Tm} {l : Lvl} {cs : List Ctor}
    (hd : DataOK Γ ps ix l cs) {F Δ es : List Tm} {lv : Lvl}
    (hv : ValidContext ((ctorCtx Γ ps ix l).extend (hyps F)))
    (hT : TeleSmall ((ctorCtx Γ ps ix l).extend (hyps F)) Δ lv)
    (hes : HasTypes (((ctorCtx Γ ps ix l).extend (hyps F)).extend (hyps Δ)) es
      (ixInCtor ps.length (F.length + Δ.length) ix)) :
    IsType ((ctorCtx Γ ps ix l).extend (hyps F)) (rawFieldTy ps.length F.length (.recur Δ es)) := by
  obtain ⟨_, _, hG⟩ := DataOK.appsVars M hd
  have hvΞ := TeleSmall.valid hT hv
  have hesl : es.length = ix.length := by rw [HasTypes.length hes, ixInCtor_length]
  rw [← Ctx.extend_append, ← hyps_append] at hvΞ hes
  have hw := SbOK.weaken (hyps (F ++ Δ)) hvΞ
  rw [hyps_length, List.length_append] at hw
  have hσ := SbOK.tele hvΞ hw (Θ := teleSubst (Sb.liftN ps.length (wk 0)) ix) (ts := es)
    (by rw [ixInCtor_weaken]; exact hes)
  have h1 := HasType.subst hG _ _ hσ
  have ev : (Tm.var (ps.length + ix.length)).subst (Sb.prepend ([] ++ es.map .t) (F.length + Δ.length))
      = .var (ps.length + (F.length + Δ.length)) := by
    apply var_subst_v
    simp only [Sb.prepend, List.nil_append, List.length_map, hesl]
    rw [if_neg (by omega)]
    congr 1; omega
  have e1 := vars_subst_above ps.length (F.length + Δ.length) es
  have e2 := vars_subst_below (F.length + Δ.length) es
  rw [hesl] at e1 e2
  rw [apps_subst, vars_add, List.map_append, ev, List.nil_append, e1, e2] at h1
  unfold rawFieldTy paramVars
  refine IsType.piTele Δ ?_
  rw [show Δ.length + F.length + ps.length = ps.length + (F.length + Δ.length) by omega,
    show Δ.length + F.length = F.length + Δ.length by omega, ← Ctx.extend_append, ← hyps_append]
  exact .univ h1

/-- **The scope of the fields of a constructor is valid.** -/
theorem FieldsOK.valid (M : ModelFacts) {Γ : Ctx} {ps ix : List Tm} {l : Lvl} {cs : List Ctor}
    (hd : DataOK Γ ps ix l cs) :
    ∀ {Γc : Ctx} {np j : Nat} {ix' : List Tm} {l' : Lvl} {fs : List Field} {tgt : List Tm},
    FieldsOK Γc np j ix' l' fs tgt → ∀ F : List Tm, Γc = (ctorCtx Γ ps ix l).extend (hyps F) →
      F.length = j → np = ps.length → ix' = ix → ValidContext Γc →
      ValidContext (Γc.extend (hyps (rawFieldTeleFrom np j fs)))
  | _, _, _, _, _, _, _, .nil _ _ => fun _ _ _ _ _ hv => by
    simpa [rawFieldTeleFrom, hyps, Ctx.extend] using hv
  | _, _, _, _, _, _, _, .arg (A := A) hA _ h => fun F hΓ hj hnp hix hv => by
    have hv' : ValidContext (.hyp A :: _) := .hyp (.univ hA)
    have := FieldsOK.valid M hd h (F ++ [A])
      (by rw [hΓ, hyps_append, Ctx.extend_append]; simp [hyps, Ctx.extend]) (by simp [hj]) hnp hix hv'
    simpa [rawFieldTeleFrom, rawFieldTy, hyps, Ctx.extend_cons] using this
  | _, _, _, _, _, _, _, .recur (Δ := Δ) (es := es) hT _ hes _ h => fun F hΓ hj hnp hix hv => by
    subst hΓ hj hnp hix
    have hR := recField_isType M hd hv hT hes
    have := FieldsOK.valid M hd h (F ++ [rawFieldTy ps.length F.length (.recur Δ es)])
      (by rw [hyps_append, Ctx.extend_append]; simp [hyps, Ctx.extend]) (by simp) rfl rfl (.hyp hR)
    simpa [rawFieldTeleFrom, hyps, Ctx.extend_cons] using this

theorem DefEqs.append : ∀ {Γ : Ctx} {P P' Q Q' ps ix : List Tm}, DefEqs Γ P P' ps →
    DefEqs Γ Q Q' (teleSubst (Sb.prepend (P.map .t) 0) ix) → DefEqs Γ (P ++ Q) (P' ++ Q') (ps ++ ix)
  | _, [], [], Q, Q', [], ix, .nil, hQ => by
    simpa [prepend_nil_id, teleSubst_sbId] using hQ
  | _, p :: P, _ :: P', Q, Q', A :: ps, ix, .cons hp hP, hQ => by
    refine .cons hp ?_
    show DefEqs _ (P ++ Q) (P' ++ Q') (teleSubst _ (ps ++ ix))
    rw [teleSubst_append]
    have hl := (DefEqs.length hP).1
    rw [teleSubst_length] at hl
    refine DefEqs.append hP ?_
    rw [teleSubst_subst_of ix (prepend_cons_comp _ _ (by simp [hl]))]
    exact hQ

/-- **Equal fields give a constructor of the type of the first.** -/
theorem DefEq.con_typed (M : ModelFacts) {Γ : Ctx} {i : Nat} {st : List Step}
    {ps ix : List Tm} {l : Lvl} {cs : List Ctor} {n : Nat} {c : Ctor} {P as as' : List Tm}
    (h : RefOK Γ i st) (hr : resolve Γ i st = some (.data ps ix l cs)) (hc : cs[n]? = some c)
    (hP : HasTypes Γ P ps) (ha : HasTypes Γ as (conFieldTele (.ref i st) P c))
    (hd : DefEqsTyped Γ as as' (conFieldTele (.ref i st) P c)) :
    HasType Γ (.con n as') (Unit.Kernel.apps (.ref i st) (P ++ conTarget 0 (.ref i st) P c as)) := by
  have hv := h.valid
  have hvd := RefOK.resolve_valid M h hr
  cases hvd with
  | data _ hdata =>
    have hfo : FieldsOK (ctorCtx Γ ps ix l) ps.length 0 ix l c.fields c.target := by
      obtain ⟨_, _, _, hcs⟩ := hdata
      exact hcs c (List.mem_of_getElem? hc)
    obtain ⟨hvix, _⟩ := DataOK.appsVars M hdata
    have hvc : ValidContext (ctorCtx Γ ps ix l) := hvix.of_extend
    have hvF := FieldsOK.valid M hdata hfo [] (by simp [Ctx.extend, hyps]) rfl rfl rfl hvc
    have hP' : P.length = ps.length := HasTypes.length hP
    have hal : as.length = c.fields.length := by
      have := HasTypes.length ha; rwa [conFieldTele_length] at this
    have s2 := ctorSb_base h hr hP
    rw [conFieldTele_eq, hP'] at hd
    obtain ⟨has', hσ, hσeq⟩ := DefEqsTyped.transport M hv s2 (fun _ _ _ => .inl rfl) hvF hd
    have has'' : HasTypes Γ as' (conFieldTele (.ref i st) P c) := by
      rw [conFieldTele_eq, hP']; exact has'
    have hcon := HasType.con h hr hc hP has''
    have ht := FieldsOK.target hfo
    have hdq := DefEqs.funct M hσ hσeq ht
    rw [← ctorSb_zero, ← ctorSb_zero, Nat.zero_add, ← hal, ← hP', ixInCtor_ctorSb] at hdq
    have hD : HasType Γ (.ref i st) (dataTy ps ix l) := .ref h hr rfl
    rw [dataTy_eq] at hD
    have hE := DefEq.appsTele (.refl hD) (DefEqs.append (DefEqs.refl hP) hdq)
    have hlen := (DefEqs.length hdq).1
    rw [ixInst, teleSubst_length] at hlen
    rw [U_shift_subst l _ (by simp only [List.length_map] at hlen; simp [hP', hlen])] at hE
    exact .conv hcon (.symm (.univ hE))

end Unit.Kernel
