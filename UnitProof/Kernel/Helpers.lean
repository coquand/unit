module

public import UnitProof.Kernel.Resolve

/-!
# The helpers of the rules under substitution

UnitProof/Kernel/Helpers.lean -- spines, telescopes, shifts and the
substitutions of constructors commute with substitution.

## Main results

* `Unit.Kernel.apps_subst`, `Unit.Kernel.piTele_subst`,
  `Unit.Kernel.lams_subst`, `Unit.Kernel.hyps_subst`.
* `Unit.Kernel.Tm.shift_subst`: `(t.shift o).subst (liftN o σ) = (t.subst σ).shift o`.
* `Unit.Kernel.vars_subst`: the variables of a telescope are fixed by a lifted
  substitution.
* `Unit.Kernel.ctorSb_comm`: the substitution of a constructor commutes with
  substitution.
-/

@[expose] public section

namespace Unit.Kernel

theorem apps_subst (σ : Sb) : ∀ (f : Tm) (as : List Tm),
    (apps f as).subst σ = apps (f.subst σ) (as.map (·.subst σ))
  | _, [] => rfl
  | f, a :: as => by
    simp only [apps, List.map_cons]
    rw [apps_subst σ (.app f a) as]
    rfl

theorem piTele_subst : ∀ (σ : Sb) (Δ : List Tm) (B : Tm),
    (piTele Δ B).subst σ = piTele (teleSubst σ Δ) (B.subst (Sb.liftN Δ.length σ))
  | _, [], _ => rfl
  | σ, A :: Δ, B => by
    simp only [piTele, teleSubst, List.length_cons]
    rw [← Sb.liftN_lift]
    show Tm.pi _ ((piTele Δ B).subst σ.lift) = _
    rw [piTele_subst σ.lift Δ B]

theorem lams_subst : ∀ (σ : Sb) (n : Nat) (b : Tm),
    (lams n b).subst σ = lams n (b.subst (Sb.liftN n σ))
  | _, 0, _ => rfl
  | σ, n + 1, b => by
    simp only [lams]
    rw [← Sb.liftN_lift]
    show Tm.lam ((lams n b).subst σ.lift) = _
    rw [lams_subst σ.lift n b]

theorem hyps_subst : ∀ (σ : Sb) (Δ : List Tm),
    Entry.substList σ (hyps Δ) = hyps (teleSubst σ Δ)
  | _, [] => rfl
  | σ, A :: Δ => by
    simp only [hyps, List.map_cons, Entry.substList, teleSubst, Entry.subst]
    rw [← hyps, hyps_subst σ.lift Δ]; rfl

theorem Tm.shift_subst (o : Nat) (σ : Sb) (t : Tm) :
    (t.shift o).subst (Sb.liftN o σ) = (t.subst σ).shift o := by
  simp only [Tm.shift, Tm.rename_eq_subst, Tm.subst_ren_subst, Tm.subst_subst_ren]
  congr 1
  funext i
  rw [Sb.liftN_apply, ite_eq_right (by omega), Sv.rename_eq_subst]
  simp

theorem Sb.liftN_apply_lt (τ : Sb) {n i : Nat} (h : i < n) : Sb.liftN n τ i = .v i := by
  rw [Sb.liftN_apply, ite_eq_left h]

theorem vars_subst (σ : Sb) {n k m : Nat} (h : k + n ≤ m) :
    (vars n k).map (·.subst (Sb.liftN m σ)) = vars n k := by
  simp only [vars, List.map_map]
  apply List.map_congr_left
  intro j hj
  simp only [List.mem_range] at hj
  simp only [Function.comp_apply, Tm.subst_ref, Sb.liftN_apply_lt σ (show k + n - 1 - j < m by omega)]
  rfl

theorem teleSubst_map_length (σ : Sb) (Θ : List Tm) :
    (teleSubst σ Θ).length = Θ.length := teleSubst_length σ Θ

/-- The substitution of a constructor commutes with substitution: the data
type, the parameters and the earlier fields are substituted. -/
theorem ctorSb_comm (o : Nat) (D : Tm) (P as : List Tm) (σ : Sb) (t : Tm) :
    (t.subst (ctorSb o D P as)).subst (Sb.liftN o σ)
      = (t.subst (Sb.liftN (1 + P.length + as.length) σ)).subst
          (ctorSb o (D.subst σ) (P.map (·.subst σ)) (as.map (·.subst (Sb.liftN o σ)))) := by
  unfold ctorSb
  rw [Tm.subst_prepend_comm]
  simp only [List.map_cons, List.map_append, List.map_map, List.length_map, List.length_cons,
    List.length_append, Function.comp_def, Sv.subst, Tm.shift_subst]
  congr 3
  omega

/-! ## Substitutions as functions -/

theorem Sb.liftN_zero (σ : Sb) : Sb.liftN 0 σ = σ := rfl

theorem Tm.subst_congr {σ τ : Sb} (h : σ = τ) (t : Tm) : t.subst σ = t.subst τ := by rw [h]

theorem Sb.liftN_add (σ : Sb) (m : Nat) : ∀ n, Sb.liftN n (Sb.liftN m σ) = Sb.liftN (n + m) σ
  | 0 => by simp; rfl
  | n + 1 => by
    show Sb.lift (Sb.liftN n (Sb.liftN m σ)) = Sb.liftN (n + 1 + m) σ
    rw [Sb.liftN_add σ m n, show n + 1 + m = (n + m) + 1 by omega]
    rfl

/-- two compositions of substitutions agree on telescopes when they agree -/
theorem teleSubst_comm {α β γ δ : Sb} (h : Sb.comp α β = Sb.comp γ δ) (Θ : List Tm) :
    teleSubst β (teleSubst α Θ) = teleSubst δ (teleSubst γ Θ) := by
  rw [teleSubst_subst_of Θ (CompH.comp α β), teleSubst_subst_of Θ (CompH.comp γ δ), h]

theorem Tm.subst_comm {α β γ δ : Sb} (h : Sb.comp α β = Sb.comp γ δ) (t : Tm) :
    (t.subst α).subst β = (t.subst γ).subst δ := by
  rw [Tm.subst_subst, Tm.subst_subst, h]

theorem Sb.prepend_comm_fun (vs : List Sv) (k : Nat) (τ : Sb) :
    Sb.comp (Sb.prepend vs k) (Sb.liftN k τ)
      = Sb.comp (Sb.liftN vs.length τ) (Sb.prepend (vs.map (·.subst (Sb.liftN k τ))) k) :=
  funext (Sb.prepend_comm vs k τ)

theorem ctorSb_comm_fun (o : Nat) (D : Tm) (P as : List Tm) (σ : Sb) :
    Sb.comp (ctorSb o D P as) (Sb.liftN o σ)
      = Sb.comp (Sb.liftN (1 + P.length + as.length) σ)
          (ctorSb o (D.subst σ) (P.map (·.subst σ)) (as.map (·.subst (Sb.liftN o σ)))) := by
  unfold ctorSb
  rw [Sb.prepend_comm_fun]
  simp only [List.map_cons, List.map_append, List.map_map, List.length_map, List.length_cons,
    List.length_append, Function.comp_def, Sv.subst, Tm.shift_subst]
  congr 2
  omega

/-! ## Data types -/

theorem Lvl.shift_subst (o : Nat) (σ : Sb) (l : Lvl) :
    (l.shift o).subst (Sb.liftN o σ) = (l.subst σ).shift o := by
  unfold Lvl.shift
  rw [Lvl.rename_eq_subst, Lvl.rename_eq_subst, Lvl.subst_subst, Lvl.subst_subst]
  congr 1
  funext i
  show Sb.liftN o σ (i + o) = (σ i).subst (Sb.ren (· + o))
  rw [Sb.liftN_apply, ite_eq_right (by omega), Sv.rename_eq_subst]
  simp

theorem dataTy_subst (σ : Sb) (ps ix : List Tm) (l : Lvl) :
    (dataTy ps ix l).subst σ
      = dataTy (teleSubst σ ps) (teleSubst (Sb.liftN ps.length σ) ix) (l.subst σ) := by
  unfold dataTy
  rw [piTele_subst, piTele_subst, teleSubst_length, teleSubst_length, Sb.liftN_add]
  simp only [Tm.subst]
  rw [show ix.length + ps.length = ps.length + ix.length by omega, Lvl.shift_subst]

theorem Entry.typeOf_subst (σ : Sb) : ∀ e : Entry, (e.subst σ).typeOf = e.typeOf.map (·.subst σ)
  | .hyp _ => rfl
  | .defn .. => rfl
  | .lvl => rfl
  | .cstr _ => rfl
  | .seg .. => rfl
  | .data ps ix l cs => by
    show some (dataTy _ _ _) = some ((dataTy ps ix l).subst σ)
    rw [dataTy_subst]

theorem ixInst_subst (σ : Sb) (P ix : List Tm) :
    teleSubst σ (ixInst P ix)
      = ixInst (P.map (·.subst σ)) (teleSubst (Sb.liftN P.length σ) ix) := by
  unfold ixInst
  apply teleSubst_comm
  have := Sb.prepend_comm_fun (P.map .t) 0 σ
  simp only [List.length_map, List.map_map, Function.comp_def, Sv.subst, Sb.liftN_zero] at this
  simpa only [List.map_map, Function.comp_def] using this

theorem rawFieldTy_subst (σ : Sb) (np j : Nat) :
    ∀ f : Field, rawFieldTy np j (f.subst (Sb.liftN (j + (np + 1)) σ))
      = (rawFieldTy np j f).subst (Sb.liftN (j + (np + 1)) σ)
  | .arg _ => rfl
  | .recur Δ es => by
    simp only [rawFieldTy, Field.subst, teleSubst_length]
    rw [piTele_subst, apps_subst, List.map_append, Sb.liftN_add]
    congr 2
    · simp only [Tm.subst_ref,
        Sb.liftN_apply_lt σ (show Δ.length + j + np < Δ.length + (j + (np + 1)) by omega)]
      rfl
    · unfold paramVars; rw [vars_subst σ (by omega)]

theorem rawFieldTeleFrom_subst (σ : Sb) (np : Nat) :
    ∀ (fs : List Field) (j : Nat),
      rawFieldTeleFrom np j (fieldsSubst (Sb.liftN (j + (np + 1)) σ) fs)
        = teleSubst (Sb.liftN (j + (np + 1)) σ) (rawFieldTeleFrom np j fs)
  | [], _ => rfl
  | f :: fs, j => by
    simp only [fieldsSubst, rawFieldTeleFrom, teleSubst, rawFieldTy_subst]
    have := rawFieldTeleFrom_subst σ np fs (j + 1)
    rw [show j + 1 + (np + 1) = (j + (np + 1)) + 1 by omega] at this
    exact congrArg _ this

theorem conFieldTele_subst (σ : Sb) (D : Tm) (P : List Tm) (c : Ctor) :
    teleSubst σ (conFieldTele D P c)
      = conFieldTele (D.subst σ) (P.map (·.subst σ)) (c.subst (Sb.liftN (P.length + 1) σ)) := by
  unfold conFieldTele rawFieldTele
  have h := ctorSb_comm_fun 0 D P [] σ
  rw [Sb.liftN_zero] at h
  rw [teleSubst_comm h]
  simp only [List.length_nil, Nat.add_zero, List.map_nil, List.length_map, Ctor.subst]
  have := rawFieldTeleFrom_subst σ P.length c.fields 0
  rw [Nat.zero_add] at this
  rw [this, Nat.add_comm 1]

theorem conTarget_subst (o : Nat) (σ : Sb) (D : Tm) (P : List Tm) (c : Ctor) (as : List Tm)
    (has : as.length = c.fields.length) :
    (conTarget o D P c as).map (·.subst (Sb.liftN o σ))
      = conTarget o (D.subst σ) (P.map (·.subst σ)) (c.subst (Sb.liftN (P.length + 1) σ))
          (as.map (·.subst (Sb.liftN o σ))) := by
  unfold conTarget
  simp only [Ctor.subst, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro t _
  rw [Tm.subst_comm (ctorSb_comm_fun o D P as σ), Sb.liftN_add, has,
    show 1 + P.length + c.fields.length = c.fields.length + (P.length + 1) by omega]

theorem motiveAt_subst (o : Nat) (σ : Sb) (C : Tm) (ixs : List Tm) (x : Tm) :
    (motiveAt o C ixs x).subst (Sb.liftN o σ)
      = motiveAt o (C.subst (Sb.liftN (ixs.length + 1) σ)) (ixs.map (·.subst (Sb.liftN o σ)))
          (x.subst (Sb.liftN o σ)) := by
  unfold motiveAt
  rw [Tm.subst_prepend_comm]
  simp only [List.length_map, List.length_append, List.length_cons, List.length_nil,
    List.map_append, List.map_map, Function.comp_def, Sv.subst, List.map_cons, List.map_nil]

theorem splitTy_subst (σ : Sb) (D : Tm) (P ixT : List Tm) (C : Tm) :
    (splitTy D P ixT C).subst σ
      = splitTy (D.subst σ) (P.map (·.subst σ)) (teleSubst σ ixT)
          (C.subst (Sb.liftN (ixT.length + 1) σ)) := by
  unfold splitTy
  simp only [teleSubst_length]
  rw [piTele_subst]
  simp only [Tm.subst]
  rw [apps_subst, List.map_append, Tm.shift_subst, vars_subst σ (by omega)]
  simp only [List.map_map, Function.comp_def, Tm.shift_subst]
  rfl

/-! ## Recursive fields -/

/-- a recursive field `(j, Δ, es)` under the substitution `σ0` of the scope of
the fields -/
def recFieldSubst (σ0 : Sb) (x : Nat × List Tm × List Tm) : Nat × List Tm × List Tm :=
  (x.1, teleSubst (Sb.liftN x.1 σ0) x.2.1,
    x.2.2.map (·.subst (Sb.liftN x.2.1.length (Sb.liftN x.1 σ0))))

theorem recFieldsFrom_subst (σ0 : Sb) :
    ∀ (fs : List Field) (j : Nat),
      recFieldsFrom j (fieldsSubst (Sb.liftN j σ0) fs)
        = (recFieldsFrom j fs).map (recFieldSubst σ0)
  | [], _ => rfl
  | .arg _ :: fs, j => by
    simp only [fieldsSubst, Field.subst, recFieldsFrom]
    exact recFieldsFrom_subst σ0 fs (j + 1)
  | .recur Δ es :: fs, j => by
    simp only [fieldsSubst, Field.subst, recFieldsFrom, List.map_cons]
    rw [show Sb.lift (Sb.liftN j σ0) = Sb.liftN (j + 1) σ0 from rfl, recFieldsFrom_subst σ0 fs]
    rfl

theorem Ctor.recFields_subst (σ0 : Sb) (c : Ctor) :
    (c.subst σ0).recFields = c.recFields.map (recFieldSubst σ0) :=
  recFieldsFrom_subst σ0 c.fields 0

theorem recFieldsFrom_lt : ∀ (fs : List Field) (j : Nat),
    ∀ x ∈ recFieldsFrom j fs, j ≤ x.1 ∧ x.1 < j + fs.length
  | [], _ => by simp [recFieldsFrom]
  | .arg _ :: fs, j => by
    intro x hx
    have := recFieldsFrom_lt fs (j + 1) x hx
    simp only [List.length_cons]; omega
  | .recur _ _ :: fs, j => by
    intro x hx
    simp only [recFieldsFrom, List.mem_cons] at hx
    rcases hx with rfl | hx
    · simp
    · have := recFieldsFrom_lt fs (j + 1) x hx
      simp only [List.length_cons]; omega

theorem Ctor.recFields_lt (c : Ctor) : ∀ x ∈ c.recFields, x.1 < c.fields.length := by
  intro x hx
  have := recFieldsFrom_lt c.fields 0 x hx
  omega

theorem Sb.comp_liftN (α β : Sb) (m : Nat) :
    Sb.comp (Sb.liftN m α) (Sb.liftN m β) = Sb.liftN m (Sb.comp α β) :=
  funext ((CompH.comp α β).liftN m)

theorem Sb.comm_liftN {α β γ δ : Sb} (h : Sb.comp α β = Sb.comp γ δ) (m : Nat) :
    Sb.comp (Sb.liftN m α) (Sb.liftN m β) = Sb.comp (Sb.liftN m γ) (Sb.liftN m δ) := by
  rw [Sb.comp_liftN, Sb.comp_liftN, h]

theorem Tm.substList_eq_map (σ : Sb) : ∀ ts : List Tm, Tm.substList σ ts = ts.map (·.subst σ)
  | [] => rfl
  | t :: ts => by rw [Tm.substList, Tm.substList_eq_map σ ts]; rfl

theorem fieldsSubst_length' (σ : Sb) (c : Ctor) : (c.subst σ).fields.length = c.fields.length :=
  fieldsSubst_length σ c.fields

theorem Ctor.recFields_length_subst (σ : Sb) (c : Ctor) :
    (c.subst σ).recFields.length = c.recFields.length := by
  rw [Ctor.recFields_subst, List.length_map]

/-! ## The recursive results of a branch -/

theorem var_subst_lt (σ : Sb) {i m : Nat} (h : i < m) :
    (Tm.var i).subst (Sb.liftN m σ) = .var i := by
  simp only [Tm.subst_ref, Sb.liftN_apply_lt σ h]; rfl

theorem rangeVars_subst (σ : Sb) {j n r : Nat} (_hj : j ≤ n) (hn : 0 < n + r) :
    ((List.range j).map fun j' => Tm.var (r + n - 1 - j')).map (·.subst (Sb.liftN (n + r) σ))
      = (List.range j).map fun j' => Tm.var (r + n - 1 - j') := by
  simp only [List.map_map]
  apply List.map_congr_left
  intro j' _
  exact var_subst_lt σ (by omega)

theorem recTeleFrom_subst (σ : Sb) (D : Tm) (P : List Tm) (C : Tm) (n k : Nat) :
    ∀ (rfs : List (Nat × List Tm × List Tm)) (r : Nat),
      (∀ x ∈ rfs, x.1 < n ∧ x.2.2.length = k) →
      teleSubst (Sb.liftN (n + r) σ) (recTeleFrom D P C n r rfs)
        = recTeleFrom (D.subst σ) (P.map (·.subst σ)) (C.subst (Sb.liftN (k + 1) σ)) n r
            (rfs.map (recFieldSubst (Sb.liftN (P.length + 1) σ)))
  | [], _, _ => rfl
  | (j, Δ, es) :: rest, r, h => by
    have hj := h (j, Δ, es) (by simp)
    simp only at hj
    have h' : ∀ x ∈ rest, x.1 < n ∧ x.2.2.length = k := fun x hx => h x (by simp [hx])
    simp only [recTeleFrom, List.map_cons, teleSubst, recFieldSubst, teleSubst_length]
    have hc := ctorSb_comm_fun (n + r) D P
      ((List.range j).map fun j' => Tm.var (r + n - 1 - j')) σ
    rw [rangeVars_subst σ (by omega) (by omega)] at hc
    simp only [List.length_map, List.length_range] at hc
    rw [show 1 + P.length + j = j + (P.length + 1) by omega, ← Sb.liftN_add σ (P.length + 1) j]
      at hc
    congr 1
    · rw [piTele_subst, teleSubst_length, teleSubst_comm hc, Sb.liftN_add σ (n + r) Δ.length,
        show Δ.length + (n + r) = n + r + Δ.length by omega, motiveAt_subst]
      congr 2
      · rw [List.length_map, hj.2]
      · simp only [List.map_map, Function.comp_def]
        apply List.map_congr_left
        intro t _
        have := Tm.subst_comm (Sb.comm_liftN hc Δ.length) t
        rw [Sb.liftN_add σ (n + r) Δ.length] at this
        rw [show n + r + Δ.length = Δ.length + (n + r) by omega, this]
      · rw [apps_subst, var_subst_lt σ (by omega), vars_subst σ (by omega)]
    · exact recTeleFrom_subst σ D P C n k rest (r + 1) h'

theorem recTele_subst (σ : Sb) (D : Tm) (P : List Tm) (C : Tm) (k : Nat) (c : Ctor)
    (hk : ∀ x ∈ c.recFields, x.2.2.length = k) :
    teleSubst (Sb.liftN c.fields.length σ) (recTele D P C c)
      = recTele (D.subst σ) (P.map (·.subst σ)) (C.subst (Sb.liftN (k + 1) σ))
          (c.subst (Sb.liftN (P.length + 1) σ)) := by
  unfold recTele
  rw [fieldsSubst_length', Ctor.recFields_subst]
  exact recTeleFrom_subst σ D P C c.fields.length k c.recFields 0
    (fun x hx => ⟨Ctor.recFields_lt c x hx, hk x hx⟩)

theorem vars_length (n k : Nat) : (vars n k).length = n := by simp [vars]

theorem branchTy_subst (σ : Sb) (D : Tm) (P : List Tm) (C : Tm) (i : Nat) (c : Ctor)
    (hk : c.target.length = k) :
    (branchTy D P C i c).subst (Sb.liftN (c.fields.length + c.recFields.length) σ)
      = branchTy (D.subst σ) (P.map (·.subst σ)) (C.subst (Sb.liftN (k + 1) σ)) i
          (c.subst (Sb.liftN (P.length + 1) σ)) := by
  unfold branchTy
  simp only [fieldsSubst_length', Ctor.recFields_length_subst]
  rw [motiveAt_subst]
  have hv : (vars c.fields.length c.recFields.length).map
      (·.subst (Sb.liftN (c.fields.length + c.recFields.length) σ))
      = vars c.fields.length c.recFields.length := vars_subst σ (by omega)
  congr 1
  · simp only [conTarget, List.length_map, hk]
  · rw [conTarget_subst _ σ D P c _ (vars_length _ _), hv]
  · simp only [Tm.subst, Tm.substList_eq_map, hv]

theorem getD_map_subst (σ : Sb) : ∀ (as : List Tm) (j : Nat),
    (as.getD j (.U .zero)).subst σ = (as.map (·.subst σ)).getD j (.U .zero)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: as, j + 1 => getD_map_subst σ as j

theorem recVals_subst (σ : Sb) (D : Tm) (P : List Tm) (c : Ctor) (sp : Tm) (as : List Tm)
    (hj : ∀ x ∈ c.recFields, x.1 ≤ as.length) :
    (recVals D P c sp as).map (·.subst σ)
      = recVals (D.subst σ) (P.map (·.subst σ)) (c.subst (Sb.liftN (P.length + 1) σ))
          (sp.subst σ) (as.map (·.subst σ)) := by
  unfold recVals
  rw [Ctor.recFields_subst, List.map_map, List.map_map]
  apply List.map_congr_left
  intro ⟨j, Δ, es⟩ hx
  have hjl := hj _ hx
  simp only at hjl
  simp only [Function.comp_apply, recFieldSubst, teleSubst_length]
  rw [lams_subst, apps_subst, Tm.shift_subst, List.map_append, List.map_cons, List.map_nil,
    apps_subst, Tm.shift_subst, vars_subst σ (by omega), getD_map_subst, ← List.map_take]
  have hc := ctorSb_comm_fun 0 D P (as.take j) σ
  simp only [Sb.liftN_zero, List.length_take, Nat.min_eq_left hjl] at hc
  rw [show 1 + P.length + j = j + (P.length + 1) by omega, ← Sb.liftN_add σ (P.length + 1) j]
    at hc
  congr 3
  simp only [List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro t _
  exact Tm.subst_comm (Sb.comm_liftN hc Δ.length) t

/-! ## Records, indices in constructors, positivity -/

theorem projVals_subst (σ : Sb) (a : Tm) (k : Nat) :
    (projVals a k).map (Sv.subst σ) = projVals (a.subst σ) k := by
  simp only [projVals, List.map_map, Function.comp_def, Sv.subst]; rfl

theorem projVals_length (a : Tm) (k : Nat) : (projVals a k).length = k := by simp [projVals]

/-- the type of a member of a record, at the earlier members of an element -/
theorem memberTy_subst (σ : Sb) (A a : Tm) (k : Nat) :
    (A.subst (Sb.prepend (projVals a k) 0)).subst σ
      = (A.subst (Sb.liftN k σ)).subst (Sb.prepend (projVals (a.subst σ) k) 0) := by
  have := Tm.subst_prepend_comm (projVals a k) 0 σ A
  simp only [Sb.liftN_zero, projVals_length, projVals_subst] at this
  exact this

theorem ixInCtor_subst (σ : Sb) (np j : Nat) (ix : List Tm) :
    teleSubst (Sb.liftN (np + 1 + j) σ) (ixInCtor np j ix)
      = ixInCtor np j (teleSubst (Sb.liftN np σ) ix) := by
  unfold ixInCtor
  apply teleSubst_comm
  funext i
  show Sb.liftN (np + 1 + j) σ (if i < np then i + j else i + j + 1)
    = (Sb.liftN np σ i).subst (Sb.ren fun i => if i < np then i + j else i + j + 1)
  by_cases hi : i < np
  · rw [ite_eq_left hi, Sb.liftN_apply_lt σ (show i + j < np + 1 + j by omega),
      Sb.liftN_apply_lt σ hi]
    simp [Sv.subst, Sb.ren, hi]
  · rw [ite_eq_right hi, Sb.liftN_apply, ite_eq_right (by omega), Sb.liftN_apply, ite_eq_right hi,
      Sv.rename_eq_subst, Sv.rename_eq_subst, Sv.subst_ren_subst,
      show i + j + 1 - (np + 1 + j) = i - np by omega]
    congr 1
    funext x
    simp only [Sb.ren, ite_eq_right (show ¬ (x + np < np) by omega)]
    congr 1
    omega

theorem psInCtor_subst (σ : Sb) (ps : List Tm) :
    teleSubst (Sb.liftN 1 σ) (psInCtor ps) = psInCtor (teleSubst σ ps) := by
  unfold psInCtor
  apply teleSubst_comm
  funext i
  show Sb.liftN 1 σ (i + 1) = (σ i).subst (Sb.ren (· + 1))
  rw [Sb.liftN_apply, ite_eq_right (by omega), Sv.rename_eq_subst]
  simp

/-- Strict positivity is preserved by a substitution below the slot. -/
theorem PosAt.subst {d : Nat} {t : Tm} (σ : Sb) (h : PosAt d t) :
    PosAt d (t.subst (Sb.liftN (d + 1) σ)) := by
  obtain ⟨t', rfl⟩ := h
  refine ⟨t'.subst (Sb.liftN d σ), ?_⟩
  rw [Tm.rename_eq_subst, Tm.rename_eq_subst]
  apply Tm.subst_comm
  funext i
  show Sb.liftN (d + 1) σ (skipAt d i) = (Sb.liftN d σ i).subst (Sb.ren (skipAt d))
  by_cases hi : i < d
  · rw [show skipAt d i = i by simp [skipAt, hi], Sb.liftN_apply_lt σ (show i < d + 1 by omega),
      Sb.liftN_apply_lt σ hi]
    simp [Sv.subst, Sb.ren, skipAt, hi]
  · rw [show skipAt d i = i + 1 by simp [skipAt, hi], Sb.liftN_apply, ite_eq_right (by omega),
      Sb.liftN_apply, ite_eq_right hi, Sv.rename_eq_subst, Sv.rename_eq_subst, Sv.subst_ren_subst,
      show i + 1 - (d + 1) = i - d by omega]
    congr 1
    funext x
    simp only [Sb.ren, skipAt, ite_eq_right (show ¬ (x + d < d) by omega)]
    congr 1

theorem fixedAt_subst (σ : Sb) (fs : List Fix) (k : Nat) :
    fixedAt (Fix.substList σ fs) k = (fixedAt fs k).map (·.subst σ) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    cases f with
    | mk j v =>
      simp only [Fix.substList, Fix.subst, fixedAt, List.find?_cons] at ih ⊢
      by_cases h : j = k
      · simp [h]
      · have hb : (j == k) = false := by simpa using h
        simp only [hb]
        exact ih

theorem Entry.isDecl_subst (σ : Sb) (e : Entry) : (e.subst σ).isDecl = e.isDecl := by
  cases e <;> rfl

theorem Entry.isOpaque_subst (σ : Sb) (e : Entry) : (e.subst σ).isOpaque = e.isOpaque := by
  cases e <;> rfl

theorem hypPositionsFrom_subst : ∀ (s : Segment) (σ : Sb) (k : Nat),
    hypPositionsFrom k (Entry.substList σ s) = hypPositionsFrom k s
  | [], _, _ => rfl
  | e :: s, σ, k => by
    cases e <;> simp only [Entry.substList, Entry.subst, hypPositionsFrom] <;>
      rw [hypPositionsFrom_subst s σ.lift (k + 1)]

theorem hypPositions_subst (σ : Sb) (s : Segment) :
    hypPositions (Entry.substList σ s) = hypPositions s := hypPositionsFrom_subst s σ 0

theorem all_substList (p : Entry → Bool) (hp : ∀ τ e, p (e.subst τ) = p e) :
    ∀ (s : Segment) (σ : Sb), (Entry.substList σ s).all p = s.all p
  | [], _ => rfl
  | e :: s, σ => by
    simp only [Entry.substList, List.all_cons, hp, all_substList p hp s σ.lift]

theorem isRecord_subst (σ : Sb) (s : Segment) :
    Segment.isRecord (Entry.substList σ s) = Segment.isRecord s := by
  unfold Segment.isRecord
  apply all_substList
  intro τ e
  cases e <;> rfl

theorem substList_length : ∀ (σ : Sb) (s : Segment), (Entry.substList σ s).length = s.length
  | _, [] => rfl
  | σ, _ :: s => by simp [Entry.substList, substList_length σ.lift s]

/-! ## Inserting an entry below a segment -/

theorem Ctx.extend_cons (Γ : Ctx) (e : Entry) (s : Segment) :
    Γ.extend (e :: s) = Ctx.extend (e :: Γ) s := by
  simp [Ctx.extend]

theorem Ctx.ins_extend (E : Entry) : ∀ (s : Segment) {k : Nat} {Γ : Ctx}, k ≤ Γ.length →
    (Γ.extend s).ins E (s.length + k)
      = (Γ.ins E k).extend (Entry.substList (Sb.ren (skipAt k)) s)
  | [], _, _, _ => by simp [Ctx.extend, Entry.substList]
  | e :: s, k, Γ, hk => by
    rw [Ctx.extend_cons, List.length_cons, show s.length + 1 + k = s.length + (k + 1) by omega,
      Ctx.ins_extend E s (Γ := e :: Γ) (by simp; omega)]
    simp only [Entry.substList, Ctx.ins, Ctx.extend_cons, Sb.lift_ren, liftRen_skipAt]
    rfl

end Unit.Kernel
