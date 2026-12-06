module

public import UnitProof.Kernel.Subst

/-!
# More substitution lemmas: identity, lifting, entries and telescopes

UnitProof/Kernel/SubstMore.lean -- the identity substitution, the closed form
of `Sb.liftN`, the commutation of `Sb.prepend` with substitution, and
composition of substitutions in telescopes, fields, constructors and entries.

## Main results

* `Unit.Kernel.Tm.subst_id`: the identity substitution.
* `Unit.Kernel.Sb.liftN_apply`: `Sb.liftN n τ` in closed form.
* `Unit.Kernel.Tm.subst_prepend_comm`: substituting values for the top slots
  commutes with substitution below them.
* `Unit.Kernel.Entry.subst_subst_of`: composition in entries.
-/

@[expose] public section

namespace Unit.Kernel

/-! ## Composition under a hypothesis -/

theorem Tm.subst_subst_of {σ τ θ : Sb} (h : CompH σ τ θ) (t : Tm) :
    (t.subst σ).subst τ = t.subst θ :=
  Tm.subst_subst_gen CompH (fun _ _ _ h => h) (fun _ _ _ => CompH.lift) _ _ _ h t

theorem Sv.subst_subst_of {σ τ θ : Sb} (h : CompH σ τ θ) (x : Sv) :
    (x.subst σ).subst τ = x.subst θ :=
  Sv.subst_subst_gen CompH (fun _ _ _ h => h) (fun _ _ _ => CompH.lift) _ _ _ h x

theorem CompH.liftN {σ τ θ : Sb} (h : CompH σ τ θ) (n : Nat) :
    CompH (Sb.liftN n σ) (Sb.liftN n τ) (Sb.liftN n θ) :=
  liftN_closed CompH (fun _ _ _ => CompH.lift) n σ τ θ h

theorem CompH.comp (σ τ : Sb) : CompH σ τ (Sb.comp σ τ) := fun _ => rfl

/-! ## The identity substitution -/

/-- `σ` is the identity -/
def IdH (σ : Sb) : Prop := ∀ i, σ i = .v i

theorem IdH.lift {σ : Sb} (h : IdH σ) : IdH σ.lift := by
  intro i; cases i with
  | zero => rfl
  | succ i => show (σ i).rename (· + 1) = _; rw [h i]; rfl

theorem Lvl.subst_id_gen {σ : Sb} (h : IdH σ) : ∀ l : Lvl, l.subst σ = l
  | .var i => by simp only [Lvl.subst, h i]
  | .zero => rfl
  | .suc l => by rw [Lvl.subst, Lvl.subst_id_gen h l]
  | .max a b => by rw [Lvl.subst, Lvl.subst_id_gen h a, Lvl.subst_id_gen h b]

theorem Cstr.subst_id_gen {σ : Sb} (h : IdH σ) (c : Cstr) : c.subst σ = c := by
  simp only [Cstr.subst, Lvl.subst_id_gen h]

theorem IdH.liftN {σ : Sb} (h : IdH σ) : ∀ n, IdH (Sb.liftN n σ)
  | 0 => h
  | n + 1 => IdH.lift (IdH.liftN h n)

mutual
theorem Tm.subst_id_gen (σ : Sb) (h : IdH σ) : ∀ t : Tm, t.subst σ = t
  | .ref i st => by rw [Tm.subst_ref, h i, Step.substList_id_gen σ h st]; rfl
  | .U x0 => by rw [Tm.subst, Lvl.subst_id_gen h x0]
  | .pi x0 x1 => by rw [Tm.subst, Tm.subst_id_gen σ h x0, Tm.subst_id_gen _ (IdH.lift h) x1]
  | .lam x0 => by rw [Tm.subst, Tm.subst_id_gen _ (IdH.lift h) x0]
  | .app x0 x1 => by rw [Tm.subst, Tm.subst_id_gen σ h x0, Tm.subst_id_gen σ h x1]
  | .sig x0 x1 => by rw [Tm.subst, Tm.subst_id_gen σ h x0, Tm.subst_id_gen _ (IdH.lift h) x1]
  | .pair x0 x1 => by rw [Tm.subst, Tm.subst_id_gen σ h x0, Tm.subst_id_gen σ h x1]
  | .fst x0 => by rw [Tm.subst, Tm.subst_id_gen σ h x0]
  | .snd x0 => by rw [Tm.subst, Tm.subst_id_gen σ h x0]
  | .id x0 x1 x2 => by rw [Tm.subst, Tm.subst_id_gen σ h x0, Tm.subst_id_gen σ h x1, Tm.subst_id_gen σ h x2]
  | .refl x0 => by rw [Tm.subst, Tm.subst_id_gen σ h x0]
  | .J x0 x1 x2 x3 x4 x5 => by rw [Tm.subst, Tm.subst_id_gen σ h x0, Tm.subst_id_gen σ h x1, Tm.subst_id_gen σ h x2, Tm.subst_id_gen σ h x3, Tm.subst_id_gen σ h x4, Tm.subst_id_gen σ h x5]
  | .lpi x0 => by rw [Tm.subst, Tm.subst_id_gen _ (IdH.lift h) x0]
  | .llam x0 => by rw [Tm.subst, Tm.subst_id_gen _ (IdH.lift h) x0]
  | .lapp x0 x1 => by rw [Tm.subst, Tm.subst_id_gen σ h x0, Lvl.subst_id_gen h x1]
  | .cpi x0 x1 => by rw [Tm.subst, Cstr.subst_id_gen h x0, Tm.subst_id_gen _ (IdH.lift h) x1]
  | .letE x0 x1 x2 => by rw [Tm.subst, Tm.subst_id_gen σ h x0, Tm.subst_id_gen σ h x1, Tm.subst_id_gen _ (IdH.lift h) x2]
  | .con x0 x1 => by rw [Tm.subst, Tm.substList_id_gen σ h x1]
  | .split x0 => by rw [Tm.subst, Br.substList_id_gen σ h x0]
  | .recT x0 x1 => by rw [Tm.subst, Tm.subst_id_gen σ h x0, Fix.substList_id_gen σ h x1]
  | .new x0 x1 => by rw [Tm.subst, Tm.subst_id_gen σ h x0, Tm.substList_id_gen σ h x1]
  | .proj x0 x1 => by rw [Tm.subst, Tm.subst_id_gen σ h x0]

theorem Tm.substList_id_gen (σ : Sb) (h : IdH σ) : ∀ ts : List Tm, Tm.substList σ ts = ts
  | [] => rfl
  | t :: ts => by rw [Tm.substList, Tm.subst_id_gen σ h t, Tm.substList_id_gen σ h ts]

theorem Arg.subst_id_gen (σ : Sb) (h : IdH σ) : ∀ a : Arg, a.subst σ = a
  | .tm t => by rw [Arg.subst, Tm.subst_id_gen σ h t]
  | .lv l => by rw [Arg.subst, Lvl.subst_id_gen h l]

theorem Arg.substList_id_gen (σ : Sb) (h : IdH σ) : ∀ as : List Arg, Arg.substList σ as = as
  | [] => rfl
  | a :: as => by rw [Arg.substList, Arg.subst_id_gen σ h a, Arg.substList_id_gen σ h as]

theorem Step.subst_id_gen (σ : Sb) (h : IdH σ) : ∀ s : Step, s.subst σ = s
  | .mk as k => by rw [Step.subst, Arg.substList_id_gen σ h as]

theorem Step.substList_id_gen (σ : Sb) (h : IdH σ) :
    ∀ ss : List Step, Step.substList σ ss = ss
  | [] => rfl
  | s :: ss => by rw [Step.substList, Step.subst_id_gen σ h s, Step.substList_id_gen σ h ss]

theorem Fix.subst_id_gen (σ : Sb) (h : IdH σ) : ∀ f : Fix, f.subst σ = f
  | .mk k v => by rw [Fix.subst, Tm.subst_id_gen σ h v]

theorem Fix.substList_id_gen (σ : Sb) (h : IdH σ) : ∀ fs : List Fix, Fix.substList σ fs = fs
  | [] => rfl
  | f :: fs => by rw [Fix.substList, Fix.subst_id_gen σ h f, Fix.substList_id_gen σ h fs]

theorem Br.subst_id_gen (σ : Sb) (h : IdH σ) : ∀ b : Br, b.subst σ = b
  | .mk n b => by rw [Br.subst, Tm.subst_id_gen _ (IdH.liftN h n) b]

theorem Br.substList_id_gen (σ : Sb) (h : IdH σ) : ∀ bs : List Br, Br.substList σ bs = bs
  | [] => rfl
  | b :: bs => by rw [Br.substList, Br.subst_id_gen σ h b, Br.substList_id_gen σ h bs]
end

theorem Sv.subst_id_gen {σ : Sb} (h : IdH σ) : ∀ x : Sv, x.subst σ = x
  | .v i => h i
  | .t u => by rw [Sv.subst, Tm.subst_id_gen σ h u]
  | .l m => by rw [Sv.subst, Lvl.subst_id_gen h m]

/-- the identity substitution -/
theorem Tm.subst_id (t : Tm) : t.subst (fun i => .v i) = t := Tm.subst_id_gen _ (fun _ => rfl) t

theorem Sv.rename_rename (ρ ρ' : Nat → Nat) (x : Sv) :
    (x.rename ρ).rename ρ' = x.rename (fun i => ρ' (ρ i)) := by
  rw [Sv.rename_eq_subst, Sv.rename_eq_subst, Sv.rename_eq_subst, Sv.subst_ren_subst]; rfl

/-! ## Lifting in closed form -/

theorem Sb.liftN_apply (τ : Sb) :
    ∀ n i, Sb.liftN n τ i = if i < n then .v i else (τ (i - n)).rename (· + n)
  | 0, i => by
    simp only [Nat.not_lt_zero, ite_false, Nat.sub_zero]
    show τ i = _
    rw [Sv.rename_eq_subst, Sv.subst_id_gen (σ := Sb.ren fun x => x + 0) (fun _ => rfl)]
  | n + 1, 0 => by simp; rfl
  | n + 1, i + 1 => by
    show (Sb.liftN n τ i).rename (· + 1) = _
    rw [Sb.liftN_apply τ n i]
    by_cases hi : i < n
    · simp [hi]; rfl
    · simp only [hi, ite_false, Nat.add_lt_add_iff_right, Sv.rename_rename]
      congr 2
      omega

/-! ## Values for the top slots commute with substitution below them -/

theorem Sb.prepend_comm (vs : List Sv) (k : Nat) (τ : Sb) (i : Nat) :
    (Sb.prepend vs k i).subst (Sb.liftN k τ)
      = (Sb.liftN vs.length τ i).subst (Sb.prepend (vs.map (·.subst (Sb.liftN k τ))) k) := by
  rw [Sb.liftN_apply τ vs.length i]
  by_cases hi : i < vs.length
  · rw [ite_eq_left hi]
    show (Sb.prepend vs k i).subst (Sb.liftN k τ) = Sb.prepend _ k i
    have hl : vs.length - 1 - i < vs.length := by omega
    simp only [Sb.prepend, List.length_map, ite_eq_left hi, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_eq_getElem hl, Option.map_some, Option.getD_some]
  · rw [ite_eq_right hi]
    have e1 : Sb.prepend vs k i = .v (i - vs.length + k) := by
      simp only [Sb.prepend, ite_eq_right hi]
    rw [e1]
    show Sb.liftN k τ (i - vs.length + k) = _
    rw [Sb.liftN_apply, ite_eq_right (by omega), Sv.rename_eq_subst, Sv.rename_eq_subst,
      Sv.subst_ren_subst]
    have : i - vs.length + k - k = i - vs.length := by omega
    rw [this]
    congr 1
    funext j
    simp only [Sb.prepend, List.length_map, Sb.ren]
    rw [ite_eq_right (by omega)]
    congr 1
    omega

/-- Substituting the values `vs` for the top slots (seen under `k` further
slots) commutes with a substitution `τ` of the slots below them. -/
theorem Tm.subst_prepend_comm (vs : List Sv) (k : Nat) (τ : Sb) (t : Tm) :
    (t.subst (Sb.prepend vs k)).subst (Sb.liftN k τ)
      = (t.subst (Sb.liftN vs.length τ)).subst
          (Sb.prepend (vs.map (·.subst (Sb.liftN k τ))) k) := by
  rw [Tm.subst_subst, Tm.subst_subst]
  congr 1
  funext i
  exact Sb.prepend_comm vs k τ i

/-! ## Telescopes, fields, constructors and entries -/

theorem teleSubst_length (σ : Sb) : ∀ Θ : List Tm, (teleSubst σ Θ).length = Θ.length
  | [] => rfl
  | _ :: Θ => by simp [teleSubst, teleSubst_length _ Θ]

theorem teleSubst_subst_of :
    ∀ (Θ : List Tm) {σ τ θ : Sb}, CompH σ τ θ → teleSubst τ (teleSubst σ Θ) = teleSubst θ Θ
  | [], _, _, _, _ => rfl
  | A :: Θ, _, _, _, h => by
    simp only [teleSubst, Tm.subst_subst_of h, teleSubst_subst_of Θ h.lift]

theorem map_subst_subst_of {σ τ θ : Sb} (h : CompH σ τ θ) (ts : List Tm) :
    (ts.map (·.subst σ)).map (·.subst τ) = ts.map (·.subst θ) := by
  simp only [List.map_map, Function.comp_def, Tm.subst_subst_of h]

theorem Field.subst_subst_of {σ τ θ : Sb} (h : CompH σ τ θ) :
    ∀ f : Field, (f.subst σ).subst τ = f.subst θ
  | .arg A => by simp only [Field.subst, Tm.subst_subst_of h]
  | .recur Δ es => by
    simp only [Field.subst, teleSubst_subst_of Δ h, teleSubst_length,
      map_subst_subst_of (h.liftN _)]

theorem fieldsSubst_length (σ : Sb) : ∀ fs : List Field, (fieldsSubst σ fs).length = fs.length
  | [] => rfl
  | _ :: fs => by simp [fieldsSubst, fieldsSubst_length _ fs]

theorem fieldsSubst_subst_of :
    ∀ (fs : List Field) {σ τ θ : Sb}, CompH σ τ θ →
      fieldsSubst τ (fieldsSubst σ fs) = fieldsSubst θ fs
  | [], _, _, _, _ => rfl
  | f :: fs, _, _, _, h => by
    simp only [fieldsSubst, Field.subst_subst_of h, fieldsSubst_subst_of fs h.lift]

theorem Ctor.subst_subst_of {σ τ θ : Sb} (h : CompH σ τ θ) (c : Ctor) :
    (c.subst σ).subst τ = c.subst θ := by
  simp only [Ctor.subst, fieldsSubst_subst_of _ h, fieldsSubst_length,
    map_subst_subst_of (h.liftN _)]

theorem Cstr.subst_subst_of {σ τ θ : Sb} (h : CompH σ τ θ) (c : Cstr) :
    (c.subst σ).subst τ = c.subst θ := Cstr.subst_subst_gen h c

mutual
theorem Entry.subst_subst_of {σ τ θ : Sb} (h : CompH σ τ θ) :
    ∀ e : Entry, (e.subst σ).subst τ = e.subst θ
  | .hyp A => by simp only [Entry.subst, Tm.subst_subst_of h]
  | .defn A t => by simp only [Entry.subst, Tm.subst_subst_of h]
  | .lvl => rfl
  | .cstr c => by simp only [Entry.subst, Cstr.subst_subst_of h]
  | .data ps ix l cs => by
    simp only [Entry.subst, teleSubst_subst_of ps h, teleSubst_length,
      teleSubst_subst_of ix (h.liftN _), Lvl.subst_subst_gen h, List.map_map,
      Function.comp_def, Ctor.subst_subst_of (h.liftN _)]
  | .seg k s => by rw [Entry.subst, Entry.subst, Entry.subst, Entry.substList_subst_of h s]

theorem Entry.substList_subst_of {σ τ θ : Sb} (h : CompH σ τ θ) :
    ∀ s : List Entry, Entry.substList τ (Entry.substList σ s) = Entry.substList θ s
  | [] => rfl
  | e :: s => by
    rw [Entry.substList, Entry.substList, Entry.substList, Entry.subst_subst_of h e,
      Entry.substList_subst_of h.lift s]
end

/-- composition of substitutions in an entry -/
theorem Entry.subst_subst (σ τ : Sb) (e : Entry) :
    (e.subst σ).subst τ = e.subst (Sb.comp σ τ) := Entry.subst_subst_of (CompH.comp σ τ) e

end Unit.Kernel
