module

public import UnitProof.Kernel.SubstMore

/-!
# Lookup and references under substitution

UnitProof/Kernel/Resolve.lean -- what a reference denotes commutes with
substitution, and looking up a slot of a context commutes with inserting an
entry (weakening).

## Main definitions

* `Unit.Kernel.Ctx.ins`: insert an entry at a depth of a context, renaming
  the entries above it by `skipAt`.

## Main results

* `Unit.Kernel.resolveFrom_subst`: `resolveFrom` commutes with substitution.
* `Unit.Kernel.Ctx.lookup_ins`, `Unit.Kernel.resolve_ins`: lookup and
  resolution in a context with an inserted entry.
-/

@[expose] public section

namespace Unit.Kernel

/-! ## Renaming entries -/

theorem Entry.rename_rename (ρ ρ' : Nat → Nat) (e : Entry) :
    (e.rename ρ).rename ρ' = e.rename (fun i => ρ' (ρ i)) := by
  simp only [Entry.rename, Entry.subst_subst]; rfl

theorem Entry.subst_congr {σ τ : Sb} (h : ∀ i, σ i = τ i) (e : Entry) : e.subst σ = e.subst τ := by
  rw [show σ = τ from funext h]

/-! ## Adding a step to a reference -/

theorem Tm.addStep_subst (τ : Sb) (s : Step) : ∀ pre : Tm,
    (pre.addStep s).subst τ = (pre.subst τ).addStep (s.subst τ)
  | .ref i st => by
    simp only [Tm.addStep, Tm.subst_ref, Step.substList_append, Step.substList]
    cases τ i with
    | v j => rfl
    | l m => rfl
    | t u => cases u <;> simp [Sv.refAt]
  | .U _ | .pi .. | .lam _ | .app .. | .sig .. | .pair .. | .fst _ | .snd _ | .id ..
  | .refl _ | .J .. | .lpi _ | .llam _ | .lapp .. | .cpi .. | .letE .. | .con ..
  | .split _ | .recT .. | .new .. | .proj .. => rfl

/-! ## The values of the slots of an instance -/

/-- a value that is not a variable -/
def Sv.notVar : Sv → Prop
  | .v _ => False
  | _ => True

theorem segVals_notVar (self : Nat → Tm) :
    ∀ (s : Segment) (as : List Arg) (k : Nat), ∀ x ∈ segVals self s as k, x.notVar
  | [], _, _ => by simp [segVals]
  | e :: s, as, k => by
    intro x hx
    cases e <;> rcases as with _ | ⟨_ | _, rest⟩ <;>
      simp only [segVals, List.mem_cons] at hx <;>
      rcases hx with rfl | hx <;>
      first | trivial | exact segVals_notVar self s _ _ x hx

theorem segVals_length (self : Nat → Tm) :
    ∀ (s : Segment) (as : List Arg) (k : Nat), (segVals self s as k).length = s.length
  | [], _, _ => by simp [segVals]
  | e :: s, as, k => by
    cases e <;> rcases as with _ | ⟨_ | _, rest⟩ <;>
      simp only [segVals, List.length_cons, segVals_length self s]

theorem segVals_subst (τ : Sb) (self self' : Nat → Tm) (hs : ∀ k, self' k = (self k).subst τ) :
    ∀ (s : Segment) (σ : Sb) (as : List Arg) (k : Nat),
      segVals self' (Entry.substList σ s) (Arg.substList τ as) k
        = (segVals self s as k).map (Sv.subst τ)
  | [], _, _, _ => by simp [segVals, Entry.substList]
  | e :: s, σ, as, k => by
    cases e <;> rcases as with _ | ⟨_ | _, rest⟩ <;>
      simp only [segVals, Entry.substList, Entry.subst, Arg.substList, Arg.subst, List.map_cons,
        Sv.subst, hs, Tm.subst, Lvl.subst, List.cons.injEq, true_and] <;>
      first
      | exact (by simpa only [Arg.substList, Arg.subst] using
          segVals_subst τ self self' hs s σ.lift rest (k + 1))
      | exact (by simpa only [Arg.substList, Arg.subst] using
          segVals_subst τ self self' hs s σ.lift [] (k + 1))
      | exact (by simpa only [Arg.substList, Arg.subst] using
          segVals_subst τ self self' hs s σ.lift (.tm ‹_› :: rest) (k + 1))
      | exact (by simpa only [Arg.substList, Arg.subst] using
          segVals_subst τ self self' hs s σ.lift (.lv ‹_› :: rest) (k + 1))

/-! ## Resolving a reference under substitution -/

/-- a parameter of an instance becomes a definition, whose body is its argument -/
def hypToDefn : Entry → Option Sv → Entry
  | .hyp A, some (.t a) => .defn A a
  | e', _ => e'

theorem resolveFrom_cons_seg (s : Segment) (as : List Arg) (j : Nat) (rest : List Step)
    (pre : Tm) :
    resolveFrom (.seg .module s) pre (.mk as j :: rest) =
      match s[j]? with
      | none => none
      | some ej =>
        resolveFrom
          (hypToDefn
            (ej.subst (Sb.prepend
              ((segVals (fun k => pre.addStep (.mk as k)) s as 0).take j) 0))
            (segVals (fun k => pre.addStep (.mk as k)) s as 0)[j]?)
          (pre.addStep (.mk as j)) rest := by
  simp only [resolveFrom]
  cases s[j]? with
  | none => rfl
  | some ej =>
    simp only
    congr 1

theorem hypToDefn_subst (τ : Sb) (e : Entry) (x : Option Sv)
    (hx : ∀ y, x = some y → y.notVar) :
    (hypToDefn e x).subst τ = hypToDefn (e.subst τ) (x.map (Sv.subst τ)) := by
  cases e <;> rcases x with _ | ⟨_ | _ | _⟩ <;>
    first | rfl | exact absurd (hx _ rfl) id

theorem Sb.liftN_lift (σ : Sb) : ∀ j, Sb.liftN j σ.lift = Sb.liftN (j + 1) σ
  | 0 => rfl
  | j + 1 => by
    show Sb.lift (Sb.liftN j σ.lift) = Sb.lift (Sb.liftN (j + 1) σ)
    rw [Sb.liftN_lift σ j]

theorem substList_getElem? :
    ∀ (s : List Entry) (σ : Sb) (j : Nat),
      (Entry.substList σ s)[j]? = s[j]?.map (·.subst (Sb.liftN j σ))
  | [], _, _ => rfl
  | e :: s, σ, 0 => rfl
  | e :: s, σ, j + 1 => by
    simp only [Entry.substList, List.getElem?_cons_succ, substList_getElem? s σ.lift j,
      Sb.liftN_lift]

theorem Entry.subst_prepend_comm (vs : List Sv) (τ : Sb) (e : Entry) :
    (e.subst (Sb.prepend vs 0)).subst τ
      = (e.subst (Sb.liftN vs.length τ)).subst (Sb.prepend (vs.map (Sv.subst τ)) 0) := by
  rw [Entry.subst_subst, Entry.subst_subst]
  exact Entry.subst_congr (fun i => Sb.prepend_comm vs 0 τ i) e

/-- **`resolveFrom` commutes with substitution.** -/
theorem resolveFrom_subst (τ : Sb) :
    ∀ (st : List Step) (e : Entry) (pre : Tm),
      resolveFrom (e.subst τ) (pre.subst τ) (Step.substList τ st)
        = (resolveFrom e pre st).map (·.subst τ)
  | [], _, _ => rfl
  | .mk as j :: rest, e, pre => by
    cases e with
    | seg k s =>
      cases k with
      | record => rfl
      | module =>
        simp only [Step.substList, Step.subst, Entry.subst]
        rw [resolveFrom_cons_seg, resolveFrom_cons_seg, substList_getElem?]
        have hv := segVals_subst τ (fun k => pre.addStep (.mk as k))
          (fun k => (pre.subst τ).addStep (.mk (Arg.substList τ as) k))
          (fun k => by rw [Tm.addStep_subst]; rfl) s τ as 0
        rw [hv]
        cases hj : s[j]? with
        | none => rfl
        | some ej =>
          have hjl : j < s.length := by
            rcases List.getElem?_eq_some_iff.mp hj with ⟨h, _⟩; exact h
          simp only [Option.map_some]
          have htl : ((segVals (fun k => pre.addStep (.mk as k)) s as 0).take j).length = j := by
            simp [segVals_length]; omega
          have hc := Entry.subst_prepend_comm
            ((segVals (fun k => pre.addStep (.mk as k)) s as 0).take j) τ ej
          rw [htl] at hc
          rw [← List.map_take, ← hc, List.getElem?_map, ← hypToDefn_subst]
          · have ha := Tm.addStep_subst τ (.mk as j) pre
            simp only [Step.subst] at ha
            rw [← ha]
            exact resolveFrom_subst τ rest _ _
          · intro y hy
            exact segVals_notVar _ s as 0 y (List.mem_of_getElem? hy)
    | _ => rfl

/-! ## Inserting an entry into a context -/

/-- Insert the entry `E` at depth `k` of a context: the `k` entries above it
are renamed by `skipAt`, to skip its slot. -/
def Ctx.ins (E : Entry) : Nat → Ctx → Ctx
  | 0, Γ => E :: Γ
  | k + 1, e :: Γ => e.rename (skipAt k) :: Ctx.ins E k Γ
  | _ + 1, [] => [E]

theorem skipAt_zero : skipAt 0 = (· + 1) := by
  funext i; simp [skipAt]

theorem skipAt_succ_zero (k : Nat) : skipAt (k + 1) 0 = 0 := by simp [skipAt]

theorem skipAt_succ_succ (k i : Nat) : skipAt (k + 1) (i + 1) = skipAt k i + 1 := by
  simp only [skipAt]; split <;> split <;> omega

theorem liftRen_skipAt (k : Nat) : liftRen (skipAt k) = skipAt (k + 1) := by
  funext i; cases i with
  | zero => rfl
  | succ i => rw [skipAt_succ_succ]; rfl

theorem Ctx.lookup_zero (e : Entry) (Γ : Ctx) : Ctx.lookup (e :: Γ) 0 = some (e.rename (· + 1)) :=
  rfl

theorem Ctx.lookup_cons_succ (e : Entry) (Γ : Ctx) (i : Nat) :
    Ctx.lookup (e :: Γ) (i + 1) = (Ctx.lookup Γ i).map (·.rename (· + 1)) := by
  simp only [Ctx.lookup, List.getElem?_cons_succ, Option.map_map, Function.comp_def,
    Entry.rename_rename]
  congr 2

theorem Ctx.lookup_ins (E : Entry) :
    ∀ (k : Nat) (Γ : Ctx), k ≤ Γ.length → ∀ i,
      Ctx.lookup (Γ.ins E k) (skipAt k i) = (Ctx.lookup Γ i).map (·.rename (skipAt k))
  | 0, Γ, _, i => by
    rw [skipAt_zero]
    exact Ctx.lookup_cons_succ E Γ i
  | k + 1, [], hk, _ => absurd hk (by simp)
  | k + 1, e :: Γ, hk, 0 => by
    simp only [Ctx.ins, skipAt_succ_zero, Ctx.lookup_zero, Option.map_some, Entry.rename_rename]
    congr 2; funext x; rw [skipAt_succ_succ]
  | k + 1, e :: Γ, hk, i + 1 => by
    simp only [Ctx.ins, skipAt_succ_succ, Ctx.lookup_cons_succ,
      Ctx.lookup_ins E k Γ (by simp at hk; omega) i, Option.map_map, Function.comp_def,
      Entry.rename_rename]

/-- Resolving a reference after a renaming that commutes with lookup. -/
theorem resolve_rename {Γ Γ' : Ctx} {ρ : Nat → Nat} {i : Nat}
    (hl : Ctx.lookup Γ' (ρ i) = (Ctx.lookup Γ i).map (·.rename ρ)) (st : List Step) :
    resolve Γ' (ρ i) (Step.renameList ρ st) = (resolve Γ i st).map (·.rename ρ) := by
  unfold resolve
  rw [hl]
  cases Γ.lookup i with
  | none => rfl
  | some e =>
    simp only [Option.map_some, Entry.rename, Step.renameList_eq_subst]
    exact resolveFrom_subst (Sb.ren ρ) st e (.ref i [])

/-- resolving a reference in a context with an inserted entry -/
theorem resolve_ins (E : Entry) {k : Nat} {Γ : Ctx} (hk : k ≤ Γ.length) (i : Nat)
    (st : List Step) :
    resolve (Γ.ins E k) (skipAt k i) (Step.renameList (skipAt k) st)
      = (resolve Γ i st).map (·.rename (skipAt k)) :=
  resolve_rename (Ctx.lookup_ins E k Γ hk i) st

end Unit.Kernel
