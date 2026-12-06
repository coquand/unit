module

public import UnitProof.Kernel.CtxConv

/-!
# The types of the entries of a valid context

UnitProof/Kernel/EntryTypes.lean -- in a valid context, the type of a
hypothesis or of a definition, seen from the whole context, is a type, and
the body of a definition has its type. This is the case of a reference
without instances in presupposition: the type of a variable is a type.

## Main results

* `Unit.Kernel.IsType.shiftN`, `Unit.Kernel.HasType.shiftN`: a judgement in
  a suffix of a valid context holds in the whole context, shifted.
* `Unit.Kernel.ValidContext.lookup_hyp`, `Unit.Kernel.ValidContext.lookup_defn`:
  the types (and bodies) of the entries a slot refers to.
* `Unit.Kernel.HasType.ref_root_isType`: the type of a variable (a
  hypothesis or a definition) is a type.
-/

@[expose] public section

namespace Unit.Kernel

theorem Tm.shift_zero (t : Tm) : t.shift 0 = t := by
  rw [Tm.shift, Tm.rename_eq_subst]; exact Tm.subst_id t

theorem Tm.shift_shift (t : Tm) (m n : Nat) : (t.shift m).shift n = t.shift (m + n) := by
  simp only [Tm.shift, Tm.rename_rename]
  congr 1; funext i; omega

theorem Tm.subst_wk0 (t : Tm) : t.subst (wk 0) = t.shift 1 := by
  rw [wk_zero, Tm.shift, Tm.rename_eq_subst]

theorem List.drop_cons_getElem {Γ : Ctx} {n : Nat} (h : n < Γ.length) :
    Γ.drop n = Γ[n] :: Γ.drop (n + 1) :=
  List.drop_eq_getElem_cons h

/-- A type in a suffix of a valid context is a type in the whole context,
shifted over the entries in between. -/
theorem IsType.shiftN {Γ : Ctx} (hv : ValidContext Γ) :
    ∀ (n : Nat) {A : Tm}, n ≤ Γ.length → IsType (Γ.drop n) A → IsType Γ (A.shift n)
  | 0, A, _, h => by simpa [Tm.shift_zero] using h
  | n + 1, A, hn, h => by
    have hlt : n < Γ.length := by omega
    have hd := List.drop_cons_getElem hlt
    have hE : ValidContext (Γ[n] :: (Γ.drop (n + 1)).drop 0) := by
      simpa [← hd] using hv.allValid n (by omega)
    have h1 := IsType.wk Γ[n] h 0 (Nat.zero_le _) hE
    simp only [Ctx.ins, ← hd, Tm.subst_wk0] at h1
    have := IsType.shiftN hv n (by omega) h1
    rwa [Tm.shift_shift, Nat.add_comm] at this

/-- A typing in a suffix of a valid context is a typing in the whole
context, shifted over the entries in between. -/
theorem HasType.shiftN {Γ : Ctx} (hv : ValidContext Γ) :
    ∀ (n : Nat) {t A : Tm}, n ≤ Γ.length → HasType (Γ.drop n) t A →
      HasType Γ (t.shift n) (A.shift n)
  | 0, t, A, _, h => by simpa [Tm.shift_zero] using h
  | n + 1, t, A, hn, h => by
    have hlt : n < Γ.length := by omega
    have hd := List.drop_cons_getElem hlt
    have hE : ValidContext (Γ[n] :: (Γ.drop (n + 1)).drop 0) := by
      simpa [← hd] using hv.allValid n (by omega)
    have h1 := HasType.wk Γ[n] h 0 (Nat.zero_le _) hE
    simp only [Ctx.ins, ← hd, Tm.subst_wk0] at h1
    have := HasType.shiftN hv n (by omega) h1
    rwa [Tm.shift_shift, Tm.shift_shift, Nat.add_comm] at this

/-- the entry at slot `i` of a valid context is valid in the context after it -/
theorem ValidContext.entry {Γ : Ctx} (hv : ValidContext Γ) {i : Nat} (hi : i < Γ.length) :
    ValidContext (Γ[i] :: Γ.drop (i + 1)) := by
  rw [← List.drop_cons_getElem hi]; exact hv.allValid i (by omega)

/-- The type of a hypothesis of a valid context, seen from the whole
context, is a type. -/
theorem ValidContext.lookup_hyp {Γ : Ctx} (hv : ValidContext Γ) {i : Nat} {A : Tm}
    (h : Γ.lookup i = some (.hyp A)) : IsType Γ A := by
  unfold Ctx.lookup at h
  cases hi : Γ[i]? with
  | none => simp [hi] at h
  | some e =>
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hi
    simp only [hi, Option.map_some, Option.some.injEq] at h
    have he := hv.entry hlt
    cases hc : Γ[i] with
    | hyp A0 =>
      rw [hc] at h he
      simp only [Entry.rename, Entry.subst, Entry.hyp.injEq] at h
      subst h
      cases he with
      | hyp hA =>
        have := IsType.shiftN hv (i + 1) (by omega) hA
        rwa [Tm.shift, Tm.rename_eq_subst] at this
    | _ => rw [hc] at h; simp [Entry.rename, Entry.subst] at h

/-- The type of a definition of a valid context, seen from the whole
context, is a type, and its body has its type. -/
theorem ValidContext.lookup_defn {Γ : Ctx} (hv : ValidContext Γ) {i : Nat} {A t : Tm}
    (h : Γ.lookup i = some (.defn A t)) : IsType Γ A ∧ HasType Γ t A := by
  unfold Ctx.lookup at h
  cases hi : Γ[i]? with
  | none => simp [hi] at h
  | some e =>
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hi
    simp only [hi, Option.map_some, Option.some.injEq] at h
    have he := hv.entry hlt
    cases hc : Γ[i] with
    | defn A0 t0 =>
      rw [hc] at h he
      simp only [Entry.rename, Entry.subst, Entry.defn.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      cases he with
      | defn hA ht =>
        have h1 := IsType.shiftN hv (i + 1) (by omega) hA
        have h2 := HasType.shiftN hv (i + 1) (by omega) ht
        simp only [Tm.shift, Tm.rename_eq_subst] at h1 h2
        exact ⟨h1, h2⟩
    | _ => rw [hc] at h; simp [Entry.rename, Entry.subst] at h

/-- The type of a variable, a hypothesis or a definition reached without
instances, is a type: presupposition for these references. -/
theorem HasType.ref_root_isType {Γ : Ctx} {i : Nat} {e : Entry} {A : Tm}
    (hv : ValidContext Γ) (hr : resolve Γ i [] = some e) (he : e.typeOf = some A)
    (hk : e.isOpaque = false) : IsType Γ A := by
  unfold resolve at hr
  cases hl : Γ.lookup i with
  | none => simp [hl] at hr
  | some e0 =>
    simp only [hl, resolveFrom, Option.some.injEq] at hr
    subst hr
    cases e0 with
    | hyp A0 =>
      simp only [Entry.typeOf, Option.some.injEq] at he; subst he
      exact hv.lookup_hyp hl
    | defn A0 t0 =>
      simp only [Entry.typeOf, Option.some.injEq] at he; subst he
      exact (hv.lookup_defn hl).1
    | _ => simp_all [Entry.typeOf, Entry.isOpaque]

end Unit.Kernel
