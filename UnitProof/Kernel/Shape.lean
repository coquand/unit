module

public import UnitProof.Kernel.Validity

/-!
# The shape of valid data types

UnitProof/Kernel/Shape.lean -- in a valid context, every data type (also in
segments, and so every data type a reference resolves to) has the shape its
rules require: the target of each constructor and the indices of each
recursive field have as many terms as the index telescope.

## Main results

* `Unit.Kernel.ValidContext.shape`: the head of a valid context has its shape.
* `Unit.Kernel.ValidContext.resolve_shape`, `Unit.Kernel.RefOK.resolve_shape`: so does
  what a reference resolves to in a valid context.
-/

@[expose] public section

namespace Unit.Kernel

/-- the targets and the indices of the recursive fields have the length of the
index telescope -/
def DataShape (ix : List Tm) (cs : List Ctor) : Prop :=
  ∀ c ∈ cs, c.target.length = ix.length ∧ ∀ x ∈ c.recFields, x.2.2.length = ix.length

mutual
/-- every data type in the entry has its shape -/
def Entry.Shape : Entry → Prop
  | .data _ ix _ cs => DataShape ix cs
  | .seg _ s => Entry.ShapeList s
  | _ => True

/-- every entry of the list has its shape -/
def Entry.ShapeList : List Entry → Prop
  | [] => True
  | e :: s => Entry.Shape e ∧ Entry.ShapeList s
end

theorem Entry.ShapeList.iff : ∀ s : List Entry, Entry.ShapeList s ↔ ∀ e ∈ s, Entry.Shape e
  | [] => by simp [Entry.ShapeList]
  | e :: s => by simp [Entry.ShapeList, Entry.ShapeList.iff s]

theorem DataShape.subst {ix : List Tm} {cs : List Ctor} (h : DataShape ix cs) (τ τ' : Sb) :
    DataShape (teleSubst τ ix) (cs.map (·.subst τ')) := by
  intro c' hc'
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
  obtain ⟨h1, h2⟩ := h c hc
  refine ⟨by simp [Ctor.subst, h1, teleSubst_length], ?_⟩
  intro x hx
  rw [Ctor.recFields_subst] at hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  simp [recFieldSubst, h2 y hy, teleSubst_length]

mutual
theorem Entry.Shape.subst : ∀ (e : Entry) (σ : Sb), Entry.Shape e → Entry.Shape (e.subst σ)
  | .hyp _, _, _ => trivial
  | .defn .., _, _ => trivial
  | .lvl, _, _ => trivial
  | .cstr _, _, _ => trivial
  | .data _ _ _ _, _, h => DataShape.subst h _ _
  | .seg _ s, σ, h => Entry.ShapeList.subst s σ h

theorem Entry.ShapeList.subst : ∀ (s : List Entry) (σ : Sb),
    Entry.ShapeList s → Entry.ShapeList (Entry.substList σ s)
  | [], _, _ => trivial
  | e :: s, σ, ⟨h1, h2⟩ => ⟨Entry.Shape.subst e σ h1, Entry.ShapeList.subst s σ.lift h2⟩
end

theorem hypToDefn_shape {e : Entry} (x : Option Sv) (h : Entry.Shape e) :
    Entry.Shape (hypToDefn e x) := by
  unfold hypToDefn
  split
  · trivial
  · exact h

theorem resolveFrom_shape : ∀ (st : List Step) (e : Entry) (pre : Tm) {e' : Entry},
    Entry.Shape e → resolveFrom e pre st = some e' → Entry.Shape e'
  | [], _, _, _, h, he => by simp [resolveFrom] at he; exact he ▸ h
  | .mk as j :: rest, e, pre, e', h, he => by
    cases e with
    | seg k s =>
      cases k with
      | record => simp [resolveFrom] at he
      | module =>
        rw [resolveFrom_cons_seg] at he
        cases hj : s[j]? with
        | none => simp [hj] at he
        | some ej =>
          simp only [hj] at he
          refine resolveFrom_shape rest _ _ (hypToDefn_shape _ (Entry.Shape.subst _ _ ?_)) he
          exact (Entry.ShapeList.iff s).mp h ej (List.mem_of_getElem? hj)
    | _ => simp [resolveFrom] at he

/-! ## Valid data types have their shape -/

theorem HasTypes.length {Γ : Ctx} {ts Θ : List Tm} : HasTypes Γ ts Θ → ts.length = Θ.length
  | .nil => rfl
  | .cons _ h => by
    have := HasTypes.length h
    simp [teleSubst_length] at this
    simp [this]

theorem ixInCtor_length (np j : Nat) (ix : List Tm) : (ixInCtor np j ix).length = ix.length :=
  teleSubst_length _ _

theorem FieldsOK.shape {Γc : Ctx} {np j : Nat} {ix : List Tm} {l : Lvl} {fs : List Field}
    {tgt : List Tm} :
    FieldsOK Γc np j ix l fs tgt →
      tgt.length = ix.length ∧ ∀ x ∈ recFieldsFrom j fs, x.2.2.length = ix.length
  | .nil h _ => ⟨by rw [HasTypes.length h, ixInCtor_length], by simp [recFieldsFrom]⟩
  | .arg _ _ h => by
    obtain ⟨h1, h2⟩ := FieldsOK.shape h
    exact ⟨h1, by simpa [recFieldsFrom] using h2⟩
  | .recur _ _ hes _ h => by
    obtain ⟨h1, h2⟩ := FieldsOK.shape h
    refine ⟨h1, ?_⟩
    intro x hx
    simp only [recFieldsFrom, List.mem_cons] at hx
    rcases hx with rfl | hx
    · simp [HasTypes.length hes, ixInCtor_length]
    · exact h2 x hx

theorem DataOK.shape {Γ : Ctx} {ps ix : List Tm} {l : Lvl} {cs : List Ctor}
    (h : DataOK Γ ps ix l cs) : DataShape ix cs := by
  cases h with
  | mk _ _ _ hc =>
    intro c hc'
    exact FieldsOK.shape (hc c hc')

/-- the head of a valid context has its shape -/
theorem ValidContext.shape {e : Entry} {Γ : Ctx} (h : ValidContext (e :: Γ)) :
    Entry.Shape e := by
  cases e with
  | data _ _ _ _ => cases h with | data _ hd => exact DataOK.shape hd
  | seg k s =>
    cases h with
    | seg hs _ =>
      cases hs with
      | mk hv =>
        show Entry.ShapeList s
        rw [Entry.ShapeList.iff]
        intro e' he'
        obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem he'
        have hd := hv.allValid (s.length - 1 - n) (by simp [Ctx.extend]; omega)
        have : (Γ.extend s).drop (s.length - 1 - n) = s[n] :: (Γ.extend s).drop (s.length - n) := by
          simp only [Ctx.extend]
          rw [List.drop_append_of_le_length (by simp only [List.length_reverse]; omega),
            List.drop_append_of_le_length (by simp only [List.length_reverse]; omega)]
          rw [show s.length - n = (s.length - 1 - n) + 1 by omega, ← List.drop_drop,
            List.drop_eq_getElem_cons (by simp only [List.length_reverse]; omega)]
          simp [List.getElem_reverse, show s.length - 1 - (s.length - 1 - n) = n by omega]
        rw [this] at hd
        exact ValidContext.shape hd
  | _ => trivial
termination_by SizeOf.sizeOf e
decreasing_by
  have := List.sizeOf_lt_of_mem he'
  simp_all
  omega

/-- every entry of a valid context has its shape -/
theorem ValidContext.shape_getElem {Γ : Ctx} (h : ValidContext Γ) {i : Nat} {e : Entry}
    (he : Γ[i]? = some e) : Entry.Shape e := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp he
  have hd := h.allValid i (by omega)
  rw [List.drop_eq_getElem_cons hi] at hd
  exact ValidContext.shape hd

/-- what a reference resolves to in a valid context has its shape -/
theorem ValidContext.resolve_shape {Γ : Ctx} {i : Nat} {st : List Step} {e : Entry}
    (h : ValidContext Γ) (he : resolve Γ i st = some e) : Entry.Shape e := by
  unfold resolve Ctx.lookup at he
  cases hl : Γ[i]? with
  | none => simp [hl] at he
  | some e0 =>
    simp only [hl, Option.map_some] at he
    exact resolveFrom_shape st _ _ (Entry.Shape.subst _ _ (h.shape_getElem hl)) he

/-- the shape of a data type a reference resolves to in a valid context -/
theorem ValidContext.data_shape {Γ : Ctx} {i : Nat} {st : List Step} {ps ix : List Tm} {l : Lvl}
    {cs : List Ctor} (h : ValidContext Γ) (he : resolve Γ i st = some (.data ps ix l cs)) :
    DataShape ix cs := h.resolve_shape he

/-- what a valid reference resolves to has its shape -/
theorem RefOK.resolve_shape {Γ : Ctx} {i : Nat} {st : List Step} {e : Entry}
    (h : RefOK Γ i st) (he : resolve Γ i st = some e) : Entry.Shape e :=
  h.valid.resolve_shape he

/-- the shape of a data type a valid reference resolves to -/
theorem RefOK.data_shape {Γ : Ctx} {i : Nat} {st : List Step} {ps ix : List Tm} {l : Lvl}
    {cs : List Ctor} (h : RefOK Γ i st) (he : resolve Γ i st = some (.data ps ix l cs)) :
    DataShape ix cs := h.resolve_shape he

end Unit.Kernel
