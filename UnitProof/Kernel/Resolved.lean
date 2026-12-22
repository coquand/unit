module

public import UnitProof.Kernel.PresupBase

/-!
# The entries reached by references are valid

UnitProof/Kernel/Resolved.lean -- in a valid context, the entry a well-formed
reference resolves to is valid after the context (`ValidContext (e :: Γ)`):
for a slot, by weakening the entry of the context; for a member of an
instance of a module, by substituting the values of the instance for the
earlier members of the module. The arguments of an instance are typed at the
members substituted by the arguments and the bodies of the definitions;
functionality (`ModelFacts`) moves them to the values of the instance, where
a definition is the reference to it.

## Main results

* `Unit.Kernel.ValidContext.lookup_cons`: an entry of a valid context.
* `Unit.Kernel.RefOK.resolve_valid`: the entry a reference resolves to.
-/

@[expose] public section

namespace Unit.Kernel

/-! ## The entries of a valid context -/

theorem Ctx.ins_one (E e : Entry) (Δ : Ctx) : Ctx.ins E 1 (e :: Δ) = e.rename (· + 1) :: E :: Δ := by
  simp [Ctx.ins, skipAt_zero]

/-- an entry of a valid context, weakened over the slots below it -/
theorem ValidContext.entry_up {Γ : Ctx} (hv : ValidContext Γ) :
    ∀ (n : Nat) {i : Nat}, i + 1 = n + (i + 1 - n) → n ≤ i + 1 → (hi : i < Γ.length) →
      ValidContext (Γ[i].rename (· + n) :: Γ.drop (i + 1 - n))
  | 0, i, _, _, hi => by
    have e0 : Γ[i].rename (· + 0) = Γ[i] := by
      rw [Entry.rename]; exact Entry.subst_id_gen (fun _ => rfl) _
    rw [e0]; simpa using hv.entry hi
  | n + 1, i, h1, h2, hi => by
    have ih := ValidContext.entry_up hv n (i := i) (by omega) (by omega) hi
    have hk : i + 1 - (n + 1) < Γ.length := by omega
    have hd : Γ.drop (i + 1 - (n + 1)) = Γ[i + 1 - (n + 1)] :: Γ.drop (i + 1 - n) := by
      rw [List.drop_cons_getElem hk]; congr 2; omega
    have hE : ValidContext (Γ[i + 1 - (n + 1)] :: (Γ[i].rename (· + n) :: Γ.drop (i + 1 - n)).drop 1) := by
      simp only [List.drop_succ_cons, List.drop_zero]
      rw [← hd]; exact hv.allValid _ (by omega)
    have := ValidContext.wk Γ[i + 1 - (n + 1)] ih (k := 1) (by simp) hE
    rw [Ctx.ins_one, Entry.rename_rename] at this
    rw [hd]
    have e1 : (fun x => x + (n + 1)) = (fun j => j + n + 1) := by funext j; omega
    rw [e1]; exact this

/-- the entry at a slot of a valid context is valid after the whole context -/
theorem ValidContext.lookup_cons {Γ : Ctx} (hv : ValidContext Γ) {i : Nat} {e : Entry}
    (h : Γ.lookup i = some e) : ValidContext (e :: Γ) := by
  unfold Ctx.lookup at h
  cases hi : Γ[i]? with
  | none => simp [hi] at h
  | some e0 =>
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hi
    simp only [hi, Option.map_some, Option.some.injEq] at h
    subst h
    have := hv.entry_up (i + 1) (i := i) (by omega) (by omega) hlt
    simpa using this

/-! ## Substituting one more slot -/

theorem prepend_snoc_zero (vs : List Sv) (x : Sv) : Sb.prepend (vs ++ [x]) 0 0 = x := by
  simp [Sb.prepend]

theorem prepend_snoc_succ (vs : List Sv) (x : Sv) (i : Nat) :
    Sb.prepend (vs ++ [x]) 0 (i + 1) = Sb.prepend vs 0 i := by
  simp only [Sb.prepend, List.length_append, List.length_singleton]
  by_cases h : i < vs.length
  · rw [if_pos (by omega), if_pos h]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simp; omega)]
    congr 2; omega
  · rw [if_neg (by omega), if_neg h]
    congr 1; omega

theorem prepend_nil_id : Sb.prepend [] 0 = Sb.id := by
  funext i; simp [Sb.prepend, Sb.id]

theorem Ctx.extend_take_succ (Γ : Ctx) {s : Segment} {j : Nat} (h : j < s.length) :
    Γ.extend (s.take (j + 1)) = s[j] :: Γ.extend (s.take j) := by
  unfold Ctx.extend
  rw [List.take_succ, List.getElem?_eq_getElem h]
  simp only [Option.toList_some, List.reverse_append, List.reverse_singleton, List.nil_append,
    List.cons_append]

section shift
variable {σ σ' : Sb} (hσ : ∀ k, σ' (k + 1) = σ k)
include hσ

theorem CompH.ofShift : CompH (Sb.ren (· + 1)) σ' σ := fun k => hσ k

theorem Entry.rename_subst_shift (e : Entry) : (e.rename (· + 1)).subst σ' = e.subst σ := by
  rw [Entry.rename, Entry.subst_subst_of (CompH.ofShift hσ)]

theorem Tm.rename_subst_shift (A : Tm) : (A.rename (· + 1)).subst σ' = A.subst σ := by
  rw [Tm.rename_eq_subst, Tm.subst_subst_of (CompH.ofShift hσ)]

theorem Cstr.rename_subst_shift (c : Cstr) : (c.rename (· + 1)).subst σ' = c.subst σ := by
  rw [Cstr.rename_eq_subst, Cstr.subst_subst_of (CompH.ofShift hσ)]

theorem Tm.var_subst_shift (i : Nat) : (Tm.var (i + 1)).subst σ' = (Tm.var i).subst σ := by
  rw [Tm.subst_ref, Tm.subst_ref, hσ]; rfl

/-- a slot, seen one slot up -/
theorem SlotOK.shift {Δ : Ctx} {i : Nat} {e : Entry} (h : SlotOK Δ σ i e) :
    SlotOK Δ σ' (i + 1) (e.rename (· + 1)) := by
  rcases h with ⟨j, hj, hl⟩ | ⟨A, u, rfl, hu, ht⟩ | ⟨A, b, u, rfl, hu, ht, hd⟩ |
      ⟨l, rfl, hl, hw⟩ | ⟨c, rfl, hh, hj⟩ | ⟨A, A', j, rfl, hj, hl, hT⟩ |
      ⟨j, st, hsc, hj, hr, hres⟩
  · exact .inl ⟨j, by rw [hσ, hj], by rw [Entry.rename_subst_shift hσ, hl]⟩
  · refine .inr (.inl ⟨A.rename (· + 1), u, Entry.rename_hyp _ _, by rw [hσ, hu], ?_⟩)
    rw [Tm.var_subst_shift hσ, Tm.rename_subst_shift hσ]; exact ht
  · refine .inr (.inr (.inl ⟨A.rename (· + 1), b.rename (· + 1), u, Entry.rename_defn _ _ _,
      by rw [hσ, hu], ?_, ?_⟩))
    · rw [Tm.var_subst_shift hσ, Tm.rename_subst_shift hσ]; exact ht
    · rw [Tm.var_subst_shift hσ, Tm.rename_subst_shift hσ, Tm.rename_subst_shift hσ]; exact hd
  · exact .inr (.inr (.inr (.inl ⟨l, by simp [Entry.rename, Entry.subst], by rw [hσ, hl], hw⟩)))
  · refine .inr (.inr (.inr (.inr (.inl ⟨c.rename (· + 1), Entry.rename_cstr _ _, ?_, ?_⟩))))
    · rw [Cstr.rename_subst_shift hσ]; exact hh
    · intro j' hj'; rw [hσ] at hj'; exact hj j' hj'
  · refine .inr (.inr (.inr (.inr (.inr (.inl ⟨A.rename (· + 1), A', j, Entry.rename_hyp _ _,
      by rw [hσ, hj], hl, ?_⟩)))))
    rw [Tm.rename_subst_shift hσ]; exact hT
  · refine .inr (.inr (.inr (.inr (.inr (.inr ⟨j, st, ?_, by rw [hσ, hj], hr, ?_⟩)))))
    · rw [Entry.rename, Entry.isScope_subst]; exact hsc
    · rw [Entry.rename_subst_shift hσ]; exact hres

end shift

/-- the slots of a context with one more entry -/
theorem SlotsOK.snoc {Δ Θ : Ctx} {vs : List Sv} {x : Sv} {e : Entry}
    (h : SlotsOK Δ (Sb.prepend vs 0) Θ) (h0 : SlotOK Δ (Sb.prepend (vs ++ [x]) 0) 0 (e.rename (· + 1))) :
    SlotsOK Δ (Sb.prepend (vs ++ [x]) 0) (e :: Θ) := by
  intro i e' hl
  obtain ⟨e0, hc, rfl⟩ := Ctx.lookup_cons_inv hl
  rcases hc with ⟨rfl, rfl⟩ | ⟨i', rfl, hl'⟩
  · exact h0
  · exact (h i' e0 hl').shift (prepend_snoc_succ vs x)

/-- two substitutions equal at each slot of a context with one more entry -/
theorem SbEqv.snoc {Δ Θ : Ctx} {vs ws : List Sv} {x y : Sv} {e : Entry}
    (h : SbEqv Δ (Sb.prepend vs 0) (Sb.prepend ws 0) Θ)
    (h0 : Sb.prepend (vs ++ [x]) 0 0 = Sb.prepend (ws ++ [y]) 0 0 ∨
      (∃ A, (e.rename (· + 1)).typeOf = some A ∧ (e.rename (· + 1)).isScope = false ∧
        DefEq Δ ((Tm.var 0).subst (Sb.prepend (vs ++ [x]) 0))
          ((Tm.var 0).subst (Sb.prepend (ws ++ [y]) 0)) (A.subst (Sb.prepend (vs ++ [x]) 0))) ∨
      (e.rename (· + 1) = .lvl ∧
        LvEq Δ (Sb.prepend (vs ++ [x]) 0 0).lvlOf (Sb.prepend (ws ++ [y]) 0 0).lvlOf)) :
    SbEqv Δ (Sb.prepend (vs ++ [x]) 0) (Sb.prepend (ws ++ [y]) 0) (e :: Θ) := by
  intro i e' hl
  obtain ⟨e0, hc, rfl⟩ := Ctx.lookup_cons_inv hl
  rcases hc with ⟨rfl, rfl⟩ | ⟨i', rfl, hl'⟩
  · exact h0
  have hs := prepend_snoc_succ vs x
  have hs' := prepend_snoc_succ ws y
  rcases h i' e0 hl' with he | ⟨A, hA, hsc, hd⟩ | ⟨rfl, hle⟩
  · exact .inl (by rw [hs, hs', he])
  · refine .inr (.inl ⟨A.rename (· + 1), ?_, ?_, ?_⟩)
    · rw [Entry.rename, Entry.typeOf_subst, hA]; simp [Tm.rename_eq_subst]
    · rw [Entry.rename, Entry.isScope_subst]; exact hsc
    · rw [Tm.var_subst_shift hs, Tm.var_subst_shift hs', Tm.rename_subst_shift hs]; exact hd
  · exact .inr (.inr ⟨by simp [Entry.rename, Entry.subst], by rw [hs, hs']; exact hle⟩)

/-! ## The values of an instance -/

/-- the reference to the member `k` of the instance of `ref i st` at `as` -/
def selfRef (i : Nat) (st : List Step) (as : List Arg) : Nat → Tm :=
  fun k => .ref i (st ++ [Step.mk as k])

/-- the values of the members of the instance of the module `s` at `as` -/
def instVals (i : Nat) (st : List Step) (as : List Arg) (s : Segment) : List Sv :=
  segVals (selfRef i st as) s as 0

theorem selfRef_eq (i : Nat) (st : List Step) (as : List Arg) :
    (fun k => (Tm.ref i st).addStep (.mk as k)) = selfRef i st as := rfl

/-- the member `j` of an instance of a module -/
theorem resolve_step {Γ : Ctx} {i : Nat} {st : List Step} {s : Segment}
    (hr : resolve Γ i st = some (.seg .module s)) (as : List Arg) (j : Nat) :
    resolve Γ i (st ++ [Step.mk as j]) = (s[j]?).map fun ej =>
      hypToDefn (ej.subst (Sb.prepend ((instVals i st as s).take j) 0)) (instVals i st as s)[j]? := by
  rw [resolve_append, hr]
  simp only [Option.bind_some]
  rw [resolveFrom_cons_seg, selfRef_eq]
  cases s[j]? with
  | none => rfl
  | some ej => simp [resolveFrom, instVals]

theorem Lvl.subst_congr_lvlOf {σ τ : Sb} (h : ∀ m, (σ m).lvlOf = (τ m).lvlOf) :
    ∀ l : Lvl, l.subst σ = l.subst τ
  | .var m => by
    have := h m
    simp only [Lvl.subst]
    cases hσ : σ m <;> cases hτ : τ m <;> simp_all [Sv.lvlOf]
  | .zero => rfl
  | .suc l => by simp only [Lvl.subst, Lvl.subst_congr_lvlOf h l]
  | .max a b => by simp only [Lvl.subst, Lvl.subst_congr_lvlOf h a, Lvl.subst_congr_lvlOf h b]

theorem Cstr.subst_congr_lvlOf {σ τ : Sb} (h : ∀ m, (σ m).lvlOf = (τ m).lvlOf) (c : Cstr) :
    c.subst σ = c.subst τ := by
  simp only [Cstr.subst, Lvl.subst_congr_lvlOf h]

theorem ValidContext.extend_take {Γ : Ctx} {s : Segment} (h : ValidContext (Γ.extend s)) {q : Nat}
    (hq : q ≤ s.length) : ValidContext (Γ.extend (s.take q)) := by
  have e : Γ.extend (s.take q) = (Γ.extend s).drop (s.length - q) := by
    unfold Ctx.extend
    conv => rhs; rw [← List.take_append_drop q s]
    rw [List.reverse_append, List.append_assoc, List.drop_append_of_le_length (by simp)]
    simp
  rw [e]; exact h.allValid _ (by simp [Ctx.extend]; omega)

theorem List.drop_eq_cons_facts {α : Type} {l : List α} {p : Nat} {x : α} {r : List α}
    (h : l.drop p = x :: r) : l[p]? = some x ∧ l.take (p + 1) = l.take p ++ [x] ∧ l.drop (p + 1) = r := by
  have h1 : l[p]? = some x := by
    have := congrArg (·[0]?) h
    simpa [List.getElem?_drop] using this
  refine ⟨h1, ?_, ?_⟩
  · rw [List.take_add_one, h1]; rfl
  · have := congrArg (·.drop 1) h
    simpa [List.drop_drop, Nat.add_comm] using this

/-- the validity of the entries of a segment, up to a position -/
theorem ValidContext.extend_succ {Γ : Ctx} {s : Segment} (h : ValidContext (Γ.extend s)) {p : Nat}
    (hp : p < s.length) : ValidContext (s[p] :: Γ.extend (s.take p)) := by
  have := h.extend_take (q := p + 1) (by omega)
  rwa [Ctx.extend_take_succ Γ hp] at this

/-- The walk through the arguments of an instance of a module: the values of
the instance substitute the members, at every position, and are equal to the
values the arguments are typed against (with the bodies of the definitions
for the references to them). -/
theorem instWalk (M : ModelFacts) {Γ : Ctx} {i : Nat} {st : List Step} {s : Segment}
    {as : List Arg} (hRef : RefOK Γ i st) (hr : resolve Γ i st = some (.seg .module s))
    (hsa : SegArgs Γ (selfRef i st as) [] [] s as) (hvs : ValidContext (Γ.extend s)) :
    ∀ {acc : List Sv} {rest : Segment} {as' : List Arg},
      SegArgs Γ (selfRef i st as) [] acc rest as' →
      ∀ (p : Nat), acc.length = p → rest = s.drop p →
      segVals (selfRef i st as) rest as' p = (instVals i st as s).drop p →
      SbOK Γ (Sb.prepend ((instVals i st as s).take p) 0) (Γ.extend (s.take p)) →
      SbEqv Γ (Sb.prepend ((instVals i st as s).take p) 0) (Sb.prepend acc 0) (Γ.extend (s.take p)) →
      (∀ m, (Sb.prepend ((instVals i st as s).take p) 0 m).lvlOf = (Sb.prepend acc 0 m).lvlOf) →
      ∀ q, p ≤ q → q ≤ s.length →
        SbOK Γ (Sb.prepend ((instVals i st as s).take q) 0) (Γ.extend (s.take q))
  | _, _, _, .nil => by
    intro p _ hrest _ hs _ _ q hpq hq
    have : s.length ≤ p := by
      have := congrArg List.length hrest; simp at this; omega
    have hqp : q = p := by omega
    subst hqp; exact hs
  | acc, _, _, .hyp (a := a) (A := A) (s := s') (as := as'') ha _ hrest0 => by
    have hv : ValidContext Γ := hRef.valid
    have ih := instWalk M hRef hr hsa hvs hrest0
    intro p hp hrest hvals hs hq hl q hpq hqle
    obtain ⟨hsp, _, hsd⟩ := List.drop_eq_cons_facts hrest.symm
    have hlt : p < s.length := (List.getElem?_eq_some_iff.mp hsp).1
    have hsp' : s[p] = .hyp A := (List.getElem?_eq_some_iff.mp hsp).2
    simp only [segVals] at hvals
    obtain ⟨_, hvt, hvd⟩ := List.drop_eq_cons_facts hvals.symm
    by_cases hqp : q = p
    · subst hqp; exact hs
    have hvp := hvs.extend_succ hlt
    rw [hsp'] at hvp
    cases hvp with
    | hyp hA =>
    have hs1 : SbOK Γ (Sb.prepend ((instVals i st as s).take (p + 1)) 0) (Γ.extend (s.take (p + 1))) := by
      rw [hvt, Ctx.extend_take_succ Γ hlt, hsp']
      refine .base hv (SlotsOK.snoc (hs.slots hv) ?_)
      refine .inr (.inl ⟨A.rename (· + 1), a, Entry.rename_hyp _ _, prepend_snoc_zero _ _, ?_⟩)
      rw [Tm.var_subst_t (prepend_snoc_zero _ _), Tm.rename_subst_shift (prepend_snoc_succ _ _)]
      exact .conv ha (.symm (M.funct hs hq hA))
    refine ih (p + 1) (by simp [hp]) hsd.symm hvd.symm hs1 ?_ ?_ q (by omega) hqle
    · rw [hvt, Ctx.extend_take_succ Γ hlt, hsp']
      exact SbEqv.snoc hq (.inl (by rw [prepend_snoc_zero, prepend_snoc_zero]))
    · intro m
      rw [hvt]
      cases m with
      | zero => rw [prepend_snoc_zero, prepend_snoc_zero]
      | succ m => rw [prepend_snoc_succ, prepend_snoc_succ]; exact hl m
  | acc, _, _, .lvl (l := l) (s := s') (as := as'') hw hrest0 => by
    have hv : ValidContext Γ := hRef.valid
    have ih := instWalk M hRef hr hsa hvs hrest0
    intro p hp hrest hvals hs hq hl q hpq hqle
    obtain ⟨hsp, _, hsd⟩ := List.drop_eq_cons_facts hrest.symm
    have hlt : p < s.length := (List.getElem?_eq_some_iff.mp hsp).1
    have hsp' : s[p] = .lvl := (List.getElem?_eq_some_iff.mp hsp).2
    simp only [segVals] at hvals
    obtain ⟨_, hvt, hvd⟩ := List.drop_eq_cons_facts hvals.symm
    by_cases hqp : q = p
    · subst hqp; exact hs
    have hs1 : SbOK Γ (Sb.prepend ((instVals i st as s).take (p + 1)) 0) (Γ.extend (s.take (p + 1))) := by
      rw [hvt, Ctx.extend_take_succ Γ hlt, hsp']
      refine .base hv (SlotsOK.snoc (hs.slots hv) ?_)
      exact .inr (.inr (.inr (.inl ⟨l, by simp [Entry.rename, Entry.subst], prepend_snoc_zero _ _, hw⟩)))
    refine ih (p + 1) (by simp [hp]) hsd.symm hvd.symm hs1 ?_ ?_ q (by omega) hqle
    · rw [hvt, Ctx.extend_take_succ Γ hlt, hsp']
      exact SbEqv.snoc hq (.inl (by rw [prepend_snoc_zero, prepend_snoc_zero]))
    · intro m
      rw [hvt]
      cases m with
      | zero => rw [prepend_snoc_zero, prepend_snoc_zero]
      | succ m => rw [prepend_snoc_succ, prepend_snoc_succ]; exact hl m
  | acc, _, as'', .cstr (c := c) (s := s') hh hrest0 => by
    have hv : ValidContext Γ := hRef.valid
    have ih := instWalk M hRef hr hsa hvs hrest0
    intro p hp hrest hvals hs hq hl q hpq hqle
    obtain ⟨hsp, _, hsd⟩ := List.drop_eq_cons_facts hrest.symm
    have hlt : p < s.length := (List.getElem?_eq_some_iff.mp hsp).1
    have hsp' : s[p] = .cstr c := (List.getElem?_eq_some_iff.mp hsp).2
    simp only [segVals] at hvals
    obtain ⟨_, hvt, hvd⟩ := List.drop_eq_cons_facts hvals.symm
    by_cases hqp : q = p
    · subst hqp; exact hs
    have hs1 : SbOK Γ (Sb.prepend ((instVals i st as s).take (p + 1)) 0) (Γ.extend (s.take (p + 1))) := by
      rw [hvt, Ctx.extend_take_succ Γ hlt, hsp']
      refine .base hv (SlotsOK.snoc (hs.slots hv) ?_)
      refine .inr (.inr (.inr (.inr (.inl ⟨c.rename (· + 1), Entry.rename_cstr _ _, ?_, ?_⟩))))
      · rw [Cstr.rename_subst_shift (prepend_snoc_succ _ _), Cstr.subst_congr_lvlOf hl]; exact hh
      · intro j hj; rw [prepend_snoc_zero] at hj; cases hj
    refine ih (p + 1) (by simp [hp]) hsd.symm hvd.symm hs1 ?_ ?_ q (by omega) hqle
    · rw [hvt, Ctx.extend_take_succ Γ hlt, hsp']
      exact SbEqv.snoc hq (.inl (by rw [prepend_snoc_zero, prepend_snoc_zero]))
    · intro m
      rw [hvt]
      cases m with
      | zero => rw [prepend_snoc_zero, prepend_snoc_zero]
      | succ m => rw [prepend_snoc_succ, prepend_snoc_succ]; exact hl m
  | acc, _, as'', .defn (s := s') (A := A) (t := b) hrest0 => by
    have hv : ValidContext Γ := hRef.valid
    have ih := instWalk M hRef hr hsa hvs hrest0
    intro p hp hrest hvals hs hq hl q hpq hqle
    obtain ⟨hsp, _, hsd⟩ := List.drop_eq_cons_facts hrest.symm
    have hlt : p < s.length := (List.getElem?_eq_some_iff.mp hsp).1
    have hsp' : s[p] = .defn A b := (List.getElem?_eq_some_iff.mp hsp).2
    simp only [segVals] at hvals
    obtain ⟨_, hvt, hvd⟩ := List.drop_eq_cons_facts hvals.symm
    by_cases hqp : q = p
    · subst hqp; exact hs
    have hvp := hvs.extend_succ hlt
    rw [hsp'] at hvp
    cases hvp with
    | defn _ hb =>
    have hrefok : RefOK Γ i (st ++ [Step.mk as p]) := .step hRef hr hsa hlt
    have hres : resolve Γ i (st ++ [Step.mk as p]) =
        some (.defn (A.subst (Sb.prepend ((instVals i st as s).take p) 0))
          (b.subst (Sb.prepend ((instVals i st as s).take p) 0))) := by
      rw [resolve_step hr, hsp]; simp [hypToDefn, Entry.subst]
    have hdelta := DefEq.delta hrefok hres
    have hs1 : SbOK Γ (Sb.prepend ((instVals i st as s).take (p + 1)) 0) (Γ.extend (s.take (p + 1))) := by
      rw [hvt, Ctx.extend_take_succ Γ hlt, hsp']
      refine .base hv (SlotsOK.snoc (hs.slots hv) ?_)
      refine .inr (.inr (.inl ⟨A.rename (· + 1), b.rename (· + 1), selfRef i st as p,
        Entry.rename_defn _ _ _, prepend_snoc_zero _ _, ?_, ?_⟩))
      · rw [Tm.var_subst_t (prepend_snoc_zero _ _), Tm.rename_subst_shift (prepend_snoc_succ _ _)]
        exact .ref hrefok hres rfl
      · rw [Tm.var_subst_t (prepend_snoc_zero _ _), Tm.rename_subst_shift (prepend_snoc_succ _ _),
          Tm.rename_subst_shift (prepend_snoc_succ _ _)]
        exact hdelta
    refine ih (p + 1) (by simp [hp]) hsd.symm hvd.symm hs1 ?_ ?_ q (by omega) hqle
    · rw [hvt, Ctx.extend_take_succ Γ hlt, hsp']
      refine SbEqv.snoc hq (.inr (.inl ⟨A.rename (· + 1), by simp [Entry.rename, Entry.subst,
        Entry.typeOf, Tm.rename_eq_subst], by simp [Entry.rename, Entry.subst, Entry.isScope], ?_⟩))
      rw [Tm.var_subst_t (prepend_snoc_zero _ _), Tm.var_subst_t (prepend_snoc_zero _ _),
        Tm.rename_subst_shift (prepend_snoc_succ _ _)]
      exact .trans hdelta (M.functTm hs hq hb)
    · intro m
      rw [hvt]
      cases m with
      | zero => rw [prepend_snoc_zero, prepend_snoc_zero]; rfl
      | succ m => rw [prepend_snoc_succ, prepend_snoc_succ]; exact hl m
  | acc, _, as'', .decl (s := s') (e := e) he hrest0 => by
    have hv : ValidContext Γ := hRef.valid
    have ih := instWalk M hRef hr hsa hvs hrest0
    intro p hp hrest hvals hs hq hl q hpq hqle
    obtain ⟨hsp, _, hsd⟩ := List.drop_eq_cons_facts hrest.symm
    have hlt : p < s.length := (List.getElem?_eq_some_iff.mp hsp).1
    have hsp' : s[p] = e := (List.getElem?_eq_some_iff.mp hsp).2
    have hvals' : segVals (selfRef i st as) (e :: s') as'' p =
        .t (selfRef i st as p) :: segVals (selfRef i st as) s' as'' (p + 1) := by
      cases e <;> simp_all [Entry.isOpaque, segVals]
    rw [hvals'] at hvals
    obtain ⟨_, hvt, hvd⟩ := List.drop_eq_cons_facts hvals.symm
    by_cases hqp : q = p
    · subst hqp; exact hs
    have hrefok : RefOK Γ i (st ++ [Step.mk as p]) := .step hRef hr hsa hlt
    have hscope : e.isScope = true := by cases e <;> simp_all [Entry.isOpaque, Entry.isScope]
    have hres : resolve Γ i (st ++ [Step.mk as p]) =
        some (e.subst (Sb.prepend ((instVals i st as s).take p) 0)) := by
      rw [resolve_step hr, hsp]
      cases e <;> simp_all [hypToDefn, Entry.isOpaque, Entry.subst]
    have hs1 : SbOK Γ (Sb.prepend ((instVals i st as s).take (p + 1)) 0) (Γ.extend (s.take (p + 1))) := by
      rw [hvt, Ctx.extend_take_succ Γ hlt, hsp']
      refine .base hv (SlotsOK.snoc (hs.slots hv) ?_)
      refine .inr (.inr (.inr (.inr (.inr (.inr ⟨i, st ++ [Step.mk as p], ?_,
        prepend_snoc_zero _ _, hrefok, ?_⟩)))))
      · rw [Entry.rename, Entry.isScope_subst]; exact hscope
      · rw [Entry.rename_subst_shift (prepend_snoc_succ _ _)]; exact hres
    refine ih (p + 1) (by simp [hp]) hsd.symm hvd.symm hs1 ?_ ?_ q (by omega) hqle
    · rw [hvt, Ctx.extend_take_succ Γ hlt, hsp']
      exact SbEqv.snoc hq (.inl (by rw [prepend_snoc_zero, prepend_snoc_zero, hp]))
    · intro m
      rw [hvt]
      cases m with
      | zero => rw [prepend_snoc_zero, prepend_snoc_zero]; rfl
      | succ m => rw [prepend_snoc_succ, prepend_snoc_succ]; exact hl m

/-! ## The entries reached by references -/

/-- a hypothesis replaced by a term is typed at its type -/
theorem SlotOK.hyp_t {Δ : Ctx} {σ : Sb} {i : Nat} {A u : Tm} (h : SlotOK Δ σ i (.hyp A))
    (hσ : σ i = .t u) : HasType Δ u (A.subst σ) := by
  rcases h with ⟨j, hj, _⟩ | ⟨A0, u0, he, _, ht⟩ | ⟨_, _, _, he, _⟩ | ⟨_, he, _⟩ | ⟨_, he, _⟩ |
      ⟨_, _, j, _, hj, _⟩ | ⟨_, _, hsc, _⟩
  · rw [hσ] at hj; cases hj
  · cases he; rwa [Tm.var_subst_t hσ] at ht
  · cases he
  · cases he
  · cases he
  · rw [hσ] at hj; cases hj
  · simp [Entry.isScope] at hsc

/-- **The entry a reference resolves to is valid** after the context: a
slot of the context, or a member of an instance, at the values of the
instance. -/
theorem RefOK.resolve_valid (M : ModelFacts) : ∀ {Γ : Ctx} {i : Nat} {st : List Step},
    RefOK Γ i st → ∀ {e : Entry}, resolve Γ i st = some e → ValidContext (e :: Γ)
  | _, _, _, .root hv _ => fun he => by rw [resolve_nil] at he; exact hv.lookup_cons he
  | Γ, i, _, .step (st := st) (s := s) (as := as) (j := j) h hr hsa hj => fun he => by
    have hv : ValidContext Γ := h.valid
    have hvseg := RefOK.resolve_valid M h hr
    have hvs : ValidContext (Γ.extend s) := by
      cases hvseg with
      | seg hs _ => cases hs with
        | mk h => exact h
    have hW := instWalk M h hr hsa hvs hsa 0 rfl (by simp) (by simp [instVals])
      (by simpa [Ctx.extend, prepend_nil_id] using SbOK.id hv) (fun _ _ _ => .inl rfl) (fun _ => rfl)
    have hSj := hW j (Nat.zero_le _) (by omega)
    have hSj1 := hW (j + 1) (by omega) hj
    rw [resolve_step hr] at he
    obtain ⟨ej, hsj, rfl⟩ := Option.map_eq_some_iff.mp he
    have hsj' : s[j] = ej := (List.getElem?_eq_some_iff.mp hsj).2
    have hvj := hvs.extend_succ hj
    rw [hsj'] at hvj
    have hsub := ValidContext.subst hvj _ _ (hSj.lift (e := ej))
    cases ej with
    | hyp A =>
      cases hx : (instVals i st as s)[j]? with
      | none => simpa [hypToDefn] using hsub
      | some x =>
        cases x with
        | t a =>
          simp only [hypToDefn]
          have hA : IsType Γ (A.subst (Sb.prepend ((instVals i st as s).take j) 0)) := by
            cases hsub with
            | hyp hA => exact hA
          have ht : (instVals i st as s).take (j + 1) = (instVals i st as s).take j ++ [.t a] := by
            rw [List.take_add_one, hx]; rfl
          rw [ht, Ctx.extend_take_succ Γ hj, hsj'] at hSj1
          have hslot := hSj1.slots hv 0 _ (Ctx.lookup_zero _ _)
          rw [Entry.rename_hyp] at hslot
          have ha := hslot.hyp_t (prepend_snoc_zero _ _)
          rw [Tm.rename_subst_shift (prepend_snoc_succ _ _)] at ha
          exact .defn hA ha
        | v _ => simpa [hypToDefn] using hsub
        | l _ => simpa [hypToDefn] using hsub
    | _ => simpa [hypToDefn, Entry.subst] using hsub

/-! ## The types of the references -/

theorem Lvl.shift_shift (l : Lvl) (m n : Nat) : (l.shift m).shift n = l.shift (m + n) := by
  simp only [Lvl.shift, Lvl.rename_eq_subst, Lvl.subst_subst]
  congr 1; funext k; simp [Sb.comp, Sb.ren, Sv.subst]; omega

/-- a well-formed level, seen after a segment -/
theorem LvWF.extend {Γ : Ctx} {l : Lvl} (h : LvWF Γ l) :
    ∀ s : Segment, LvWF (Γ.extend s) (l.shift s.length)
  | [] => by
    have e0 : l.shift 0 = l := by
      rw [Lvl.shift, Lvl.rename_eq_subst]; exact Lvl.subst_id_gen (fun _ => rfl) l
    simpa [Ctx.extend, e0] using h
  | e :: s => by
    have h1 := LvWF.wk e (k := 0) (Nat.zero_le _) h
    simp only [Ctx.ins] at h1
    rw [← Lvl.shift1_eq] at h1
    have := LvWF.extend h1 s
    rw [Lvl.shift_shift, Ctx.extend_cons] at *
    simpa [Nat.add_comm] using this

/-- a type after the hypotheses of a telescope gives a product over it -/
theorem IsType.piTele : ∀ (Θ : List Tm) {Γ : Ctx} {B : Tm},
    IsType (Γ.extend (hyps Θ)) B → IsType Γ (piTele Θ B)
  | [], _, _, h => by simpa [Ctx.extend, hyps, Unit.Kernel.piTele] using h
  | A :: Θ, Γ, B, h => by
    rw [hyps, List.map_cons, Ctx.extend_cons] at h
    have ih := IsType.piTele Θ h
    have hv : ValidContext (.hyp A :: Γ) := h.valid.of_extend
    cases hv with
    | hyp hA => exact .pi hA ih

/-- the sort of a valid data type is a type -/
theorem DataOK.sort_isType {Γ : Ctx} {ps ix : List Tm} {l : Lvl} {cs : List Ctor}
    (h : DataOK Γ ps ix l cs) :
    IsType Γ (piTele ps (piTele ix (.U (l.shift (ps.length + ix.length))))) := by
  obtain ⟨⟨_⟩, ⟨hvix⟩, hl, _⟩ := h
  refine IsType.piTele ps (IsType.piTele ix ?_)
  have := (LvWF.extend hl (hyps ps)).extend (hyps ix)
  simp only [hyps, List.length_map, Lvl.shift_shift] at this
  exact IsType.U hvix this

/-- **The type of a reference is a type.** -/
theorem HasType.ref_isType (M : ModelFacts) {Γ : Ctx} {i : Nat} {st : List Step} {e : Entry}
    {A : Tm} (h : RefOK Γ i st) (hr : resolve Γ i st = some e) (he : e.typeOf = some A) :
    IsType Γ A := by
  have hv := RefOK.resolve_valid M h hr
  cases hv with
  | hyp hA => simp only [Entry.typeOf, Option.some.injEq] at he; subst he; exact hA
  | defn hA _ => simp only [Entry.typeOf, Option.some.injEq] at he; subst he; exact hA
  | data _ hd => simp only [Entry.typeOf, Option.some.injEq] at he; subst he; exact hd.sort_isType
  | lvl => cases he
  | cstr => cases he
  | seg => cases he

/-- **δ:** the body of a definition a reference resolves to has its type. -/
theorem DefEq.delta_body (M : ModelFacts) {Γ : Ctx} {i : Nat} {st : List Step} {A t : Tm}
    (h : RefOK Γ i st) (hr : resolve Γ i st = some (.defn A t)) : HasType Γ t A := by
  have hv := RefOK.resolve_valid M h hr
  cases hv with
  | defn _ ht => exact ht

end Unit.Kernel
