module

public import UnitProof.Kernel.Inst

/-!
# Context conversion

UnitProof/Kernel/CtxConv.lean -- a judgement under a hypothesis holds under a
hypothesis of an equal type, as an instance of the substitution lemma at the
identity substitution.

## Main results

* `Unit.Kernel.SbOK.convHyp`: the identity takes `A :: Γ` to `A' :: Γ` when
  `A'` and `A` are equal types.
* `Unit.Kernel.HasType.convHyp`, `Unit.Kernel.IsType.convHyp`,
  `Unit.Kernel.DefEq.convHyp`, `Unit.Kernel.TyEq.convHyp`: the judgements
  under the hypothesis `A` hold under `A'`.
-/

@[expose] public section

namespace Unit.Kernel

/-- the identity substitution -/
def Sb.id : Sb := fun i => .v i

theorem Entry.subst_sbId (e : Entry) : e.subst Sb.id = e :=
  Entry.subst_id_gen (fun _ => rfl) e

theorem Tm.subst_sbId (t : Tm) : t.subst Sb.id = t := Tm.subst_id t

/-- the identity takes `A :: Γ` to `A' :: Γ` when `A'` is a type equal to `A` -/
theorem SbOK.convHyp {Γ : Ctx} {A A' : Tm} (hA' : IsType Γ A') (hT : TyEq Γ A' A) :
    SbOK (.hyp A' :: Γ) Sb.id (.hyp A :: Γ) := by
  have hv : ValidContext (.hyp A' :: Γ) := .hyp hA'
  refine .base hv ?_
  intro i e hl
  obtain ⟨e0, hc, rfl⟩ := Ctx.lookup_cons_inv hl
  rcases hc with ⟨rfl, rfl⟩ | ⟨i', rfl, hl'⟩
  · refine .inr (.inr (.inr (.inr (.inr (.inl ⟨A.rename (· + 1), A'.rename (· + 1), 0,
      Entry.rename_hyp _ _, rfl, ?_, ?_⟩)))))
    · rw [Ctx.lookup_zero, Entry.rename_hyp]
    · have := TyEq.wk (.hyp A') hT 0 (Nat.zero_le _) hv
      rw [Tm.subst_sbId, ← Tm.shift, ← Tm.shift, Tm.shift1_eq, Tm.shift1_eq]
      exact this
  · refine .inl ⟨i' + 1, rfl, ?_⟩
    rw [Entry.subst_sbId, Ctx.lookup_cons_succ, hl']
    rfl

theorem HasType.convHyp {Γ : Ctx} {A A' t B : Tm} (h : HasType (.hyp A :: Γ) t B)
    (hA' : IsType Γ A') (hT : TyEq Γ A' A) : HasType (.hyp A' :: Γ) t B := by
  have := HasType.subst h _ _ (SbOK.convHyp hA' hT)
  rwa [Tm.subst_sbId, Tm.subst_sbId] at this

theorem IsType.convHyp {Γ : Ctx} {A A' B : Tm} (h : IsType (.hyp A :: Γ) B)
    (hA' : IsType Γ A') (hT : TyEq Γ A' A) : IsType (.hyp A' :: Γ) B := by
  have := IsType.subst h _ _ (SbOK.convHyp hA' hT)
  rwa [Tm.subst_sbId] at this

theorem DefEq.convHyp {Γ : Ctx} {A A' a b B : Tm} (h : DefEq (.hyp A :: Γ) a b B)
    (hA' : IsType Γ A') (hT : TyEq Γ A' A) : DefEq (.hyp A' :: Γ) a b B := by
  have := DefEq.subst h _ _ (SbOK.convHyp hA' hT)
  rwa [Tm.subst_sbId, Tm.subst_sbId, Tm.subst_sbId] at this

theorem TyEq.convHyp {Γ : Ctx} {A A' B C : Tm} (h : TyEq (.hyp A :: Γ) B C)
    (hA' : IsType Γ A') (hT : TyEq Γ A' A) : TyEq (.hyp A' :: Γ) B C := by
  have := TyEq.subst h _ _ (SbOK.convHyp hA' hT)
  rwa [Tm.subst_sbId, Tm.subst_sbId] at this

end Unit.Kernel
