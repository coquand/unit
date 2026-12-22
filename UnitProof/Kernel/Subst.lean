module

public import UnitKernel.Rules

/-!
# The algebra of renaming and substitution in the kernel

UnitProof/Kernel/Subst.lean -- renaming is substitution by variables, and
substitutions compose. These are the first lemmas of the metatheory of the
kernel (weakening, substitution), on which the correctness of the checker
rests.

The kernel substitutes at a reference `ref i st` by appending the steps `st`
to a reference, dropping them at any other term; this is compositional, as
the composition lemma `Tm.subst_subst` shows.

## Main results

* `Unit.Kernel.Tm.rename_eq_subst`: renaming is substitution by `Sb.ren`.
* `Unit.Kernel.Tm.subst_subst`: `(t.subst σ).subst τ = t.subst (σ.comp τ)`.
-/

@[expose] public section

namespace Unit.Kernel

/-! ## Renaming as substitution -/

theorem Sb.lift_ren (ρ : Nat → Nat) : Sb.lift (Sb.ren ρ) = Sb.ren (liftRen ρ) := by
  funext i; cases i <;> rfl

theorem Sb.liftN_ren (ρ : Nat → Nat) :
    ∀ n, Sb.liftN n (Sb.ren ρ) = Sb.ren (Nat.repeat liftRen n ρ)
  | 0 => rfl
  | n + 1 => by
    show Sb.lift (Sb.liftN n (Sb.ren ρ)) = _
    rw [Sb.liftN_ren ρ n, Sb.lift_ren]; rfl

theorem Lvl.rename_eq_subst (ρ : Nat → Nat) : ∀ l : Lvl, l.rename ρ = l.subst (Sb.ren ρ)
  | .var _ => rfl
  | .zero => rfl
  | .suc l => by rw [Lvl.rename, Lvl.subst, Lvl.rename_eq_subst ρ l]
  | .max a b => by rw [Lvl.rename, Lvl.subst, Lvl.rename_eq_subst ρ a, Lvl.rename_eq_subst ρ b]

theorem Cstr.rename_eq_subst (ρ : Nat → Nat) (c : Cstr) : c.rename ρ = c.subst (Sb.ren ρ) := by
  simp only [Cstr.rename, Cstr.subst, Lvl.rename_eq_subst]

mutual
theorem Tm.rename_eq_subst (ρ : Nat → Nat) : ∀ t : Tm, t.rename ρ = t.subst (Sb.ren ρ)
  | .ref i st => by
    rw [Tm.rename, Tm.subst, Step.renameList_eq_subst ρ st]; rfl
  | .U l => by rw [Tm.rename, Tm.subst, Lvl.rename_eq_subst]
  | .pi A B => by
    rw [Tm.rename, Tm.subst, Tm.rename_eq_subst ρ A, Tm.rename_eq_subst _ B, Sb.lift_ren]
  | .lam b => by rw [Tm.rename, Tm.subst, Tm.rename_eq_subst _ b, Sb.lift_ren]
  | .app f a => by rw [Tm.rename, Tm.subst, Tm.rename_eq_subst ρ f, Tm.rename_eq_subst ρ a]
  | .sig A B => by
    rw [Tm.rename, Tm.subst, Tm.rename_eq_subst ρ A, Tm.rename_eq_subst _ B, Sb.lift_ren]
  | .pair a b => by rw [Tm.rename, Tm.subst, Tm.rename_eq_subst ρ a, Tm.rename_eq_subst ρ b]
  | .fst p => by rw [Tm.rename, Tm.subst, Tm.rename_eq_subst ρ p]
  | .snd p => by rw [Tm.rename, Tm.subst, Tm.rename_eq_subst ρ p]
  | .id A x y => by
    rw [Tm.rename, Tm.subst, Tm.rename_eq_subst ρ A, Tm.rename_eq_subst ρ x,
      Tm.rename_eq_subst ρ y]
  | .refl a => by rw [Tm.rename, Tm.subst, Tm.rename_eq_subst ρ a]
  | .J A x C d y p => by
    rw [Tm.rename, Tm.subst, Tm.rename_eq_subst ρ A, Tm.rename_eq_subst ρ x,
      Tm.rename_eq_subst ρ C, Tm.rename_eq_subst ρ d, Tm.rename_eq_subst ρ y,
      Tm.rename_eq_subst ρ p]
  | .lpi A => by rw [Tm.rename, Tm.subst, Tm.rename_eq_subst _ A, Sb.lift_ren]
  | .llam t => by rw [Tm.rename, Tm.subst, Tm.rename_eq_subst _ t, Sb.lift_ren]
  | .lapp t l => by rw [Tm.rename, Tm.subst, Tm.rename_eq_subst ρ t, Lvl.rename_eq_subst]
  | .cpi c A => by
    rw [Tm.rename, Tm.subst, Tm.rename_eq_subst _ A, Sb.lift_ren, Cstr.rename_eq_subst]
  | .letE A t b => by
    rw [Tm.rename, Tm.subst, Tm.rename_eq_subst ρ A, Tm.rename_eq_subst ρ t,
      Tm.rename_eq_subst _ b, Sb.lift_ren]
  | .con c as => by rw [Tm.rename, Tm.subst, Tm.renameList_eq_subst ρ as]
  | .split bs => by rw [Tm.rename, Tm.subst, Br.renameList_eq_subst ρ bs]
  | .recT R fs => by
    rw [Tm.rename, Tm.subst, Tm.rename_eq_subst ρ R, Fix.renameList_eq_subst ρ fs]
  | .new R as => by
    rw [Tm.rename, Tm.subst, Tm.rename_eq_subst ρ R, Tm.renameList_eq_subst ρ as]
  | .proj a k => by rw [Tm.rename, Tm.subst, Tm.rename_eq_subst ρ a]

theorem Tm.renameList_eq_subst (ρ : Nat → Nat) :
    ∀ ts : List Tm, Tm.renameList ρ ts = Tm.substList (Sb.ren ρ) ts
  | [] => rfl
  | t :: ts => by
    rw [Tm.renameList, Tm.substList, Tm.rename_eq_subst ρ t, Tm.renameList_eq_subst ρ ts]

theorem Arg.rename_eq_subst (ρ : Nat → Nat) : ∀ a : Arg, a.rename ρ = a.subst (Sb.ren ρ)
  | .tm t => by rw [Arg.rename, Arg.subst, Tm.rename_eq_subst ρ t]
  | .lv l => by rw [Arg.rename, Arg.subst, Lvl.rename_eq_subst]

theorem Arg.renameList_eq_subst (ρ : Nat → Nat) :
    ∀ as : List Arg, Arg.renameList ρ as = Arg.substList (Sb.ren ρ) as
  | [] => rfl
  | a :: as => by
    rw [Arg.renameList, Arg.substList, Arg.rename_eq_subst ρ a, Arg.renameList_eq_subst ρ as]

theorem Step.rename_eq_subst (ρ : Nat → Nat) : ∀ s : Step, s.rename ρ = s.subst (Sb.ren ρ)
  | .mk as k => by rw [Step.rename, Step.subst, Arg.renameList_eq_subst ρ as]

theorem Step.renameList_eq_subst (ρ : Nat → Nat) :
    ∀ ss : List Step, Step.renameList ρ ss = Step.substList (Sb.ren ρ) ss
  | [] => rfl
  | s :: ss => by
    rw [Step.renameList, Step.substList, Step.rename_eq_subst ρ s,
      Step.renameList_eq_subst ρ ss]

theorem Fix.rename_eq_subst (ρ : Nat → Nat) : ∀ f : Fix, f.rename ρ = f.subst (Sb.ren ρ)
  | .mk k v => by rw [Fix.rename, Fix.subst, Tm.rename_eq_subst ρ v]

theorem Fix.renameList_eq_subst (ρ : Nat → Nat) :
    ∀ fs : List Fix, Fix.renameList ρ fs = Fix.substList (Sb.ren ρ) fs
  | [] => rfl
  | f :: fs => by
    rw [Fix.renameList, Fix.substList, Fix.rename_eq_subst ρ f, Fix.renameList_eq_subst ρ fs]

theorem Br.rename_eq_subst (ρ : Nat → Nat) : ∀ b : Br, b.rename ρ = b.subst (Sb.ren ρ)
  | .mk n b => by rw [Br.rename, Br.subst, Tm.rename_eq_subst _ b, Sb.liftN_ren]

theorem Br.renameList_eq_subst (ρ : Nat → Nat) :
    ∀ bs : List Br, Br.renameList ρ bs = Br.substList (Sb.ren ρ) bs
  | [] => rfl
  | b :: bs => by
    rw [Br.renameList, Br.substList, Br.rename_eq_subst ρ b, Br.renameList_eq_subst ρ bs]
end


/-! ## Composition of substitutions -/

/-- apply a substitution to a substitution value -/
def Sv.subst (τ : Sb) : Sv → Sv
  | .v j => τ j
  | .t u => .t (u.subst τ)
  | .l m => .l (m.subst τ)

/-- the composition: first `σ`, then `τ` -/
def Sb.comp (σ τ : Sb) : Sb := fun i => (σ i).subst τ

/-- the term at a reference whose slot has the value `x`, followed by the steps `ss` -/
def Sv.refAt (x : Sv) (ss : List Step) : Tm :=
  match x with
  | .v j => .ref j ss
  | .t (.ref j st0) => .ref j (st0 ++ ss)
  | .t u => u
  | .l m => .U m

theorem Tm.subst_ref (σ : Sb) (i : Nat) (st : List Step) :
    (Tm.ref i st).subst σ = (σ i).refAt (Step.substList σ st) := by
  simp only [Tm.subst]
  cases σ i with
  | t u => cases u <;> rfl
  | _ => rfl

theorem Step.substList_append (σ : Sb) :
    ∀ a b : List Step, Step.substList σ (a ++ b) = Step.substList σ a ++ Step.substList σ b
  | [], _ => rfl
  | s :: a, b => by
    rw [List.cons_append, Step.substList, Step.substList, Step.substList_append σ a b,
      List.cons_append]

theorem Sv.refAt_subst (τ : Sb) (ss : List Step) :
    ∀ x : Sv, (x.refAt ss).subst τ = (x.subst τ).refAt (Step.substList τ ss)
  | .v j => by simp only [Sv.refAt, Sv.subst, Tm.subst_ref]
  | .l m => by simp only [Sv.refAt, Sv.subst, Tm.subst]
  | .t u => by
    cases u with
    | ref j st0 =>
      simp only [Sv.refAt, Sv.subst, Tm.subst_ref, Step.substList_append]
      cases τ j with
      | t w => cases w <;> simp only [List.append_assoc]
      | _ => rfl
    | _ => rfl

theorem Lvl.subst_subst_gen {σ τ θ : Sb} (h : ∀ i, (σ i).subst τ = θ i) :
    ∀ l : Lvl, (l.subst σ).subst τ = l.subst θ
  | .var i => by
    simp only [Lvl.subst]
    rw [← h i]
    cases σ i <;> simp only [Sv.subst, Lvl.subst]
  | .zero => rfl
  | .suc l => by rw [Lvl.subst, Lvl.subst, Lvl.subst, Lvl.subst_subst_gen h l]
  | .max a b => by
    rw [Lvl.subst, Lvl.subst, Lvl.subst, Lvl.subst_subst_gen h a, Lvl.subst_subst_gen h b]

theorem Cstr.subst_subst_gen {σ τ θ : Sb} (h : ∀ i, (σ i).subst τ = θ i) (c : Cstr) :
    (c.subst σ).subst τ = c.subst θ := by
  simp only [Cstr.subst, Lvl.subst_subst_gen h]

/-- the hypothesis of the composition lemma: `θ` is `σ` followed by `τ` -/
def CompH (σ τ θ : Sb) : Prop := ∀ i, (σ i).subst τ = θ i

theorem liftN_closed (P : Sb → Sb → Sb → Prop)
    (hl : ∀ σ τ θ, P σ τ θ → P σ.lift τ.lift θ.lift) :
    ∀ n σ τ θ, P σ τ θ → P (Sb.liftN n σ) (Sb.liftN n τ) (Sb.liftN n θ)
  | 0, _, _, _, hp => hp
  | n + 1, σ, τ, θ, hp => hl _ _ _ (liftN_closed P hl n σ τ θ hp)

section
variable (P : Sb → Sb → Sb → Prop) (hP : ∀ σ τ θ, P σ τ θ → CompH σ τ θ)
  (hl : ∀ σ τ θ, P σ τ θ → P σ.lift τ.lift θ.lift)
include hP hl
set_option linter.unusedSectionVars false

mutual
theorem Tm.subst_subst_gen (σ τ θ : Sb) (hp : P σ τ θ) :
    ∀ t : Tm, (t.subst σ).subst τ = t.subst θ
  | .ref i st => by
    rw [Tm.subst_ref, Sv.refAt_subst, Tm.subst_ref, hP _ _ _ hp i,
      Step.substList_subst_gen σ τ θ hp st]
  | .U x0 => by rw [Tm.subst, Tm.subst, Tm.subst, Lvl.subst_subst_gen (hP _ _ _ hp) x0]
  | .pi x0 x1 => by rw [Tm.subst, Tm.subst, Tm.subst, Tm.subst_subst_gen σ τ θ hp x0, Tm.subst_subst_gen _ _ _ (hl _ _ _ hp) x1]
  | .lam x0 => by rw [Tm.subst, Tm.subst, Tm.subst, Tm.subst_subst_gen _ _ _ (hl _ _ _ hp) x0]
  | .app x0 x1 => by rw [Tm.subst, Tm.subst, Tm.subst, Tm.subst_subst_gen σ τ θ hp x0, Tm.subst_subst_gen σ τ θ hp x1]
  | .sig x0 x1 => by rw [Tm.subst, Tm.subst, Tm.subst, Tm.subst_subst_gen σ τ θ hp x0, Tm.subst_subst_gen _ _ _ (hl _ _ _ hp) x1]
  | .pair x0 x1 => by rw [Tm.subst, Tm.subst, Tm.subst, Tm.subst_subst_gen σ τ θ hp x0, Tm.subst_subst_gen σ τ θ hp x1]
  | .fst x0 => by rw [Tm.subst, Tm.subst, Tm.subst, Tm.subst_subst_gen σ τ θ hp x0]
  | .snd x0 => by rw [Tm.subst, Tm.subst, Tm.subst, Tm.subst_subst_gen σ τ θ hp x0]
  | .id x0 x1 x2 => by rw [Tm.subst, Tm.subst, Tm.subst, Tm.subst_subst_gen σ τ θ hp x0, Tm.subst_subst_gen σ τ θ hp x1, Tm.subst_subst_gen σ τ θ hp x2]
  | .refl x0 => by rw [Tm.subst, Tm.subst, Tm.subst, Tm.subst_subst_gen σ τ θ hp x0]
  | .J x0 x1 x2 x3 x4 x5 => by rw [Tm.subst, Tm.subst, Tm.subst, Tm.subst_subst_gen σ τ θ hp x0, Tm.subst_subst_gen σ τ θ hp x1, Tm.subst_subst_gen σ τ θ hp x2, Tm.subst_subst_gen σ τ θ hp x3, Tm.subst_subst_gen σ τ θ hp x4, Tm.subst_subst_gen σ τ θ hp x5]
  | .lpi x0 => by rw [Tm.subst, Tm.subst, Tm.subst, Tm.subst_subst_gen _ _ _ (hl _ _ _ hp) x0]
  | .llam x0 => by rw [Tm.subst, Tm.subst, Tm.subst, Tm.subst_subst_gen _ _ _ (hl _ _ _ hp) x0]
  | .lapp x0 x1 => by rw [Tm.subst, Tm.subst, Tm.subst, Tm.subst_subst_gen σ τ θ hp x0, Lvl.subst_subst_gen (hP _ _ _ hp) x1]
  | .cpi x0 x1 => by rw [Tm.subst, Tm.subst, Tm.subst, Cstr.subst_subst_gen (hP _ _ _ hp) x0, Tm.subst_subst_gen _ _ _ (hl _ _ _ hp) x1]
  | .letE x0 x1 x2 => by rw [Tm.subst, Tm.subst, Tm.subst, Tm.subst_subst_gen σ τ θ hp x0, Tm.subst_subst_gen σ τ θ hp x1, Tm.subst_subst_gen _ _ _ (hl _ _ _ hp) x2]
  | .con x0 x1 => by rw [Tm.subst, Tm.subst, Tm.subst, Tm.substList_subst_gen σ τ θ hp x1]
  | .split x0 => by rw [Tm.subst, Tm.subst, Tm.subst, Br.substList_subst_gen σ τ θ hp x0]
  | .recT x0 x1 => by rw [Tm.subst, Tm.subst, Tm.subst, Tm.subst_subst_gen σ τ θ hp x0, Fix.substList_subst_gen σ τ θ hp x1]
  | .new x0 x1 => by rw [Tm.subst, Tm.subst, Tm.subst, Tm.subst_subst_gen σ τ θ hp x0, Tm.substList_subst_gen σ τ θ hp x1]
  | .proj x0 x1 => by rw [Tm.subst, Tm.subst, Tm.subst, Tm.subst_subst_gen σ τ θ hp x0]

theorem Tm.substList_subst_gen (σ τ θ : Sb) (hp : P σ τ θ) :
    ∀ ts : List Tm, Tm.substList τ (Tm.substList σ ts) = Tm.substList θ ts
  | [] => rfl
  | t :: ts => by
    rw [Tm.substList, Tm.substList, Tm.substList, Tm.subst_subst_gen σ τ θ hp t,
      Tm.substList_subst_gen σ τ θ hp ts]

theorem Arg.subst_subst_gen (σ τ θ : Sb) (hp : P σ τ θ) :
    ∀ a : Arg, (a.subst σ).subst τ = a.subst θ
  | .tm t => by rw [Arg.subst, Arg.subst, Arg.subst, Tm.subst_subst_gen σ τ θ hp t]
  | .lv l => by rw [Arg.subst, Arg.subst, Arg.subst, Lvl.subst_subst_gen (hP _ _ _ hp) l]

theorem Arg.substList_subst_gen (σ τ θ : Sb) (hp : P σ τ θ) :
    ∀ as : List Arg, Arg.substList τ (Arg.substList σ as) = Arg.substList θ as
  | [] => rfl
  | a :: as => by
    rw [Arg.substList, Arg.substList, Arg.substList, Arg.subst_subst_gen σ τ θ hp a,
      Arg.substList_subst_gen σ τ θ hp as]

theorem Step.subst_subst_gen (σ τ θ : Sb) (hp : P σ τ θ) :
    ∀ s : Step, (s.subst σ).subst τ = s.subst θ
  | .mk as k => by
    rw [Step.subst, Step.subst, Step.subst, Arg.substList_subst_gen σ τ θ hp as]

theorem Step.substList_subst_gen (σ τ θ : Sb) (hp : P σ τ θ) :
    ∀ ss : List Step, Step.substList τ (Step.substList σ ss) = Step.substList θ ss
  | [] => rfl
  | s :: ss => by
    rw [Step.substList, Step.substList, Step.substList, Step.subst_subst_gen σ τ θ hp s,
      Step.substList_subst_gen σ τ θ hp ss]

theorem Fix.subst_subst_gen (σ τ θ : Sb) (hp : P σ τ θ) :
    ∀ f : Fix, (f.subst σ).subst τ = f.subst θ
  | .mk k v => by rw [Fix.subst, Fix.subst, Fix.subst, Tm.subst_subst_gen σ τ θ hp v]

theorem Fix.substList_subst_gen (σ τ θ : Sb) (hp : P σ τ θ) :
    ∀ fs : List Fix, Fix.substList τ (Fix.substList σ fs) = Fix.substList θ fs
  | [] => rfl
  | f :: fs => by
    rw [Fix.substList, Fix.substList, Fix.substList, Fix.subst_subst_gen σ τ θ hp f,
      Fix.substList_subst_gen σ τ θ hp fs]

theorem Br.subst_subst_gen (σ τ θ : Sb) (hp : P σ τ θ) :
    ∀ b : Br, (b.subst σ).subst τ = b.subst θ
  | .mk n b => by
    rw [Br.subst, Br.subst, Br.subst,
      Tm.subst_subst_gen _ _ _ (liftN_closed P hl n σ τ θ hp) b]

theorem Br.substList_subst_gen (σ τ θ : Sb) (hp : P σ τ θ) :
    ∀ bs : List Br, Br.substList τ (Br.substList σ bs) = Br.substList θ bs
  | [] => rfl
  | b :: bs => by
    rw [Br.substList, Br.substList, Br.substList, Br.subst_subst_gen σ τ θ hp b,
      Br.substList_subst_gen σ τ θ hp bs]
end
end


theorem Sv.subst_subst_gen (P : Sb → Sb → Sb → Prop) (hP : ∀ σ τ θ, P σ τ θ → CompH σ τ θ)
    (hl : ∀ σ τ θ, P σ τ θ → P σ.lift τ.lift θ.lift) (σ τ θ : Sb) (hp : P σ τ θ) :
    ∀ x : Sv, (x.subst σ).subst τ = x.subst θ
  | .v j => hP _ _ _ hp j
  | .t u => by simp only [Sv.subst, Tm.subst_subst_gen P hP hl σ τ θ hp u]
  | .l m => by simp only [Sv.subst, Lvl.subst_subst_gen (hP _ _ _ hp) m]

theorem Sv.rename_eq_subst (ρ : Nat → Nat) : ∀ x : Sv, x.rename ρ = x.subst (Sb.ren ρ)
  | .v _ => rfl
  | .t u => by simp only [Sv.rename, Sv.subst, Tm.rename_eq_subst]
  | .l m => by simp only [Sv.rename, Sv.subst, Lvl.rename_eq_subst]

/-! ### A renaming, then a substitution -/

/-- the triples of a renaming, a substitution and their composition -/
def RenSub (σ τ θ : Sb) : Prop := ∃ ρ, σ = Sb.ren ρ ∧ θ = fun i => τ (ρ i)

theorem RenSub.comp {σ τ θ : Sb} : RenSub σ τ θ → CompH σ τ θ := by
  rintro ⟨ρ, rfl, rfl⟩ i; rfl

theorem RenSub.lift {σ τ θ : Sb} : RenSub σ τ θ → RenSub σ.lift τ.lift θ.lift := by
  rintro ⟨ρ, rfl, rfl⟩
  refine ⟨liftRen ρ, Sb.lift_ren ρ, ?_⟩
  funext i; cases i <;> rfl

theorem Tm.subst_ren_subst (ρ : Nat → Nat) (τ : Sb) (t : Tm) :
    (t.subst (Sb.ren ρ)).subst τ = t.subst (fun i => τ (ρ i)) :=
  Tm.subst_subst_gen RenSub (fun _ _ _ => RenSub.comp) (fun _ _ _ => RenSub.lift) _ _ _
    ⟨ρ, rfl, rfl⟩ t

theorem Sv.subst_ren_subst (ρ : Nat → Nat) (τ : Sb) (x : Sv) :
    (x.subst (Sb.ren ρ)).subst τ = x.subst (fun i => τ (ρ i)) :=
  Sv.subst_subst_gen RenSub (fun _ _ _ => RenSub.comp) (fun _ _ _ => RenSub.lift) _ _ _
    ⟨ρ, rfl, rfl⟩ x

/-! ### A substitution, then a renaming -/

/-- the triples of a substitution, a renaming and their composition -/
def SubRen (σ τ θ : Sb) : Prop := ∃ ρ, τ = Sb.ren ρ ∧ θ = fun i => (σ i).subst (Sb.ren ρ)

theorem SubRen.comp {σ τ θ : Sb} : SubRen σ τ θ → CompH σ τ θ := by
  rintro ⟨ρ, rfl, rfl⟩ i; rfl

theorem SubRen.lift {σ τ θ : Sb} : SubRen σ τ θ → SubRen σ.lift τ.lift θ.lift := by
  rintro ⟨ρ, rfl, rfl⟩
  refine ⟨liftRen ρ, Sb.lift_ren ρ, ?_⟩
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    show ((σ i).subst (Sb.ren ρ)).rename (· + 1) = ((σ i).rename (· + 1)).subst _
    rw [Sv.rename_eq_subst, Sv.rename_eq_subst, Sv.subst_ren_subst, Sv.subst_ren_subst]
    rfl

theorem Tm.subst_subst_ren (σ : Sb) (ρ : Nat → Nat) (t : Tm) :
    (t.subst σ).subst (Sb.ren ρ) = t.subst (fun i => (σ i).subst (Sb.ren ρ)) :=
  Tm.subst_subst_gen SubRen (fun _ _ _ => SubRen.comp) (fun _ _ _ => SubRen.lift) _ _ _
    ⟨ρ, rfl, rfl⟩ t

theorem Sv.subst_subst_ren (σ : Sb) (ρ : Nat → Nat) (x : Sv) :
    (x.subst σ).subst (Sb.ren ρ) = x.subst (fun i => (σ i).subst (Sb.ren ρ)) :=
  Sv.subst_subst_gen SubRen (fun _ _ _ => SubRen.comp) (fun _ _ _ => SubRen.lift) _ _ _
    ⟨ρ, rfl, rfl⟩ x

/-! ### Two substitutions -/

theorem CompH.lift {σ τ θ : Sb} (h : CompH σ τ θ) : CompH σ.lift τ.lift θ.lift := by
  intro i
  cases i with
  | zero => rfl
  | succ i =>
    show ((σ i).rename (· + 1)).subst τ.lift = (θ i).rename (· + 1)
    rw [← h i, Sv.rename_eq_subst, Sv.rename_eq_subst, Sv.subst_ren_subst, Sv.subst_subst_ren]
    congr 1
    funext j
    show (τ j).rename (· + 1) = _
    rw [Sv.rename_eq_subst]

/-- **Composition of substitutions.** -/
theorem Tm.subst_subst (σ τ : Sb) (t : Tm) : (t.subst σ).subst τ = t.subst (Sb.comp σ τ) :=
  Tm.subst_subst_gen CompH (fun _ _ _ h => h) (fun _ _ _ => CompH.lift) _ _ _ (fun _ => rfl) t

/-- composition of substitutions in a level -/
theorem Lvl.subst_subst (σ τ : Sb) (l : Lvl) : (l.subst σ).subst τ = l.subst (Sb.comp σ τ) :=
  Lvl.subst_subst_gen (fun _ => rfl) l

/-- composition of renamings -/
theorem Tm.rename_rename (ρ ρ' : Nat → Nat) (t : Tm) :
    (t.rename ρ).rename ρ' = t.rename (fun i => ρ' (ρ i)) := by
  rw [Tm.rename_eq_subst, Tm.rename_eq_subst, Tm.rename_eq_subst, Tm.subst_ren_subst]; rfl

end Unit.Kernel
