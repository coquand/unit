module

public import UnitProof.LevelCorrect
public import Unit.Check

/-!
# Correctness of checking levels

UnitProof/LevelCheck.lean -- the checker's `checkLv` accepts only levels
whose evaluation is well formed in the kernel, with offsets that are not
negative (as `leq_correct` requires).

The checking context `cx` corresponds to a kernel context `Γ` through the
interpretation `η` of the checker's level variables. The invariant is that
each level variable in scope is bound to a level whose atoms are good:
`"0"` or a variable well formed in `Γ`, with an offset that is not negative.

## Main results

* `Unit.Proof.good_max`, `Unit.Proof.good_suc`: good levels are closed under
  the operations of the checker's levels.
* `Unit.Proof.checkLv_correct`: if `checkLv cx l` succeeds, the evaluation
  of `l` is good.
* `Unit.Proof.lvWF_joinK`: a good level is well formed in the kernel.
-/

@[expose] public section

namespace Unit.Proof

open Unit.Kernel (LvWF Ctx)

variable {Γ : Ctx} {η : String → KL}

/-- an atom is good: `"0"` or a variable well formed in `Γ`, with an offset
that is not negative -/
def GoodAtom (Γ : Ctx) (η : String → KL) (a : Atom) : Prop :=
  (a.1 = "0" ∨ LvWF Γ (η a.1)) ∧ 0 ≤ a.2

/-- every atom of the level is good -/
def GoodLvl (Γ : Ctx) (η : String → KL) (l : Unit.Lvl) : Prop :=
  ∀ a ∈ l.atoms, GoodAtom Γ η a

theorem good_mergeAtoms (r : List Atom) (h : ∀ a ∈ r, GoodAtom Γ η a) :
    ∀ a ∈ Unit.Lvl.mergeAtoms r, GoodAtom Γ η a := by
  induction r using Unit.Lvl.mergeAtoms.induct with
  | case1 x k y j rest hxy ih =>
    rw [Unit.Lvl.mergeAtoms]
    simp only [show (x == y) = true by simpa using hxy, ↓reduceIte]
    apply ih
    intro a ha
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · obtain ⟨h1, h2⟩ := h (x, k) (by simp)
      obtain ⟨_, h3⟩ := h (y, j) (by simp)
      exact ⟨h1, by simp only; omega⟩
    · exact h a (by simp [ha])
  | case2 x k y j rest hxy ih =>
    rw [Unit.Lvl.mergeAtoms]
    simp only [show (x == y) = false by simpa using hxy, Bool.false_eq_true, ↓reduceIte]
    intro a ha
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact h _ (by simp)
    · exact ih (fun b hb => h b (by simp_all)) a (by simpa using ha)
  | case3 r hr =>
    rw [Unit.Lvl.mergeAtoms.eq_def]
    split
    · rename_i x k y j rest
      exact absurd rfl (hr x k y j rest)
    · exact h

theorem good_drop0 (r : List Atom) (h : ∀ a ∈ r, GoodAtom Γ η a) :
    ∀ a ∈ Unit.Lvl.drop0 r, GoodAtom Γ η a := by
  unfold Unit.Lvl.drop0
  split
  · split
    · intro a ha; exact h a ((List.mem_filter.mp ha).1)
    · exact h
  · exact h

theorem good_max {a b : Unit.Lvl} (ha : GoodLvl Γ η a) (hb : GoodLvl Γ η b) :
    GoodLvl Γ η (Unit.Lvl.max a b) := by
  unfold GoodLvl Unit.Lvl.max Unit.Lvl.norm
  apply good_drop0
  apply good_mergeAtoms
  intro x hx
  rw [List.mem_mergeSort] at hx
  rcases List.mem_append.mp hx with hx | hx
  · exact ha x hx
  · exact hb x hx

theorem good_suc {a : Unit.Lvl} (ha : GoodLvl Γ η a) : GoodLvl Γ η a.suc := by
  intro x hx
  simp only [Unit.Lvl.suc, List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨h1, h2⟩ := ha y hy
  exact ⟨h1, by simp only; omega⟩

theorem good_zero : GoodLvl Γ η Unit.Lvl.zero := by
  intro a ha
  simp only [Unit.Lvl.zero, List.mem_cons, List.not_mem_nil, or_false] at ha
  subst ha
  exact ⟨.inl rfl, by simp⟩

/-- The invariant of a checking context: each level variable in scope is
bound to a good level. -/
def LvlsGood (Γ : Ctx) (η : String → KL) (cx : Cx) : Prop :=
  ∀ x ∈ cx.lvls, GoodLvl Γ η (lookupLvl cx.env x)

/-- **Correctness of `checkLv`.** If `checkLv cx l` succeeds in a context
satisfying the invariant, the evaluation of `l` is good. -/
theorem checkLv_correct {cx : Cx} (hcx : LvlsGood Γ η cx) :
    ∀ {l : Lv}, checkLv cx l = .ok () → GoodLvl Γ η (evalLv cx.env l)
  | .var x, h => by
    unfold checkLv at h
    split at h
    · rename_i hx
      exact hcx x (List.contains_iff_mem.mp hx)
    · simp [failWith, throw, throwThe, MonadExceptOf.throw] at h
  | .suc m, h => by
    unfold checkLv at h
    exact good_suc (checkLv_correct hcx h)
  | .max a b, h => by
    unfold checkLv at h
    cases ha : checkLv cx a with
    | error e => simp [ha, bind, Except.bind] at h
    | ok u =>
      rw [ha] at h
      exact good_max (checkLv_correct hcx (by cases u; exact ha)) (checkLv_correct hcx h)
  | .zero, _ => good_zero

theorem lvWF_sucN {l : KL} (h : LvWF Γ l) : ∀ n, LvWF Γ (sucN n l)
  | 0 => h
  | n + 1 => .suc (lvWF_sucN h n)

theorem lvWF_atomK {a : Atom} (h : GoodAtom Γ η a) : LvWF Γ (atomK η a) := by
  unfold atomK
  apply lvWF_sucN
  split
  · exact .zero
  · rcases h.1 with h1 | h1
    · contradiction
    · exact h1

/-- A good level is well formed in the kernel. -/
theorem lvWF_joinK : ∀ {as : List Atom}, (∀ a ∈ as, GoodAtom Γ η a) → LvWF Γ (joinK η as)
  | [], _ => .zero
  | a :: as, h => .max (lvWF_atomK (h a (by simp))) (lvWF_joinK (fun b hb => h b (by simp [hb])))

/-- The offsets of a good level are not negative, as `leq_correct` requires. -/
theorem GoodLvl.nn {l : Unit.Lvl} (h : GoodLvl Γ η l) : AtomsNN l.atoms :=
  fun a ha => (h a ha).2

end Unit.Proof
