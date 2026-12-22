module

public import UnitProof.LevelModel

/-!
# Correctness of the level solver

UnitProof/LevelCorrect.lean -- the level solver of the checker accepts only
inequalities derivable in the kernel.

A theory of the checker is built from the empty theory by `addVar` and
`addCstr`. If each constraint added is derivable in the kernel context `Γ`
(under the interpretation `η` of the level variables), then every
inequality that `leq` accepts is derivable in `Γ`:

* if `Γ` has a model in ℕ, so do the clauses of the theory; then the theory
  has no loop (`hasLoop_noModel`), the forward reasoning never passes its
  cap (`leastModel_ne_none`), and what it derives is sound (`leq_sound`).

The hypothesis that `Γ` has a model in ℕ (`LvModel`) is needed. If the
constraints of `Γ` have no model, the theory of the checker has a loop and
the checker accepts every inequality (and `convNames` every conversion),
while the kernel does not: for instance from `l < l` the kernel does not
derive `1 <= 0`. This is a difference between the checker and the kernel,
not covered by this theorem.

## Main results

* `Unit.Proof.LvLe.sound`: `LvLe` is sound for models in ℕ.
* `Unit.Proof.Built`: the theories built from constraints derivable in `Γ`,
  with `Built.wf` and `Built.ok`.
* `Unit.Proof.leq_correct`: `leq th l m = true` implies `l <= m` in the kernel,
  for every built theory.
-/

@[expose] public section

namespace Unit.Proof

open Unit.Kernel (LvLe Ctx)

variable {Γ : Ctx} {η : String → KL}

/-! ## Models of the constraints of a context in ℕ -/

/-- the value of a level in ℕ, with `σ` giving the level variables -/
def _root_.Unit.Kernel.Lvl.eval (σ : Nat → Nat) : KL → Nat
  | .var i => σ i
  | .zero => 0
  | .suc l => l.eval σ + 1
  | .max a b => Nat.max (a.eval σ) (b.eval σ)

/-- the constraint holds in ℕ under `σ` -/
def _root_.Unit.Kernel.Cstr.holdsIn (σ : Nat → Nat) (c : Unit.Kernel.Cstr) : Prop :=
  match c.rel with
  | .le => c.l.eval σ ≤ c.m.eval σ
  | .lt => c.l.eval σ + 1 ≤ c.m.eval σ
  | .eq => c.l.eval σ = c.m.eval σ

/-- `σ` satisfies every constraint of `Γ` -/
def LvModel (Γ : Ctx) (σ : Nat → Nat) : Prop :=
  ∀ i c, Γ.lookup i = some (.cstr c) → c.holdsIn σ

/-! ## Soundness of `LvLe` in ℕ -/

theorem LvLe.sound {σ : Nat → Nat} (hσ : LvModel Γ σ) {a b : KL} (h : LvLe Γ a b) :
    a.eval σ ≤ b.eval σ := by
  induction h with
  | refl => exact Nat.le_refl _
  | trans _ _ ih1 ih2 => exact Nat.le_trans ih1 ih2
  | zero => simp [Unit.Kernel.Lvl.eval]
  | maxL => simp only [Unit.Kernel.Lvl.eval, Nat.max_def]; split <;> omega
  | maxR => simp only [Unit.Kernel.Lvl.eval, Nat.max_def]; split <;> omega
  | maxLub _ _ ih1 ih2 => simp only [Unit.Kernel.Lvl.eval, Nat.max_def]; split <;> omega
  | sucMono _ ih => simp only [Unit.Kernel.Lvl.eval]; omega
  | sucInfl => simp only [Unit.Kernel.Lvl.eval]; omega
  | sucMax => simp only [Unit.Kernel.Lvl.eval, Nat.max_def]; split <;> split <;> omega
  | hypLe h => exact hσ _ _ h
  | hypLt h => exact hσ _ _ h
  | hypEqL h => have := hσ _ _ h; simp only [Unit.Kernel.Cstr.holdsIn] at this; omega
  | hypEqR h => have := hσ _ _ h; simp only [Unit.Kernel.Cstr.holdsIn] at this; omega

/-! ## From a model of `Γ` to a model of the clauses -/

theorem eval_sucN (σ : Nat → Nat) (n : Nat) (a : KL) : (sucN n a).eval σ = a.eval σ + n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sucN, Unit.Kernel.Lvl.eval, ih]; omega

/-- the assignment of the checker's level variables given by a model of `Γ` -/
def assign (η : String → KL) (σ : Nat → Nat) (x : String) : Nat := (η x).eval σ

theorem eval_atomK (σ : Nat → Nat) {a : Atom} (ha : 0 ≤ a.2) :
    ((atomK η a).eval σ : Int) = ev (assign η σ) a := by
  unfold atomK ev base assign
  rw [eval_sucN]
  split <;> simp [Unit.Kernel.Lvl.eval] <;> omega

theorem exists_ge_joinK (σ : Nat → Nat) {v : Nat} :
    ∀ {as : List Atom}, as ≠ [] → v ≤ (joinK η as).eval σ →
      ∃ a ∈ as, v ≤ (atomK η a).eval σ
  | [a], _, h => ⟨a, by simp, by
      simp only [joinK, Unit.Kernel.Lvl.eval, Nat.max_def] at h; split at h <;> omega⟩
  | a :: b :: as, _, h => by
    rw [joinK, Unit.Kernel.Lvl.eval] at h
    by_cases hv : v ≤ (atomK η a).eval σ
    · exact ⟨a, by simp, hv⟩
    · have h' : v ≤ (joinK η (b :: as)).eval σ := by
        simp only [Nat.max_def] at h; split at h <;> omega
      obtain ⟨c, hc, hv⟩ := exists_ge_joinK σ (List.cons_ne_nil _ _) h'
      exact ⟨c, List.mem_cons_of_mem _ hc, hv⟩

/-- A model of `Γ` gives a model of the clauses of a theory sound in `Γ`. -/
theorem model_of_ok {th : Theory} (hth : TheoryOK Γ η th) {σ : Nat → Nat}
    (hσ : LvModel Γ σ) : IsModel (assign η σ) th.cl := by
  intro c hc
  obtain ⟨hle, hne, hnn, hl⟩ := hth c hc
  have hs := LvLe.sound hσ hle
  obtain ⟨a, ha, hv⟩ := exists_ge_joinK σ hne hs
  refine ⟨a, ha, ?_⟩
  rw [← eval_atomK σ hl, ← eval_atomK σ (hnn a ha)]
  exact_mod_cast hv

/-! ## Well-formed theories -/

/-- The invariants of the theories of the checker: offsets of bodies are not
negative, heads are `"0"` or variables of the theory, and a loop means that
the clauses have no model. -/
structure TheoryWF (th : Theory) : Prop where
  /-- the offsets of the bodies are not negative -/
  nn : ∀ c ∈ th.cl, AtomsNN c.1
  /-- the heads are `"0"` or variables -/
  heads : ∀ c ∈ th.cl, c.2.1 = "0" ∨ c.2.1 ∈ th.vars
  /-- a loop means no model -/
  loop : th.loop = true → ∀ ρ, ¬ IsModel ρ th.cl

/-- **Correctness of `leq`.** For a well-formed theory whose clauses are sound
in `Γ`, where the constraints of `Γ` have a model in ℕ, `leq th l m = true`
implies `l <= m` in the kernel. -/
theorem leq_correct {th : Theory} {l m : Unit.Lvl} (hth : TheoryOK Γ η th)
    (hwf : TheoryWF th) {σ : Nat → Nat} (hσ : LvModel Γ σ) (hl : AtomsNN l.atoms)
    (h : th.leq l m = true) :
    LvLe Γ (joinK η l.atoms) (joinK η m.atoms) := by
  have hm := model_of_ok hth hσ
  have hloop : th.loop = false := by
    cases h' : th.loop
    · rfl
    · exact absurd hm (hwf.loop h' _)
  exact leq_sound hth hl hloop (fun f0 => leastModel_ne_none f0 hm hwf.nn hwf.heads) h

/-- A theory sound in a context with a model in ℕ has no loop: so the
checker's collapse (`convNames` accepting everything) never happens there. -/
theorem loop_false {th : Theory} (hth : TheoryOK Γ η th) (hwf : TheoryWF th)
    {σ : Nat → Nat} (hσ : LvModel Γ σ) : th.loop = false := by
  cases h' : th.loop
  · rfl
  · exact absurd (model_of_ok hth hσ) (hwf.loop h' _)

/-! ## Building theories -/

/-- the constraint holds in `Γ`, in the form of the clauses of the checker -/
def CstrOK (Γ : Ctx) (η : String → KL) : Cstr → Prop
  | .eq l m => LvLe Γ (joinK η l.atoms) (joinK η m.atoms) ∧ LvLe Γ (joinK η m.atoms) (joinK η l.atoms)
  | .le l m => LvLe Γ (joinK η l.atoms) (joinK η m.atoms)
  | .lt l m => LvLe Γ (joinK η l.suc.atoms) (joinK η m.atoms)

/-- the levels of a constraint are joins of atoms with offsets at least 0 -/
def CstrWF : Cstr → Prop
  | .eq l m | .le l m | .lt l m =>
    l.atoms ≠ [] ∧ m.atoms ≠ [] ∧ AtomsNN l.atoms ∧ AtomsNN m.atoms

/-- The theories built from the empty theory by adding variables and
constraints that hold in `Γ`. -/
inductive Built (Γ : Ctx) (η : String → KL) : Theory → Prop where
  /-- the empty theory -/
  | empty : Built Γ η Theory.empty
  /-- a new level variable -/
  | addVar : Built Γ η th → Built Γ η (th.addVar v)
  /-- a constraint that holds in `Γ` -/
  | addCstr : Built Γ η th → CstrWF c → CstrOK Γ η c → Built Γ η (th.addCstr c)

theorem addVar_cl (v : String) (th : Theory) :
    (th.addVar v).cl = th.cl ∨ (th.addVar v).cl = ([(v, 0)], ("0", 0)) :: th.cl := by
  unfold Theory.addVar; split
  · exact .inl rfl
  · exact .inr rfl

theorem addVar_vars (v : String) (th : Theory) : v ∈ (th.addVar v).vars ∧
    ∀ x ∈ th.vars, x ∈ (th.addVar v).vars := by
  unfold Theory.addVar; split
  · rename_i h; exact ⟨by simpa using h, fun _ hx => hx⟩
  · exact ⟨by simp, fun _ hx => by simp [hx]⟩

theorem addVar_loop (v : String) (th : Theory) : (th.addVar v).loop = th.loop := by
  unfold Theory.addVar; split <;> rfl

/-- a model of a superset of clauses is a model of the subset -/
theorem isModel_sub {ρ : String → Nat} {cs cs' : List Clause} (h : ∀ c ∈ cs, c ∈ cs')
    (hm : IsModel ρ cs') : IsModel ρ cs := fun c hc => hm c (h c hc)

theorem wf_addVar {th : Theory} (v : String) (hwf : TheoryWF th) : TheoryWF (th.addVar v) := by
  have hv := addVar_vars v th
  have hsub : ∀ c ∈ th.cl, c ∈ (th.addVar v).cl := by
    intro c hc
    rcases addVar_cl v th with h | h <;> rw [h]
    · exact hc
    · exact List.mem_cons_of_mem _ hc
  refine ⟨fun c hc => ?_, fun c hc => ?_, fun hl ρ hm => ?_⟩
  · rcases addVar_cl v th with h | h <;> rw [h] at hc
    · exact hwf.nn c hc
    · rcases List.mem_cons.mp hc with rfl | hc
      · intro a ha; simp at ha; rw [ha]; show (0 : Int) ≤ 0; omega
      · exact hwf.nn c hc
  · rcases addVar_cl v th with h | h <;> rw [h] at hc
    · rcases hwf.heads c hc with h' | h'
      · exact .inl h'
      · exact .inr (hv.2 _ h')
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact .inl rfl
      · rcases hwf.heads c hc with h' | h'
        · exact .inl h'
        · exact .inr (hv.2 _ h')
  · rw [addVar_loop] at hl
    exact hwf.loop hl ρ (isModel_sub hsub hm)

theorem ok_addVar {th : Theory} (v : String) (hok : TheoryOK Γ η th) :
    TheoryOK Γ η (th.addVar v) := by
  intro c hc
  rcases addVar_cl v th with h | h <;> rw [h] at hc
  · exact hok c hc
  · rcases List.mem_cons.mp hc with rfl | hc
    · refine ⟨?_, by simp, fun a ha => by simp at ha; rw [ha]; show (0 : Int) ≤ 0; omega,
      show (0 : Int) ≤ 0 by omega⟩
      simp only [atomK]
      exact .zero
    · exact hok c hc

/-- the variables, clauses and loop flag after adding several variables -/
theorem foldr_addVar (vs : List String) (th : Theory) :
    (∀ x ∈ vs, x ∈ (vs.foldr Theory.addVar th).vars) ∧
    (∀ x ∈ th.vars, x ∈ (vs.foldr Theory.addVar th).vars) ∧
    (vs.foldr Theory.addVar th).loop = th.loop := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    simp only [List.foldr_cons]
    have h := addVar_vars v (vs.foldr Theory.addVar th)
    refine ⟨fun x hx => ?_, fun x hx => h.2 _ (ih.2.1 x hx), by rw [addVar_loop, ih.2.2]⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact h.2 _ (ih.1 x hx)

theorem foldr_addVar_cl (vs : List String) (th : Theory) :
    ∀ c ∈ th.cl, c ∈ (vs.foldr Theory.addVar th).cl := by
  induction vs with
  | nil => exact fun _ h => h
  | cons v vs ih =>
    intro c hc
    simp only [List.foldr_cons]
    rcases addVar_cl v (vs.foldr Theory.addVar th) with h | h <;> rw [h]
    · exact ih c hc
    · exact List.mem_cons_of_mem _ (ih c hc)

theorem wf_foldr_addVar (vs : List String) {th : Theory} (hwf : TheoryWF th) :
    TheoryWF (vs.foldr Theory.addVar th) := by
  induction vs with
  | nil => exact hwf
  | cons v vs ih => exact wf_addVar v ih

theorem ok_foldr_addVar (vs : List String) {th : Theory} (hok : TheoryOK Γ η th) :
    TheoryOK Γ η (vs.foldr Theory.addVar th) := by
  induction vs with
  | nil => exact hok
  | cons v vs ih => exact ok_addVar v ih

/-- the clauses of `l <= m` are sound if `l <= m` holds -/
theorem ok_leClauses {l m : Unit.Lvl} (h : LvLe Γ (joinK η l.atoms) (joinK η m.atoms))
    (hm : m.atoms ≠ []) (hmn : AtomsNN m.atoms) (hln : AtomsNN l.atoms) :
    ∀ c ∈ Theory.leClauses l m, ClauseOK Γ η c := by
  intro c hc
  simp only [Theory.leClauses, List.mem_map] at hc
  obtain ⟨b, hb, rfl⟩ := hc
  exact ⟨.trans (le_joinK hb) h, hm, hmn, hln b hb⟩

theorem heads_leClauses {l m : Unit.Lvl} {vs : List String}
    (hv : ∀ a ∈ l.atoms, a.1 = "0" ∨ a.1 ∈ vs) :
    ∀ c ∈ Theory.leClauses l m, c.2.1 = "0" ∨ c.2.1 ∈ vs := by
  intro c hc
  simp only [Theory.leClauses, List.mem_map] at hc
  obtain ⟨b, hb, rfl⟩ := hc
  exact hv b hb

theorem nn_leClauses {l m : Unit.Lvl} (hmn : AtomsNN m.atoms) :
    ∀ c ∈ Theory.leClauses l m, AtomsNN c.1 := by
  intro c hc
  simp only [Theory.leClauses, List.mem_map] at hc
  obtain ⟨b, _, rfl⟩ := hc
  exact hmn

theorem atoms_vars (l : Unit.Lvl) : ∀ a ∈ l.atoms, a.1 = "0" ∨ a.1 ∈ l.vars := by
  intro a ha
  by_cases h : a.1 = "0"
  · exact .inl h
  · right
    simp only [Unit.Lvl.vars, List.mem_map, List.mem_filter]
    exact ⟨a, ⟨ha, by simpa using h⟩, rfl⟩

theorem suc_atoms_nn {l : Unit.Lvl} (h : AtomsNN l.atoms) : AtomsNN l.suc.atoms := by
  intro a ha
  simp only [Unit.Lvl.suc, List.mem_map] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  have := h b hb; simp only; omega

theorem suc_atoms_vars (l : Unit.Lvl) : ∀ a ∈ l.suc.atoms, a.1 = "0" ∨ a.1 ∈ l.vars := by
  intro a ha
  simp only [Unit.Lvl.suc, List.mem_map] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  exact atoms_vars l b hb

/-- the clauses of a constraint: soundness, heads and offsets -/
theorem cstrClauses_props {c : Cstr} (hwf : CstrWF c) (hok : CstrOK Γ η c) {vs : List String}
    (hvs : ∀ x ∈ (Theory.cstrLvls c).flatMap Unit.Lvl.vars, x ∈ vs) :
    ∀ cl ∈ Theory.cstrClauses c,
      ClauseOK Γ η cl ∧ (cl.2.1 = "0" ∨ cl.2.1 ∈ vs) ∧ AtomsNN cl.1 := by
  have hv : ∀ l ∈ Theory.cstrLvls c, ∀ x ∈ l.vars, x ∈ vs :=
    fun l hl x hx => hvs x (List.mem_flatMap.mpr ⟨l, hl, hx⟩)
  have lift : ∀ {l : Unit.Lvl}, l ∈ Theory.cstrLvls c → ∀ a ∈ l.atoms, a.1 = "0" ∨ a.1 ∈ vs :=
    fun hl a ha => (atoms_vars _ a ha).imp id (hv _ hl _)
  intro cl hcl
  cases c with
  | eq l m =>
    obtain ⟨hl0, hm0, hln, hmn⟩ := hwf
    simp only [Theory.cstrClauses, List.mem_append] at hcl
    rcases hcl with hcl | hcl
    · exact ⟨ok_leClauses hok.1 hm0 hmn hln _ hcl,
        heads_leClauses (lift (by simp [Theory.cstrLvls])) _ hcl, nn_leClauses hmn _ hcl⟩
    · exact ⟨ok_leClauses hok.2 hl0 hln hmn _ hcl,
        heads_leClauses (lift (by simp [Theory.cstrLvls])) _ hcl, nn_leClauses hln _ hcl⟩
  | le l m =>
    obtain ⟨_, hm0, hln, hmn⟩ := hwf
    simp only [Theory.cstrClauses] at hcl
    exact ⟨ok_leClauses hok hm0 hmn hln _ hcl,
      heads_leClauses (lift (by simp [Theory.cstrLvls])) _ hcl, nn_leClauses hmn _ hcl⟩
  | lt l m =>
    obtain ⟨_, hm0, hln, hmn⟩ := hwf
    simp only [Theory.cstrClauses] at hcl
    refine ⟨ok_leClauses hok hm0 hmn (suc_atoms_nn hln) _ hcl, ?_, nn_leClauses hmn _ hcl⟩
    refine heads_leClauses (fun a ha => ?_) _ hcl
    exact (suc_atoms_vars l a ha).imp id (hv l (by simp [Theory.cstrLvls]) _)

/-- the theories built from constraints that hold in `Γ` are well formed and
sound in `Γ` -/
theorem Built.wf_ok {th : Theory} (h : Built Γ η th) : TheoryWF th ∧ TheoryOK Γ η th := by
  induction h with
  | empty => exact ⟨⟨by simp [Theory.empty], by simp [Theory.empty], by simp [Theory.empty]⟩,
      by simp [TheoryOK, Theory.empty]⟩
  | addVar _ ih => exact ⟨wf_addVar _ ih.1, ok_addVar _ ih.2⟩
  | @addCstr th c _ hcw hco ih =>
    obtain ⟨hwf, hok⟩ := ih
    let vs := ((Theory.cstrLvls c).flatMap Unit.Lvl.vars).eraseDups
    have hf := foldr_addVar vs th
    have hwf1 := wf_foldr_addVar vs hwf
    have hok1 := ok_foldr_addVar (Γ := Γ) (η := η) vs hok
    have hprops := cstrClauses_props hcw hco (vs := (vs.foldr Theory.addVar th).vars)
      (fun x hx => hf.1 x (List.mem_eraseDups.mpr hx))
    -- the theory with the new clauses
    have hwf2 : TheoryWF { vs.foldr Theory.addVar th with
        cl := Theory.cstrClauses c ++ (vs.foldr Theory.addVar th).cl } := by
      refine ⟨fun cl hcl => ?_, fun cl hcl => ?_, fun hl => ?_⟩
      · rcases List.mem_append.mp hcl with h | h
        · exact (hprops cl h).2.2
        · exact hwf1.nn cl h
      · rcases List.mem_append.mp hcl with h | h
        · exact (hprops cl h).2.1
        · exact hwf1.heads cl h
      · intro ρ hm
        exact hwf1.loop hl ρ (isModel_sub (fun c hc => List.mem_append_right _ hc) hm)
    refine ⟨⟨hwf2.nn, hwf2.heads, fun hl ρ hm => ?_⟩, fun cl hcl => ?_⟩
    · simp only [Theory.addCstr, Bool.or_eq_true] at hl hm
      rcases hl with hl | hl
      · exact hwf.loop hl ρ (isModel_sub (fun c hc =>
          List.mem_append_right _ (foldr_addVar_cl vs th c hc)) hm)
      · exact hasLoop_noModel hwf2.nn hwf2.heads hl ρ hm
    · simp only [Theory.addCstr] at hcl
      rcases List.mem_append.mp hcl with h | h
      · exact (hprops cl h).1
      · exact hok1 cl h

end Unit.Proof
