module

public import Unit.Level
public import UnitKernel.Rules

/-!
# Soundness of the level solver

UnitProof/Level.lean -- the level solver of the checker (`Unit/Level.lean`)
decides inequalities between levels by forward reasoning on Horn clauses.
This file proves that what it derives is derivable in the kernel
(`Unit.Kernel.LvLe`).

A level of the checker is a join of atoms `x+k`; its interpretation in the
kernel is given by an interpretation `η` of the level variables (the
variable `"0"` is zero). A clause `body -> y+l` of the solver is *sound* in a
kernel context `Γ` when `y+l <= ⋁ body` is derivable there.

## Main results

* `Unit.Proof.leastModel_inv`: every atom of the least model computed from
  the atoms of `m` is below `m`.
* `Unit.Proof.leq_sound`: if every clause of the theory is sound, and the
  theory has no loop and the forward reasoning stays below its cap, then
  `leq th l m = true` implies `l <= m` in the kernel.
-/

@[expose] public section

namespace Unit.Proof

open Unit.Kernel (LvLe Ctx)

/-- kernel levels -/
abbrev KL := Unit.Kernel.Lvl

/-! ## Interpretation of atoms and joins -/

/-- `n` successors -/
def sucN : Nat → KL → KL
  | 0, l => l
  | n + 1, l => .suc (sucN n l)

/-- the kernel level of an atom `x+k`, with `η` interpreting the variables
(`"0"` is zero) -/
def atomK (η : String → KL) (a : Atom) : KL :=
  sucN a.2.toNat (if a.1 = "0" then .zero else η a.1)

/-- the kernel level of a join of atoms -/
def joinK (η : String → KL) : List Atom → KL
  | [] => .zero
  | a :: as => .max (atomK η a) (joinK η as)

/-- the offsets of the atoms are not negative -/
def AtomsNN (as : List Atom) : Prop := ∀ a ∈ as, 0 ≤ a.2

/-- A clause is sound in `Γ`: its head is below the join of its body, its
body is not empty and its offsets are not negative. -/
def ClauseOK (Γ : Ctx) (η : String → KL) (c : Clause) : Prop :=
  LvLe Γ (atomK η c.2) (joinK η c.1) ∧ c.1 ≠ [] ∧ AtomsNN c.1 ∧ 0 ≤ c.2.2

/-- every clause of the theory is sound in `Γ` -/
def TheoryOK (Γ : Ctx) (η : String → KL) (th : Theory) : Prop :=
  ∀ c ∈ th.cl, ClauseOK Γ η c

/-- Every atom of the model `f` satisfies `R`. -/
def InvR (R : Atom → Prop) (f : Theory.Model) : Prop :=
  ∀ x, 0 ≤ Theory.val f x → R (x, Theory.val f x)

/-- A predicate on atoms closed under the clauses `cs`: downwards in the
offset, and under each clause shifted by any `k0 >= 0`. -/
structure Closed (cs : List Clause) (R : Atom → Prop) : Prop where
  /-- closed downwards in the offset -/
  mono : ∀ (x : String) (k v : Int), 0 ≤ k → k ≤ v → R (x, v) → R (x, k)
  /-- closed under the clauses, shifted -/
  step : ∀ c ∈ cs, ∀ k0 : Int, 0 ≤ k0 → (∀ a ∈ c.1, R (a.1, a.2 + k0)) → R (c.2.1, c.2.2 + k0)

/-- Every atom of the model `f` is below `J`. -/
abbrev Inv (Γ : Ctx) (η : String → KL) (J : KL) (f : Theory.Model) : Prop :=
  InvR (fun a => LvLe Γ (atomK η a) J) f

variable {Γ : Ctx} {η : String → KL}

/-! ## Lemmas on `LvLe` -/

theorem sucN_add (m n : Nat) (a : KL) : sucN (m + n) a = sucN m (sucN n a) := by
  induction m with
  | zero => simp [sucN]
  | succ m ih => rw [Nat.succ_add]; simp [sucN, ih]

theorem sucN_mono (n : Nat) {a b : KL} (h : LvLe Γ a b) : LvLe Γ (sucN n a) (sucN n b) := by
  induction n with
  | zero => exact h
  | succ n ih => exact .sucMono ih

theorem sucN_infl {k n : Nat} (a : KL) (h : k ≤ n) : LvLe Γ (sucN k a) (sucN n a) := by
  induction n with
  | zero => have : k = 0 := by omega
            subst this; exact .refl
  | succ n ih =>
    rcases Nat.lt_or_ge k (n + 1) with h' | h'
    · exact .trans (ih (by omega)) .sucInfl
    · have : k = n + 1 := by omega
      subst this; exact .refl

theorem sucN_max (n : Nat) (a b : KL) :
    LvLe Γ (sucN n (.max a b)) (.max (sucN n a) (sucN n b)) := by
  induction n with
  | zero => exact .refl
  | succ n ih => exact .trans (.sucMono ih) .sucMax

theorem atomK_mono {x : String} {k v : Int} (_hk : 0 ≤ k) (h : k ≤ v) :
    LvLe Γ (atomK η (x, k)) (atomK η (x, v)) :=
  sucN_infl _ (by simp only; omega)

theorem atomK_shift (x : String) {k j : Int} (hk : 0 ≤ k) (hj : 0 ≤ j) :
    atomK η (x, k + j) = sucN j.toNat (atomK η (x, k)) := by
  simp only [atomK]
  rw [← sucN_add]; congr 1; omega

theorem le_joinK {a : Atom} : ∀ {as : List Atom}, a ∈ as → LvLe Γ (atomK η a) (joinK η as)
  | b :: bs, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact .maxL
    · exact .trans (le_joinK h) .maxR

theorem joinK_le {J : KL} :
    ∀ {as : List Atom}, (∀ a ∈ as, LvLe Γ (atomK η a) J) → LvLe Γ (joinK η as) J
  | [], _ => .zero
  | a :: as, h => .maxLub (h a (by simp)) (joinK_le fun b hb => h b (by simp [hb]))

/-- the `n`-th successor of a join is below `J` if those of its atoms are -/
theorem sucN_joinK_le {J : KL} (n : Nat) (hz : LvLe Γ (sucN n .zero) J) :
    ∀ {as : List Atom}, (∀ a ∈ as, LvLe Γ (sucN n (atomK η a)) J) →
      LvLe Γ (sucN n (joinK η as)) J
  | [], _ => hz
  | a :: as, h =>
    .trans (sucN_max n _ _)
      (.maxLub (h a (by simp)) (sucN_joinK_le n hz fun b hb => h b (by simp [hb])))

/-! ## The model -/

theorem lookup_filter_ne {x k : String} (hx : x ≠ k) :
    ∀ f : Theory.Model, (f.filter (·.1 != k)).lookup x = f.lookup x
  | [] => rfl
  | q :: f => by
    by_cases hq : q.1 = k
    · rw [List.filter_cons_of_neg (by simp [hq]), lookup_filter_ne hx f]
      have : (x == q.1) = false := by simp [hq, hx]
      simp [List.lookup, this]
    · rw [List.filter_cons_of_pos (by simpa using hq)]
      simp only [List.lookup]
      split <;> simp_all [lookup_filter_ne hx f]

theorem val_raise (f : Theory.Model) (p : String × Int) (x : String) :
    Theory.val ((p.1, max p.2 (Theory.val f p.1)) :: f.filter (·.1 != p.1)) x =
      if x = p.1 then max p.2 (Theory.val f p.1) else Theory.val f x := by
  unfold Theory.val
  by_cases hx : x = p.1
  · subst hx; simp [List.lookup]
  · have hne : (x == p.1) = false := by simpa using hx
    simp only [List.lookup, hne, hx, ite_false, lookup_filter_ne hx]

/-- the raising of a model by an atom, as in `leastModel` -/
def raise (f : Theory.Model) (p : String × Int) : Theory.Model :=
  (p.1, max p.2 (Theory.val f p.1)) :: f.filter (·.1 != p.1)

theorem invR_raise {R : Atom → Prop} {f : Theory.Model} {p : String × Int}
    (hf : InvR R f) (hp : R p) : InvR R (raise f p) := by
  intro x hx
  unfold raise at hx ⊢
  rw [val_raise] at hx ⊢
  by_cases h : x = p.1
  · subst h
    simp only [ite_true] at hx ⊢
    rcases Int.le_total p.2 (Theory.val f p.1) with hm | hm
    · rw [Int.max_eq_right hm] at hx ⊢; exact hf _ hx
    · rw [Int.max_eq_left hm]; exact hp
  · simp only [h, ite_false] at hx ⊢; exact hf x hx

theorem foldl_min_le (g : α → Int) :
    ∀ (l : List α) (a : Int), List.foldl min a (l.map g) ≤ a ∧
      ∀ b ∈ l, List.foldl min a (l.map g) ≤ g b
  | [], a => by simp
  | b :: l, a => by
    have ih := foldl_min_le g l (min a (g b))
    simp only [List.map_cons, List.foldl_cons]
    refine ⟨Int.le_trans ih.1 (Int.min_le_left _ _), fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact Int.le_trans ih.1 (Int.min_le_right _ _)
    · exact ih.2 c hc

/-- the atoms derived in one round satisfy a closed predicate -/
theorem newR {R : Atom → Prop} {f : Theory.Model} {cs : List Clause} (hR : Closed cs R)
    (hnn : ∀ c ∈ cs, AtomsNN c.1) (hf : InvR R f) :
    ∀ p ∈ cs.filterMap (fun (c : Clause) =>
        let k0 := (c.1.map fun (x, k) => Theory.val f x - k).foldl min
          (Theory.val f c.1.head!.1 - c.1.head!.2)
        if k0 >= 0 then
          let n := c.2.2 + k0
          if n > Theory.val f c.2.1 then some (c.2.1, n) else none
        else none), R p := by
  intro p hp
  obtain ⟨⟨body, y, l⟩, hc, hpe⟩ := List.mem_filterMap.mp hp
  simp only at hpe
  split at hpe
  · rename_i hk0
    split at hpe
    · cases hpe
      refine hR.step _ hc _ (by omega) fun a ha => ?_
      have hmin := (foldl_min_le (fun (q : Atom) => Theory.val f q.1 - q.2) body
        (Theory.val f body.head!.1 - body.head!.2)).2 a ha
      have ha0 := hnn _ hc a ha
      exact hR.mono _ _ _ (by omega) (by omega) (hf a.1 (by omega))
    · cases hpe
  · cases hpe

theorem invR_foldl {R : Atom → Prop} :
    ∀ (new : List (String × Int)) {f : Theory.Model}, InvR R f → (∀ p ∈ new, R p) →
      InvR R (new.foldl raise f)
  | [], _, hf, _ => hf
  | p :: new, _, hf, hn =>
    invR_foldl new (invR_raise hf (hn p (by simp))) fun q hq => hn q (by simp [hq])

/-- the forward reasoning keeps every atom of the model in a closed predicate -/
theorem goR {R : Atom → Prop} {cs : List Clause} (hR : Closed cs R)
    (hnn : ∀ c ∈ cs, AtomsNN c.1) (cap : Int) :
    ∀ (fuel : Nat) {f g : Theory.Model}, InvR R f →
      Theory.leastModel.go cs cap raise fuel f = some g → InvR R g
  | 0, f, g, hf, h => by
    simp only [Theory.leastModel.go, Option.some.injEq] at h; exact h ▸ hf
  | fuel + 1, f, g, hf, h => by
    simp only [Theory.leastModel.go] at h
    split at h
    · simp only [Option.some.injEq] at h; exact h ▸ hf
    · split at h
      · cases h
      · exact goR hR hnn cap fuel (invR_foldl _ hf (newR hR hnn hf)) h

/-- Below `J` is a closed predicate, if the clauses are sound. -/
theorem closed_le {J : KL} {cs : List Clause} (hcs : ∀ c ∈ cs, ClauseOK Γ η c) :
    Closed cs (fun a => LvLe Γ (atomK η a) J) where
  mono _ _ _ hk h hv := .trans (atomK_mono hk h) hv
  step c hc k0 hk0 hb := by
    obtain ⟨hcl, hne, hnn, hl⟩ := hcs c hc
    have hb' : ∀ a ∈ c.1, LvLe Γ (sucN k0.toNat (atomK η a)) J := by
      intro a ha
      rw [← atomK_shift a.1 (hnn a ha) hk0]; exact hb a ha
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil c.1 hne
    have hz : LvLe Γ (sucN k0.toNat .zero) J := .trans (sucN_mono _ .zero) (hb' a ha)
    rw [atomK_shift c.2.1 hl hk0]
    exact .trans (sucN_mono _ hcl) (sucN_joinK_le _ hz hb')

/-! ## The starting model -/

theorem foldl_max_mem (g : α → Int) :
    ∀ (l : List α) (a : Int), List.foldl (fun acc p => max acc (g p)) a l = a ∨
      ∃ q ∈ l, List.foldl (fun acc p => max acc (g p)) a l = g q
  | [], a => .inl rfl
  | b :: l, a => by
    simp only [List.foldl_cons]
    rcases foldl_max_mem g l (max a (g b)) with h | ⟨q, hq, h⟩
    · rw [h]
      rcases Int.le_total a (g b) with hm | hm
      · exact .inr ⟨b, by simp, Int.max_eq_right hm⟩
      · exact .inl (Int.max_eq_left hm)
    · exact .inr ⟨q, by simp [hq], h⟩

theorem lookup_map_self (F : String → Int) :
    ∀ (ys : List String) (x : String),
      (ys.map fun y => (y, F y)).lookup x = if x ∈ ys then some (F x) else none
  | [], x => by simp
  | y :: ys, x => by
    simp only [List.map_cons, List.lookup, List.mem_cons]
    by_cases h : x = y
    · subst h; simp
    · have : (x == y) = false := by simpa using h
      simp only [this, lookup_map_self F ys x, h, false_or]

/-- The model of the atoms `as`: each variable at its largest offset. Every
atom of it is below the join of `as`. -/
theorem inv_fromAtoms (as : List Atom) :
    Inv Γ η (joinK η as)
      ((as.map (·.1)).eraseDups.map fun x =>
        (x, (as.filter (·.1 == x)).foldl (fun acc p => max acc p.2)
          (as.find? (·.1 == x)).get!.2)) := by
  intro x hx
  unfold Theory.val at hx ⊢
  rw [lookup_map_self] at hx ⊢
  split at hx
  · rename_i hmem
    simp only [hmem, ite_true, Option.getD_some] at hx ⊢
    have hxs : x ∈ as.map (·.1) := List.mem_eraseDups.mp hmem
    obtain ⟨p, hp, hpx⟩ := List.mem_map.mp hxs
    have hfind : (as.find? (·.1 == x)).isSome := by
      rw [List.find?_isSome]; exact ⟨p, hp, by simp [hpx]⟩
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hfind
    rw [hq, Option.get!_some]
    have hqmem := List.mem_of_find?_eq_some hq
    have hqx : q.1 = x := by simpa using List.find?_some hq
    rcases foldl_max_mem (fun (p : Atom) => p.2) (as.filter (·.1 == x)) q.2 with h | ⟨r, hr, h⟩
    · rw [h]
      have : (x, q.2) = q := by rw [← hqx]
      rw [this]; exact le_joinK hqmem
    · rw [h]
      have hrm := List.mem_filter.mp hr
      have hrx : r.1 = x := by simpa using hrm.2
      have : (x, r.2) = r := by rw [← hrx]
      rw [this]; exact le_joinK hrm.1
  · simp at hx

/-! ## Soundness of `leq` -/

/-- **Soundness of the level solver.** If the clauses of the theory are sound
in `Γ`, the theory has no loop, and the forward reasoning from the atoms of
`m` does not pass its cap, then `leq th l m = true` implies `l <= m` in the
kernel. -/
theorem leq_sound {th : Theory} {l m : Unit.Lvl} (hth : TheoryOK Γ η th)
    (hl : AtomsNN l.atoms) (hloop : th.loop = false)
    (hcap : ∀ f0, Theory.leastModel th f0 ≠ none) (h : th.leq l m = true) :
    LvLe Γ (joinK η l.atoms) (joinK η m.atoms) := by
  unfold Theory.leq at h
  simp only [hloop, Bool.false_eq_true, ite_false] at h
  split at h
  · rename_i heq; exact absurd heq (hcap _)
  · rename_i g hg
    have hg' := goR (closed_le hth) (fun c hc => (hth c hc).2.2.1) _ _
      (inv_fromAtoms m.atoms) hg
    refine joinK_le fun a ha => ?_
    have hall := List.all_eq_true.mp h a ha
    have hk := hl a ha
    have hv : a.2 ≤ Theory.val g a.1 := by simpa using hall
    exact .trans (atomK_mono hk hv) (hg' a.1 (by omega))

end Unit.Proof
