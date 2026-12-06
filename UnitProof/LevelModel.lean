module

public import UnitProof.Level

/-!
# Models of level theories, and the cap of the level solver

UnitProof/LevelModel.lean -- the forward reasoning of the level solver stops
with `none` ("a loop") when an offset passes a cap. This file proves that
this never happens when the clauses have a model in the natural numbers. So:

* the side condition of `Unit.Proof.leq_sound` (the cap is not passed) holds
  whenever the theory has a model; and
* when `hasLoop` reports a loop, the theory has no model in ℕ: its
  constraints are contradictory, and the context *collapses*.

The proof compresses a model: every gap between consecutive values larger
than the largest gain `G` of a clause is shortened to `G`. The compressed
assignment is still a model, and its values are at most `(n + 1) * G` for `n`
variables, which keeps every derived offset below the cap.

## Main results

* `Unit.Proof.compress_sat`: compression preserves the clauses.
* `Unit.Proof.leastModel_ne_none`: with a model, `leastModel` never answers
  `none`.
* `Unit.Proof.hasLoop_noModel`: if `hasLoop th`, the clauses of `th` have no
  model.
-/

@[expose] public section

namespace Unit.Proof

/-! ## Models in ℕ -/

/-- the value of a variable under `ρ` (`"0"` is 0) -/
def base (ρ : String → Nat) (x : String) : Nat := if x = "0" then 0 else ρ x

/-- the value of an atom `x+k` under `ρ` -/
def ev (ρ : String → Nat) (a : Atom) : Int := (base ρ a.1 : Int) + a.2

/-- `ρ` satisfies the clause: some atom of the body is at least the head -/
def Sat (ρ : String → Nat) (c : Clause) : Prop := ∃ a ∈ c.1, ev ρ c.2 ≤ ev ρ a

/-- `ρ` satisfies every clause -/
def IsModel (ρ : String → Nat) (cs : List Clause) : Prop := ∀ c ∈ cs, Sat ρ c

/-- Below `B` under a model is a closed predicate. -/
theorem closed_model {ρ : String → Nat} {cs : List Clause} (hm : IsModel ρ cs) (B : Int) :
    Closed cs (fun a => ev ρ a ≤ B) where
  mono _ _ _ _ h hv := by simp only [ev] at hv ⊢; omega
  step c hc k0 _ hb := by
    obtain ⟨a, ha, hle⟩ := hm c hc
    have := hb a ha
    simp only [ev] at hle this ⊢; omega

/-! ## Compression -/

/-- the number of `j < t` satisfying `P` -/
def countBelow (P : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t + 1 => countBelow P t + (if P t then 1 else 0)

/-- within `G` above some value of `D` -/
def nearD (D : List Nat) (G : Nat) (j : Nat) : Bool := D.any fun d => decide (d ≤ j ∧ j < d + G)

/-- the compression of the values `D` with gaps at most `G` -/
def comp (D : List Nat) (G : Nat) (t : Nat) : Nat := countBelow (nearD D G) t

theorem countBelow_mono (P : Nat → Bool) {u w : Nat} (h : u ≤ w) :
    countBelow P u ≤ countBelow P w ∧ countBelow P w ≤ countBelow P u + (w - u) := by
  induction w with
  | zero => have : u = 0 := by omega
            subst this; simp
  | succ w ih =>
    rcases Nat.lt_or_ge w u with h' | h'
    · have : u = w + 1 := by omega
      subst this; simp
    · have := ih h'
      simp only [countBelow]; split <;> omega

theorem countBelow_ge (P : Nat → Bool) {u : Nat} (G : Nat)
    (hP : ∀ j, u ≤ j → j < u + G → P j = true) :
    ∀ w, u ≤ w → countBelow P u + min (w - u) G ≤ countBelow P w
  | 0, h => by have : u = 0 := by omega
               subst this; simp
  | w + 1, h => by
    rcases Nat.lt_or_ge w u with h' | h'
    · have : u = w + 1 := by omega
      subst this; simp
    · have ih := countBelow_ge P G hP w h'
      simp only [countBelow]
      by_cases hw : w < u + G
      · rw [hP w h' hw]; simp; omega
      · split <;> omega

theorem countBelow_or (P Q : Nat → Bool) :
    ∀ t, countBelow (fun j => P j || Q j) t ≤ countBelow P t + countBelow Q t
  | 0 => by simp [countBelow]
  | t + 1 => by
    have := countBelow_or P Q t
    simp only [countBelow]
    by_cases hP : P t = true <;> by_cases hQ : Q t = true <;> simp [hP, hQ] <;> omega

theorem countBelow_interval (d G : Nat) :
    ∀ t, countBelow (fun j => decide (d ≤ j ∧ j < d + G)) t = min (t - d) G
  | 0 => by simp [countBelow]
  | t + 1 => by
    have := countBelow_interval d G t
    simp only [countBelow, this]
    by_cases h1 : d ≤ t <;> by_cases h2 : t < d + G <;> simp [h1, h2] <;> omega

theorem comp_le (G : Nat) : ∀ (D : List Nat) (t : Nat), comp D G t ≤ D.length * G
  | [], t => by
    have : ∀ t, countBelow (nearD [] G) t = 0 := by
      intro t; induction t with
      | zero => rfl
      | succ t ih => simp [countBelow, ih, nearD]
    simp [comp, this]
  | d :: D, t => by
    have h1 := countBelow_or (fun j => decide (d ≤ j ∧ j < d + G)) (nearD D G) t
    have h2 := countBelow_interval d G t
    have h3 := comp_le G D t
    have : nearD (d :: D) G = fun j => decide (d ≤ j ∧ j < d + G) || nearD D G j := by
      funext j; simp [nearD]
    simp only [comp, List.length_cons] at h3 ⊢
    rw [this]
    have : (D.length + 1) * G = D.length * G + G := Nat.succ_mul _ _
    omega

theorem comp_zero (D : List Nat) (G : Nat) : comp D G 0 = 0 := rfl

/-- The compressed assignment satisfies a clause that `ρ` satisfies, if its
gain is at most `G` and the value of its head is in `D`. -/
theorem compress_sat {ρ : String → Nat} {D : List Nat} {G : Nat}
    {c : Clause} (hG : ∀ a ∈ c.1, c.2.2 - a.2 ≤ G) (hD : base ρ c.2.1 ∈ D)
    (hs : Sat ρ c) : Sat (fun x => comp D G (ρ x)) c := by
  obtain ⟨a, ha, hle⟩ := hs
  refine ⟨a, ha, ?_⟩
  have hbase : ∀ x, base (fun x => comp D G (ρ x)) x = comp D G (base ρ x) := by
    intro x; unfold base; split <;> rfl
  simp only [ev, hbase] at hle ⊢
  have hga := hG a ha
  generalize hu : base ρ c.2.1 = u at hle hD
  generalize hw : base ρ a.1 = w at hle
  rcases Nat.le_total u w with h | h
  · have := countBelow_ge (nearD D G) G (u := u)
      (fun j hj1 hj2 => by
        simp only [nearD, List.any_eq_true, decide_eq_true_eq]; exact ⟨u, hD, hj1, hj2⟩) w h
    simp only [comp] at this ⊢
    omega
  · have := (countBelow_mono (nearD D G) h).2
    simp only [comp] at this ⊢
    omega

/-! ## The gain of a clause -/

theorem foldl_max_ge (g : α → Int) :
    ∀ (l : List α) (a : Int), a ≤ List.foldl (fun acc p => max acc (g p)) a l ∧
      ∀ b ∈ l, g b ≤ List.foldl (fun acc p => max acc (g p)) a l
  | [], a => by simp
  | b :: l, a => by
    have ih := foldl_max_ge g l (max a (g b))
    simp only [List.foldl_cons]
    refine ⟨Int.le_trans (Int.le_max_left _ _) ih.1, fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact Int.le_trans (Int.le_max_right _ _) ih.1
    · exact ih.2 c hc

theorem foldl_min_le' (l : List Int) (a : Int) : List.foldl min a l ≤ a ∧ ∀ b ∈ l, List.foldl min a l ≤ b := by
  have := foldl_min_le (fun x : Int => x) l a
  simpa using this

/-- `maxGain` as a fold of a function of the clauses -/
theorem maxGain_eq (cs : List Clause) : Theory.maxGain cs =
    cs.foldl (fun acc (p : Clause) => max acc (p.2.2 - (p.1.map (·.2)).foldl min p.1.head!.2)) 1 := by
  unfold Theory.maxGain; congr 1

/-- The gain of each clause and atom is at most `maxGain`, which is at least 1. -/
theorem maxGain_ge (cs : List Clause) :
    1 ≤ Theory.maxGain cs ∧ ∀ c ∈ cs, ∀ a ∈ c.1, c.2.2 - a.2 ≤ Theory.maxGain cs := by
  rw [maxGain_eq]
  have h := foldl_max_ge (fun (c : Clause) =>
    c.2.2 - (c.1.map (·.2)).foldl min c.1.head!.2) cs 1
  refine ⟨h.1, fun c hc a ha => ?_⟩
  have h2 := h.2 c hc
  have hmin := (foldl_min_le' (c.1.map (·.2)) c.1.head!.2).2 a.2 (List.mem_map_of_mem ha)
  omega

/-! ## The cap is never passed when there is a model -/

theorem lookup_mem : ∀ (f : Theory.Model) (x : String) (v : Int), f.lookup x = some v → (x, v) ∈ f
  | [], _, _, h => by simp [List.lookup] at h
  | (y, w) :: f, x, v, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i hxy
      cases h
      have : x = y := by simpa using hxy
      subst this; simp
    · exact List.mem_cons_of_mem _ (lookup_mem f x v h)

/-- the go of `leastModel` never answers `none` when every atom satisfying a
closed predicate is at most the cap -/
theorem go_ne_none {R : Atom → Prop} {cs : List Clause} (hR : Closed cs R)
    (hnn : ∀ c ∈ cs, AtomsNN c.1) {cap : Int} (hcap : ∀ p, R p → p.2 ≤ cap) :
    ∀ (fuel : Nat) {f : Theory.Model}, InvR R f →
      Theory.leastModel.go cs cap raise fuel f ≠ none
  | 0, f, _ => by simp [Theory.leastModel.go]
  | fuel + 1, f, hf => by
    simp only [Theory.leastModel.go]
    split
    · simp
    · split
      · rename_i _ hany
        obtain ⟨p, hp, hgt⟩ := List.any_eq_true.mp hany
        have := hcap p (newR hR hnn hf p hp)
        simp at hgt; omega
      · exact go_ne_none hR hnn hcap fuel (invR_foldl _ hf (newR hR hnn hf))

/-- **The cap is safe.** If the clauses of `th` have a model in ℕ, the
forward reasoning from any start `f0` with offsets of at least 0 never
answers `none`. (The heads of the clauses must be `"0"` or variables of the
theory.) -/
theorem leastModel_ne_none {th : Theory} (f0 : Theory.Model) {ρ : String → Nat}
    (hm : IsModel ρ th.cl) (hnn : ∀ c ∈ th.cl, AtomsNN c.1)
    (hheads : ∀ c ∈ th.cl, c.2.1 = "0" ∨ c.2.1 ∈ th.vars) :
    Theory.leastModel th f0 ≠ none := by
  unfold Theory.leastModel
  simp only
  -- the variables, the largest offset, the gain
  generalize hvs : (th.vars ++ f0.map (·.1)).eraseDups = vs
  generalize hmx : (List.foldl max 0 (List.map (fun x => x.snd) f0 ++
      List.flatMap (fun x => match x with | (b, _) => List.map (fun x => x.snd) b) th.cl)) = mx
  have hG := maxGain_ge th.cl
  generalize hGd : Theory.maxGain th.cl = G at hG
  -- the compressed model
  let D : List Nat := 0 :: vs.map (base ρ)
  let ρ' : String → Nat := fun x => comp D G.toNat (ρ x)
  have hm' : IsModel ρ' th.cl := by
    intro c hc
    refine compress_sat (fun a ha => by have := hG.2 c hc a ha; omega) ?_ (hm c hc)
    rcases hheads c hc with h | h
    · simp [base, h, D]
    · refine List.mem_cons_of_mem _ (List.mem_map_of_mem ?_)
      rw [← hvs]; exact List.mem_eraseDups.mpr (List.mem_append_left _ h)
  have hbase : ∀ x, base ρ' x ≤ D.length * G.toNat := by
    intro x; unfold base; split
    · exact Nat.zero_le _
    · exact comp_le _ _ _
  have hD : D.length = vs.length + 1 := by simp [D]
  let B : Int := (vs.length + 1 : Int) * G + mx
  have hBnn : (D.length * G.toNat : Int) = (vs.length + 1 : Int) * G := by
    rw [hD]; push_cast; rw [Int.toNat_of_nonneg (by omega)]
  have hmx0 : ∀ v ∈ f0.map (·.2), v ≤ mx := by
    intro v hv; rw [← hmx]
    exact (foldl_max_ge (fun x : Int => x) _ 0).2 v (List.mem_append_left _ hv)
  refine go_ne_none (R := fun a => ev ρ' a ≤ B) (closed_model hm' B) hnn
    (fun p hp => ?_) _ ?_
  · simp only [ev] at hp; omega
  · intro x hx
    simp only [ev]
    have h1 := hbase x
    obtain ⟨v, hv⟩ : ∃ v, f0.lookup x = some v := by
      unfold Theory.val at hx
      cases h : f0.lookup x with
      | none => simp [h] at hx
      | some v => exact ⟨v, rfl⟩
    have hval : Theory.val f0 x = v := by simp [Theory.val, hv]
    have hvm := hmx0 v (List.mem_map.mpr ⟨(x, v), lookup_mem f0 x v hv, rfl⟩)
    rw [hval]
    have : ((base ρ' x : Nat) : Int) ≤ (vs.length + 1 : Int) * G := by
      rw [← hBnn]; exact_mod_cast h1
    simp only [B]; omega

/-- **A reported loop means no model.** If `hasLoop th`, the clauses of `th`
have no model in ℕ. -/
theorem hasLoop_noModel {th : Theory} (hnn : ∀ c ∈ th.cl, AtomsNN c.1)
    (hheads : ∀ c ∈ th.cl, c.2.1 = "0" ∨ c.2.1 ∈ th.vars) (h : th.hasLoop = true) :
    ∀ ρ, ¬ IsModel ρ th.cl := by
  intro ρ hm
  unfold Theory.hasLoop at h
  simp only [Option.isNone_iff_eq_none] at h
  exact leastModel_ne_none _ hm hnn hheads h

end Unit.Proof
