module

public import UnitProof.Replay.Eq

/-!
# Replaying level judgements

UnitProof/Replay/Level.lean -- the first part of the verified replayer of
certificates. A certificate is a derivation written by the (untrusted)
checker; replaying it either fails or returns a proof of the kernel
judgement, so the replayer is correct by construction.

Well-formedness of levels is decidable outright. Inequalities of levels
(`LvLe`) are replayed from a certificate that names the rule at each step.

## Main definitions

* `Unit.Kernel.decLvWF`, `Unit.Kernel.decCstrWF`: well-formedness is decidable.
* `Unit.Kernel.LeCert`, `Unit.Kernel.LeCert.replay`: certificates for `LvLe`.
* `Unit.Kernel.HoldsCert`, `Unit.Kernel.HoldsCert.replay`: certificates for
  `Holds` and `LvEq`.
-/

@[expose] public section

namespace Unit.Kernel

/-! ## Well-formed levels -/

/-- well-formedness of a level is decidable -/
def decLvWF (Γ : Ctx) : (l : Lvl) → Decidable (LvWF Γ l)
  | .var i =>
    match h : Γ.lookup i with
    | some .lvl => isTrue (.var h)
    | none => isFalse (fun hw => by cases hw; simp_all)
    | some (.hyp _) | some (.defn ..) | some (.cstr _) | some (.data ..) | some (.seg ..) =>
      isFalse (fun hw => by cases hw; simp_all)
  | .zero => isTrue .zero
  | .suc l =>
    match decLvWF Γ l with
    | isTrue h => isTrue (.suc h)
    | isFalse h => isFalse (fun hw => by cases hw; contradiction)
  | .max a b =>
    match decLvWF Γ a, decLvWF Γ b with
    | isTrue ha, isTrue hb => isTrue (.max ha hb)
    | isFalse ha, _ => isFalse (fun hw => by cases hw; contradiction)
    | _, isFalse hb => isFalse (fun hw => by cases hw; contradiction)

instance (Γ : Ctx) (l : Lvl) : Decidable (LvWF Γ l) := decLvWF Γ l

/-- well-formedness of a constraint is decidable -/
instance decCstrWF (Γ : Ctx) (c : Cstr) : Decidable (CstrWF Γ c) :=
  inferInstanceAs (Decidable (LvWF Γ c.l ∧ LvWF Γ c.m))

/-! ## Inequalities of levels -/

/-- A certificate for `LvLe Γ l m`: the rule at the root, with the middle
level of a transitivity step and the slot of a constraint. -/
inductive LeCert where
  /-- reflexivity -/
  | refl
  /-- transitivity through the level `b` -/
  | trans (b : Lvl) (c1 c2 : LeCert)
  /-- zero is least -/
  | zero
  /-- a join is above its left argument -/
  | maxL
  /-- a join is above its right argument -/
  | maxR
  /-- a join is the least upper bound -/
  | maxLub (c1 c2 : LeCert)
  /-- the successor is monotone -/
  | sucMono (c : LeCert)
  /-- the successor is inflationary -/
  | sucInfl
  /-- the successor preserves joins -/
  | sucMax
  /-- the constraint at slot `i` -/
  | hyp (i : Nat)
  deriving Repr, Inhabited

/-- replay a certificate for `LvLe Γ l m` -/
def LeCert.replay (Γ : Ctx) : LeCert → (l m : Lvl) → Option (PLift (LvLe Γ l m))
  | .refl, l, m => if h : l = m then some ⟨by subst h; exact .refl⟩ else none
  | .trans b c1 c2, l, m => do
    let ⟨h1⟩ ← c1.replay Γ l b
    let ⟨h2⟩ ← c2.replay Γ b m
    pure ⟨.trans h1 h2⟩
  | .zero, .zero, _ => some ⟨.zero⟩
  | .maxL, l, .max a _ => if h : l = a then some ⟨by subst h; exact .maxL⟩ else none
  | .maxR, l, .max _ b => if h : l = b then some ⟨by subst h; exact .maxR⟩ else none
  | .maxLub c1 c2, .max a b, m => do
    let ⟨h1⟩ ← c1.replay Γ a m
    let ⟨h2⟩ ← c2.replay Γ b m
    pure ⟨.maxLub h1 h2⟩
  | .sucMono c, .suc a, .suc b => do
    let ⟨h⟩ ← c.replay Γ a b
    pure ⟨.sucMono h⟩
  | .sucInfl, l, .suc a => if h : l = a then some ⟨by subst h; exact .sucInfl⟩ else none
  | .sucMax, .suc (.max a b), .max (.suc a') (.suc b') =>
    if h : a = a' ∧ b = b' then some ⟨by obtain ⟨rfl, rfl⟩ := h; exact .sucMax⟩ else none
  | .hyp i, l, m =>
    match hl : Γ.lookup i with
    | some (.cstr ⟨l', .le, m'⟩) =>
      if h : l = l' ∧ m = m' then some ⟨by obtain ⟨rfl, rfl⟩ := h; exact .hypLe hl⟩ else none
    | some (.cstr ⟨l', .lt, m'⟩) =>
      if h : l = .suc l' ∧ m = m' then some ⟨by obtain ⟨rfl, rfl⟩ := h; exact .hypLt hl⟩ else none
    | some (.cstr ⟨l', .eq, m'⟩) =>
      if h : l = l' ∧ m = m' then some ⟨by obtain ⟨rfl, rfl⟩ := h; exact .hypEqL hl⟩
      else if h : l = m' ∧ m = l' then some ⟨by obtain ⟨rfl, rfl⟩ := h; exact .hypEqR hl⟩
      else none
    | _ => none
  | _, _, _ => none

/-- A certificate for `Holds Γ c` or `LvEq Γ l m`: one inequality, or two
for an equation. -/
structure HoldsCert where
  /-- the inequality, or the first one of an equation -/
  le : LeCert
  /-- the second inequality of an equation -/
  ge : LeCert := .refl
  deriving Repr, Inhabited

/-- replay a certificate for `LvEq Γ l m` -/
def HoldsCert.replayEq (Γ : Ctx) (c : HoldsCert) (l m : Lvl) : Option (PLift (LvEq Γ l m)) := do
  let ⟨h1⟩ ← c.le.replay Γ l m
  let ⟨h2⟩ ← c.ge.replay Γ m l
  pure ⟨⟨h1, h2⟩⟩

/-- replay a certificate for `Holds Γ c` -/
def HoldsCert.replay (Γ : Ctx) (hc : HoldsCert) : (c : Cstr) → Option (PLift (Holds Γ c))
  | ⟨l, .le, m⟩ => hc.le.replay Γ l m
  | ⟨l, .lt, m⟩ => hc.le.replay Γ (.suc l) m
  | ⟨l, .eq, m⟩ => hc.replayEq Γ l m

/-- soundness of replay, stated as an implication -/
theorem LeCert.sound {Γ : Ctx} {c : LeCert} {l m : Lvl} {p : PLift (LvLe Γ l m)}
    (_ : c.replay Γ l m = some p) : LvLe Γ l m := p.down

/-- soundness of replay for constraints -/
theorem HoldsCert.sound {Γ : Ctx} {hc : HoldsCert} {c : Cstr} {p : PLift (Holds Γ c)}
    (_ : hc.replay Γ c = some p) : Holds Γ c := p.down

end Unit.Kernel
