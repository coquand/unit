module

public import UnitKernel

/-!
# Equality of kernel syntax

UnitProof/Replay/Eq.lean -- a Boolean equality on terms, with its soundness.
The nested inductive `Tm` has no derived `DecidableEq`; the replayer only
needs that a positive answer means equal terms.

## Main definitions

* `Unit.Kernel.Tm.eqb`, `Unit.Kernel.Tm.eqbs`: Boolean equality of terms and
  of lists of terms.
* `Unit.Kernel.Tm.eqb_sound`, `Unit.Kernel.Tm.eqbs_sound`: a positive answer
  means equal terms.
-/

@[expose] public section

namespace Unit.Kernel

set_option linter.unusedSimpArgs false

mutual
/-- Boolean equality of `Tm` (sound: see `Tm.eqb_sound`) -/
def Tm.eqb : Tm → Tm → Bool
  | .ref x0 x1, .ref y0 y1 => x0 == y0 && (Step.eqbs x1 y1)
  | .U x0, .U y0 => x0 == y0
  | .pi x0 x1, .pi y0 y1 => Tm.eqb x0 y0 && (Tm.eqb x1 y1)
  | .lam x0, .lam y0 => Tm.eqb x0 y0
  | .app x0 x1, .app y0 y1 => Tm.eqb x0 y0 && (Tm.eqb x1 y1)
  | .sig x0 x1, .sig y0 y1 => Tm.eqb x0 y0 && (Tm.eqb x1 y1)
  | .pair x0 x1, .pair y0 y1 => Tm.eqb x0 y0 && (Tm.eqb x1 y1)
  | .fst x0, .fst y0 => Tm.eqb x0 y0
  | .snd x0, .snd y0 => Tm.eqb x0 y0
  | .id x0 x1 x2, .id y0 y1 y2 => Tm.eqb x0 y0 && (Tm.eqb x1 y1 && (Tm.eqb x2 y2))
  | .refl x0, .refl y0 => Tm.eqb x0 y0
  | .J x0 x1 x2 x3 x4 x5, .J y0 y1 y2 y3 y4 y5 => Tm.eqb x0 y0 && (Tm.eqb x1 y1 && (Tm.eqb x2 y2 && (Tm.eqb x3 y3 && (Tm.eqb x4 y4 && (Tm.eqb x5 y5)))))
  | .lpi x0, .lpi y0 => Tm.eqb x0 y0
  | .llam x0, .llam y0 => Tm.eqb x0 y0
  | .lapp x0 x1, .lapp y0 y1 => Tm.eqb x0 y0 && (x1 == y1)
  | .cpi x0 x1, .cpi y0 y1 => x0 == y0 && (Tm.eqb x1 y1)
  | .letE x0 x1 x2, .letE y0 y1 y2 => Tm.eqb x0 y0 && (Tm.eqb x1 y1 && (Tm.eqb x2 y2))
  | .con x0 x1, .con y0 y1 => x0 == y0 && (Tm.eqbs x1 y1)
  | .split x0, .split y0 => Br.eqbs x0 y0
  | .recT x0 x1, .recT y0 y1 => Tm.eqb x0 y0 && (Fix.eqbs x1 y1)
  | .new x0 x1, .new y0 y1 => Tm.eqb x0 y0 && (Tm.eqbs x1 y1)
  | .proj x0 x1, .proj y0 y1 => Tm.eqb x0 y0 && (x1 == y1)
  | _, _ => false
/-- Boolean equality of lists of `Tm` -/
def Tm.eqbs : List Tm → List Tm → Bool
  | [], [] => true
  | a :: as, b :: bs => Tm.eqb a b && Tm.eqbs as bs
  | _, _ => false
/-- Boolean equality of `Arg` (sound: see `Arg.eqb_sound`) -/
def Arg.eqb : Arg → Arg → Bool
  | .tm x0, .tm y0 => Tm.eqb x0 y0
  | .lv x0, .lv y0 => x0 == y0
  | _, _ => false
/-- Boolean equality of lists of `Arg` -/
def Arg.eqbs : List Arg → List Arg → Bool
  | [], [] => true
  | a :: as, b :: bs => Arg.eqb a b && Arg.eqbs as bs
  | _, _ => false
/-- Boolean equality of `Step` (sound: see `Step.eqb_sound`) -/
def Step.eqb : Step → Step → Bool
  | .mk x0 x1, .mk y0 y1 => Arg.eqbs x0 y0 && (x1 == y1)
/-- Boolean equality of lists of `Step` -/
def Step.eqbs : List Step → List Step → Bool
  | [], [] => true
  | a :: as, b :: bs => Step.eqb a b && Step.eqbs as bs
  | _, _ => false
/-- Boolean equality of `Fix` (sound: see `Fix.eqb_sound`) -/
def Fix.eqb : Fix → Fix → Bool
  | .mk x0 x1, .mk y0 y1 => x0 == y0 && (Tm.eqb x1 y1)
/-- Boolean equality of lists of `Fix` -/
def Fix.eqbs : List Fix → List Fix → Bool
  | [], [] => true
  | a :: as, b :: bs => Fix.eqb a b && Fix.eqbs as bs
  | _, _ => false
/-- Boolean equality of `Br` (sound: see `Br.eqb_sound`) -/
def Br.eqb : Br → Br → Bool
  | .mk x0 x1, .mk y0 y1 => x0 == y0 && (Tm.eqb x1 y1)
/-- Boolean equality of lists of `Br` -/
def Br.eqbs : List Br → List Br → Bool
  | [], [] => true
  | a :: as, b :: bs => Br.eqb a b && Br.eqbs as bs
  | _, _ => false
end

mutual
theorem Tm.eqb_sound : (a b : Tm) → Tm.eqb a b = true → a = b
  | .ref x0 x1, b, h => by
    cases b <;> simp only [Tm.eqb, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true, reduceCtorEq] at h
    rename_i y0 y1
    obtain ⟨h0, h1⟩ := h
    subst h0
    have eh1 := Step.eqbs_sound _ _ h1; subst eh1
    rfl
  | .U x0, b, h => by
    cases b <;> simp only [Tm.eqb, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true, reduceCtorEq] at h
    rename_i y0
    subst h
    rfl
  | .pi x0 x1, b, h => by
    cases b <;> simp only [Tm.eqb, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true, reduceCtorEq] at h
    rename_i y0 y1
    obtain ⟨h0, h1⟩ := h
    have eh0 := Tm.eqb_sound _ _ h0; subst eh0
    have eh1 := Tm.eqb_sound _ _ h1; subst eh1
    rfl
  | .lam x0, b, h => by
    cases b <;> simp only [Tm.eqb, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true, reduceCtorEq] at h
    rename_i y0
    have eh := Tm.eqb_sound _ _ h; subst eh
    rfl
  | .app x0 x1, b, h => by
    cases b <;> simp only [Tm.eqb, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true, reduceCtorEq] at h
    rename_i y0 y1
    obtain ⟨h0, h1⟩ := h
    have eh0 := Tm.eqb_sound _ _ h0; subst eh0
    have eh1 := Tm.eqb_sound _ _ h1; subst eh1
    rfl
  | .sig x0 x1, b, h => by
    cases b <;> simp only [Tm.eqb, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true, reduceCtorEq] at h
    rename_i y0 y1
    obtain ⟨h0, h1⟩ := h
    have eh0 := Tm.eqb_sound _ _ h0; subst eh0
    have eh1 := Tm.eqb_sound _ _ h1; subst eh1
    rfl
  | .pair x0 x1, b, h => by
    cases b <;> simp only [Tm.eqb, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true, reduceCtorEq] at h
    rename_i y0 y1
    obtain ⟨h0, h1⟩ := h
    have eh0 := Tm.eqb_sound _ _ h0; subst eh0
    have eh1 := Tm.eqb_sound _ _ h1; subst eh1
    rfl
  | .fst x0, b, h => by
    cases b <;> simp only [Tm.eqb, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true, reduceCtorEq] at h
    rename_i y0
    have eh := Tm.eqb_sound _ _ h; subst eh
    rfl
  | .snd x0, b, h => by
    cases b <;> simp only [Tm.eqb, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true, reduceCtorEq] at h
    rename_i y0
    have eh := Tm.eqb_sound _ _ h; subst eh
    rfl
  | .id x0 x1 x2, b, h => by
    cases b <;> simp only [Tm.eqb, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true, reduceCtorEq] at h
    rename_i y0 y1 y2
    obtain ⟨h0, h1, h2⟩ := h
    have eh0 := Tm.eqb_sound _ _ h0; subst eh0
    have eh1 := Tm.eqb_sound _ _ h1; subst eh1
    have eh2 := Tm.eqb_sound _ _ h2; subst eh2
    rfl
  | .refl x0, b, h => by
    cases b <;> simp only [Tm.eqb, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true, reduceCtorEq] at h
    rename_i y0
    have eh := Tm.eqb_sound _ _ h; subst eh
    rfl
  | .J x0 x1 x2 x3 x4 x5, b, h => by
    cases b <;> simp only [Tm.eqb, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true, reduceCtorEq] at h
    rename_i y0 y1 y2 y3 y4 y5
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
    have eh0 := Tm.eqb_sound _ _ h0; subst eh0
    have eh1 := Tm.eqb_sound _ _ h1; subst eh1
    have eh2 := Tm.eqb_sound _ _ h2; subst eh2
    have eh3 := Tm.eqb_sound _ _ h3; subst eh3
    have eh4 := Tm.eqb_sound _ _ h4; subst eh4
    have eh5 := Tm.eqb_sound _ _ h5; subst eh5
    rfl
  | .lpi x0, b, h => by
    cases b <;> simp only [Tm.eqb, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true, reduceCtorEq] at h
    rename_i y0
    have eh := Tm.eqb_sound _ _ h; subst eh
    rfl
  | .llam x0, b, h => by
    cases b <;> simp only [Tm.eqb, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true, reduceCtorEq] at h
    rename_i y0
    have eh := Tm.eqb_sound _ _ h; subst eh
    rfl
  | .lapp x0 x1, b, h => by
    cases b <;> simp only [Tm.eqb, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true, reduceCtorEq] at h
    rename_i y0 y1
    obtain ⟨h0, h1⟩ := h
    have eh0 := Tm.eqb_sound _ _ h0; subst eh0
    subst h1
    rfl
  | .cpi x0 x1, b, h => by
    cases b <;> simp only [Tm.eqb, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true, reduceCtorEq] at h
    rename_i y0 y1
    obtain ⟨h0, h1⟩ := h
    subst h0
    have eh1 := Tm.eqb_sound _ _ h1; subst eh1
    rfl
  | .letE x0 x1 x2, b, h => by
    cases b <;> simp only [Tm.eqb, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true, reduceCtorEq] at h
    rename_i y0 y1 y2
    obtain ⟨h0, h1, h2⟩ := h
    have eh0 := Tm.eqb_sound _ _ h0; subst eh0
    have eh1 := Tm.eqb_sound _ _ h1; subst eh1
    have eh2 := Tm.eqb_sound _ _ h2; subst eh2
    rfl
  | .con x0 x1, b, h => by
    cases b <;> simp only [Tm.eqb, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true, reduceCtorEq] at h
    rename_i y0 y1
    obtain ⟨h0, h1⟩ := h
    subst h0
    have eh1 := Tm.eqbs_sound _ _ h1; subst eh1
    rfl
  | .split x0, b, h => by
    cases b <;> simp only [Tm.eqb, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true, reduceCtorEq] at h
    rename_i y0
    have eh := Br.eqbs_sound _ _ h; subst eh
    rfl
  | .recT x0 x1, b, h => by
    cases b <;> simp only [Tm.eqb, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true, reduceCtorEq] at h
    rename_i y0 y1
    obtain ⟨h0, h1⟩ := h
    have eh0 := Tm.eqb_sound _ _ h0; subst eh0
    have eh1 := Fix.eqbs_sound _ _ h1; subst eh1
    rfl
  | .new x0 x1, b, h => by
    cases b <;> simp only [Tm.eqb, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true, reduceCtorEq] at h
    rename_i y0 y1
    obtain ⟨h0, h1⟩ := h
    have eh0 := Tm.eqb_sound _ _ h0; subst eh0
    have eh1 := Tm.eqbs_sound _ _ h1; subst eh1
    rfl
  | .proj x0 x1, b, h => by
    cases b <;> simp only [Tm.eqb, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true, reduceCtorEq] at h
    rename_i y0 y1
    obtain ⟨h0, h1⟩ := h
    have eh0 := Tm.eqb_sound _ _ h0; subst eh0
    subst h1
    rfl
theorem Tm.eqbs_sound : (a b : List Tm) → Tm.eqbs a b = true → a = b
  | [], b, h => by cases b <;> simp only [Tm.eqbs, Bool.false_eq_true, reduceCtorEq] at h ⊢
  | x :: xs, b, h => by
    cases b <;> simp only [Tm.eqbs, Bool.and_eq_true, Bool.false_eq_true, reduceCtorEq] at h
    rename_i y ys
    obtain ⟨h1, h2⟩ := h
    have e1 := Tm.eqb_sound _ _ h1; subst e1
    have e2 := Tm.eqbs_sound _ _ h2; subst e2
    rfl
theorem Arg.eqb_sound : (a b : Arg) → Arg.eqb a b = true → a = b
  | .tm x0, b, h => by
    cases b <;> simp only [Arg.eqb, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true, reduceCtorEq] at h
    rename_i y0
    have eh := Tm.eqb_sound _ _ h; subst eh
    rfl
  | .lv x0, b, h => by
    cases b <;> simp only [Arg.eqb, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true, reduceCtorEq] at h
    rename_i y0
    subst h
    rfl
theorem Arg.eqbs_sound : (a b : List Arg) → Arg.eqbs a b = true → a = b
  | [], b, h => by cases b <;> simp only [Arg.eqbs, Bool.false_eq_true, reduceCtorEq] at h ⊢
  | x :: xs, b, h => by
    cases b <;> simp only [Arg.eqbs, Bool.and_eq_true, Bool.false_eq_true, reduceCtorEq] at h
    rename_i y ys
    obtain ⟨h1, h2⟩ := h
    have e1 := Arg.eqb_sound _ _ h1; subst e1
    have e2 := Arg.eqbs_sound _ _ h2; subst e2
    rfl
theorem Step.eqb_sound : (a b : Step) → Step.eqb a b = true → a = b
  | .mk x0 x1, b, h => by
    cases b <;> simp only [Step.eqb, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true, reduceCtorEq] at h
    rename_i y0 y1
    obtain ⟨h0, h1⟩ := h
    have eh0 := Arg.eqbs_sound _ _ h0; subst eh0
    subst h1
    rfl
theorem Step.eqbs_sound : (a b : List Step) → Step.eqbs a b = true → a = b
  | [], b, h => by cases b <;> simp only [Step.eqbs, Bool.false_eq_true, reduceCtorEq] at h ⊢
  | x :: xs, b, h => by
    cases b <;> simp only [Step.eqbs, Bool.and_eq_true, Bool.false_eq_true, reduceCtorEq] at h
    rename_i y ys
    obtain ⟨h1, h2⟩ := h
    have e1 := Step.eqb_sound _ _ h1; subst e1
    have e2 := Step.eqbs_sound _ _ h2; subst e2
    rfl
theorem Fix.eqb_sound : (a b : Fix) → Fix.eqb a b = true → a = b
  | .mk x0 x1, b, h => by
    cases b <;> simp only [Fix.eqb, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true, reduceCtorEq] at h
    rename_i y0 y1
    obtain ⟨h0, h1⟩ := h
    subst h0
    have eh1 := Tm.eqb_sound _ _ h1; subst eh1
    rfl
theorem Fix.eqbs_sound : (a b : List Fix) → Fix.eqbs a b = true → a = b
  | [], b, h => by cases b <;> simp only [Fix.eqbs, Bool.false_eq_true, reduceCtorEq] at h ⊢
  | x :: xs, b, h => by
    cases b <;> simp only [Fix.eqbs, Bool.and_eq_true, Bool.false_eq_true, reduceCtorEq] at h
    rename_i y ys
    obtain ⟨h1, h2⟩ := h
    have e1 := Fix.eqb_sound _ _ h1; subst e1
    have e2 := Fix.eqbs_sound _ _ h2; subst e2
    rfl
theorem Br.eqb_sound : (a b : Br) → Br.eqb a b = true → a = b
  | .mk x0 x1, b, h => by
    cases b <;> simp only [Br.eqb, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true, reduceCtorEq] at h
    rename_i y0 y1
    obtain ⟨h0, h1⟩ := h
    subst h0
    have eh1 := Tm.eqb_sound _ _ h1; subst eh1
    rfl
theorem Br.eqbs_sound : (a b : List Br) → Br.eqbs a b = true → a = b
  | [], b, h => by cases b <;> simp only [Br.eqbs, Bool.false_eq_true, reduceCtorEq] at h ⊢
  | x :: xs, b, h => by
    cases b <;> simp only [Br.eqbs, Bool.and_eq_true, Bool.false_eq_true, reduceCtorEq] at h
    rename_i y ys
    obtain ⟨h1, h2⟩ := h
    have e1 := Br.eqb_sound _ _ h1; subst e1
    have e2 := Br.eqbs_sound _ _ h2; subst e2
    rfl
end

end Unit.Kernel
