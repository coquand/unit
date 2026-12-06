module

public import UnitProof.Kernel.Helpers

/-!
# Validity of contexts

UnitProof/Kernel/Validity.lean -- the context of every judgement is valid.

## Main results

* `Unit.Kernel.IsType.valid`, `Unit.Kernel.HasType.valid`,
  `Unit.Kernel.TyEq.valid`, `Unit.Kernel.DefEq.valid`,
  `Unit.Kernel.RefOK.valid`: the context of the judgement is valid.
-/

@[expose] public section

namespace Unit.Kernel

/-- every suffix of the context is valid -/
def AllValid (Γ : Ctx) : Prop := ∀ n, n ≤ Γ.length → ValidContext (Γ.drop n)

theorem AllValid.tail {e : Entry} {Γ : Ctx} (h : AllValid (e :: Γ)) : AllValid Γ :=
  fun n hn => by simpa using h (n + 1) (by simp; omega)

theorem AllValid.valid {Γ : Ctx} (h : AllValid Γ) : ValidContext Γ := by
  simpa using h 0 (by omega)

mutual
theorem ValidContext.allValid {Γ : Ctx} : ValidContext Γ → AllValid Γ
  | .nil => fun n hn => by simp at hn; subst hn; exact .nil
  | d@(.hyp h) => fun n hn => match n with
    | 0 => d
    | m + 1 => IsType.allValid h m (by simp at hn; omega)
  | d@(.defn h _) => fun n hn => match n with
    | 0 => d
    | m + 1 => IsType.allValid h m (by simp at hn; omega)
  | d@(.lvl h) => fun n hn => match n with
    | 0 => d
    | m + 1 => ValidContext.allValid h m (by simp at hn; omega)
  | d@(.cstr h _) => fun n hn => match n with
    | 0 => d
    | m + 1 => ValidContext.allValid h m (by simp at hn; omega)
  | d@(.data h _) => fun n hn => match n with
    | 0 => d
    | m + 1 => ValidContext.allValid h m (by simp at hn; omega)
  | @ValidContext.seg _ s _ (.mk h) hk => fun n hn => match n with
    | 0 => .seg (.mk h) hk
    | m + 1 => by
      have := ValidContext.allValid h (s.length + m) (by simp [Ctx.extend] at hn ⊢; omega)
      have e : List.drop (s.length + m) s.reverse = [] := by
        simp only [List.drop_eq_nil_iff, List.length_reverse]; omega
      simpa [Ctx.extend, List.drop_append, e] using this

theorem RefOK.allValid {Γ : Ctx} {i : Nat} {st : List Step} : RefOK Γ i st → AllValid Γ
  | .root h _ => ValidContext.allValid h
  | .step h .. => RefOK.allValid h

theorem IsType.allValid {Γ : Ctx} {A : Tm} : IsType Γ A → AllValid Γ
  | .univ h => HasType.allValid h
  | .collapse h .. => ValidContext.allValid h
  | .pi h _ => IsType.allValid h
  | .sig h _ => IsType.allValid h
  | .lpi h => AllValid.tail (IsType.allValid h)
  | .cpi _ h => AllValid.tail (IsType.allValid h)
  | .letE h _ => HasType.allValid h

theorem HasType.allValid {Γ : Ctx} {t A : Tm} : HasType Γ t A → AllValid Γ
  | .ref h .. => RefOK.allValid h
  | .univ h _ => ValidContext.allValid h
  | .collapse h .. => ValidContext.allValid h
  | .pi h .. => HasType.allValid h
  | .lam h _ => IsType.allValid h
  | .app h _ => HasType.allValid h
  | .sig h .. => HasType.allValid h
  | .pair _ h _ => HasType.allValid h
  | .fst h => HasType.allValid h
  | .snd h => HasType.allValid h
  | .id h .. => HasType.allValid h
  | .refl h _ => HasType.allValid h
  | .J h .. => HasType.allValid h
  | .llam h => AllValid.tail (HasType.allValid h)
  | .lapp h _ => HasType.allValid h
  | .cpiIntro _ h => AllValid.tail (HasType.allValid h)
  | .cpiElim h _ => HasType.allValid h
  | .letE h _ => HasType.allValid h
  | .con h .. => RefOK.allValid h
  | .split h .. => RefOK.allValid h
  | .recT h .. => RefOK.allValid h
  | .new h .. => HasType.allValid h
  | .proj h .. => HasType.allValid h
  | .fixVal h .. => HasType.allValid h
  | .cumul h .. => HasType.allValid h
  | .conv h _ => HasType.allValid h

theorem TyEq.allValid {Γ : Ctx} {A B : Tm} : TyEq Γ A B → AllValid Γ
  | .univ h => DefEq.allValid h
  | .collapse h .. => ValidContext.allValid h
  | .refl h => IsType.allValid h
  | .symm h => TyEq.allValid h
  | .trans h _ => TyEq.allValid h
  | .pi h _ => TyEq.allValid h
  | .sig h _ => TyEq.allValid h
  | .lpi h => AllValid.tail (TyEq.allValid h)
  | .cpi _ h => AllValid.tail (TyEq.allValid h)
  | .zeta h _ => HasType.allValid h

theorem DefEq.allValid {Γ : Ctx} {a b A : Tm} : DefEq Γ a b A → AllValid Γ
  | .refl h => HasType.allValid h
  | .symm h => DefEq.allValid h
  | .trans h _ => DefEq.allValid h
  | .conv h _ => DefEq.allValid h
  | .cumul h .. => DefEq.allValid h
  | .univ h .. => ValidContext.allValid h
  | .collapse h .. => ValidContext.allValid h
  | .pi h .. => DefEq.allValid h
  | .lam h _ => IsType.allValid h
  | .app h _ => DefEq.allValid h
  | .sig h .. => DefEq.allValid h
  | .pair _ h _ => DefEq.allValid h
  | .fst h => DefEq.allValid h
  | .snd h => DefEq.allValid h
  | .id h .. => DefEq.allValid h
  | .refl' h _ => HasType.allValid h
  | .J h .. => DefEq.allValid h
  | .llam h => AllValid.tail (DefEq.allValid h)
  | .lapp h .. => DefEq.allValid h
  | .cpiIntro _ h => AllValid.tail (DefEq.allValid h)
  | .cpiElim h _ => DefEq.allValid h
  | .refArgs h .. => RefOK.allValid h
  | .con h .. => RefOK.allValid h
  | .split h .. => HasType.allValid h
  | .recT h .. => HasType.allValid h
  | .new h .. => HasType.allValid h
  | .proj h .. => DefEq.allValid h
  | .beta h .. => IsType.allValid h
  | .eta h => HasType.allValid h
  | .fstBeta h => HasType.allValid h
  | .sndBeta h => HasType.allValid h
  | .pairEta h => HasType.allValid h
  | .jBeta h => HasType.allValid h
  | .lbeta h _ => AllValid.tail (HasType.allValid h)
  | .leta h => HasType.allValid h
  | .delta h .. => RefOK.allValid h
  | .zeta h _ => HasType.allValid h
  | .splitBeta h .. => HasType.allValid h
  | .projNew h .. => HasType.allValid h
  | .projDefn h .. => HasType.allValid h
  | .projFix h .. => HasType.allValid h
  | .recEta h .. => HasType.allValid h
end

theorem RefOK.valid {Γ : Ctx} {i : Nat} {st : List Step} (h : RefOK Γ i st) : ValidContext Γ :=
  h.allValid.valid
theorem IsType.valid {Γ : Ctx} {A : Tm} (h : IsType Γ A) : ValidContext Γ := h.allValid.valid
theorem HasType.valid {Γ : Ctx} {t A : Tm} (h : HasType Γ t A) : ValidContext Γ :=
  h.allValid.valid
theorem TyEq.valid {Γ : Ctx} {A B : Tm} (h : TyEq Γ A B) : ValidContext Γ := h.allValid.valid
theorem DefEq.valid {Γ : Ctx} {a b A : Tm} (h : DefEq Γ a b A) : ValidContext Γ :=
  h.allValid.valid

/-- the tail of a valid context is valid -/
theorem ValidContext.tail {e : Entry} {Γ : Ctx} (h : ValidContext (e :: Γ)) : ValidContext Γ :=
  h.allValid.tail.valid

/-- the context below a segment is valid -/
theorem ValidContext.of_extend {Γ : Ctx} {s : Segment} (h : ValidContext (Γ.extend s)) :
    ValidContext Γ := by
  simpa [Ctx.extend, List.drop_append] using h.allValid s.length (by simp [Ctx.extend])

end Unit.Kernel
