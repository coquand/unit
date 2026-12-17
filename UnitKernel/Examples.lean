module

public import UnitKernel.Rules

/-!
# Sanity checks for the kernel

UnitKernel/Examples.lean -- small derivations and computations that check the
de Bruijn arithmetic of the kernel's helpers and that the rules can be used.

* The polymorphic identity `\ A x -> x : (A : U 0) -> A -> A`.
* The natural numbers: the data type is valid; `zero : N` and `suc zero : N`;
  the predecessor, a split, has type `N -> N`, and computes on `suc zero`
  by split-β. The helpers give the expected field types, recursive results
  and branch types.
* Vectors `Vec (A : U 0) : (n : N) -> U 0`: the raw and instantiated field
  types of `cons`.
-/

namespace Unit.Kernel.Examples

open Unit.Kernel

/-! ## The polymorphic identity -/

/-- `U 0` is a type in the empty context -/
theorem univ_isType : IsType [] (.U .zero) :=
  .univ (.univ .nil .zero)

/-- in the context `A : U 0`, `A : U 0` -/
theorem var_univ : HasType [.hyp (.U .zero)] (.var 0) (.U .zero) :=
  .ref (.root (.hyp univ_isType) (by decide)) rfl rfl

/-- `\ A x -> x : (A : U 0) -> A -> A` -/
theorem id_typed :
    HasType [] (.lam (.lam (.var 0))) (.pi (.U .zero) (.pi (.var 0) (.var 1))) :=
  .lam univ_isType
    (.lam (.univ var_univ) (.ref (.root (.hyp (.univ var_univ)) (by decide)) rfl rfl))

/-! ## The natural numbers -/

/-- the constructor `zero` -/
def zeroC : Ctor := ⟨[], []⟩

/-- the constructor `suc (n : N)` -/
def sucC : Ctor := ⟨[.recur [] []], []⟩

/-- `data N = zero | suc (n : N)` -/
def natData : Entry := .data [] [] .zero [zeroC, sucC]

/-- the context with the natural numbers -/
def natCtx : Ctx := [natData]

/-- the natural numbers are a valid data type -/
theorem nat_valid : ValidContext natCtx := by
  refine .data .nil (.mk (.mk .nil) (.mk .nil) .zero ?_)
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact .nil .nil (by simp [zeroC])
  · exact .recur .nil (by simp) .nil (by simp) (.nil .nil (by simp [sucC]))

/-- `zero : N` -/
theorem zero_typed : HasType natCtx (.con 0 []) (.var 0) :=
  HasType.con (n := 0) (c := zeroC) (P := []) (as := [])
    (.root (i := 0) nat_valid (by decide)) rfl rfl .nil .nil

/-- `N : U 0` -/
theorem nat_univ : HasType natCtx (.var 0) (.U .zero) :=
  .ref (.root nat_valid (by decide)) rfl rfl

/-- the context of the branch for `suc m | r` of a split into `N`: `m : N`, `r : N` -/
theorem sucBranch_valid : ValidContext [.hyp (.var 1), .hyp (.var 0), natData] :=
  .hyp (.univ (.ref (.root (.hyp (.univ nat_univ)) (by decide)) rfl rfl))

/-- the predecessor `split { zero -> zero ; suc m | r -> m } : N -> N` -/
theorem pred_typed :
    HasType natCtx (.split [.mk 0 (.con 0 []), .mk 2 (.var 1)]) (.pi (.var 0) (.var 1)) := by
  refine HasType.split (i := 0) (st := []) (ps := []) (ix := []) (l := .zero)
    (cs := [zeroC, sucC]) (P := []) (C := .var 1) (.root nat_valid (by decide)) rfl .nil
    ?_ rfl ?_ ?_
  · exact .univ (.ref (.root (.hyp (.univ nat_univ)) (by decide)) rfl rfl)
  · intro n c nb b hc hb
    rcases n with _ | _ | n <;> simp at hc hb
    · obtain ⟨rfl, rfl⟩ := hb; subst hc; rfl
    · obtain ⟨rfl, rfl⟩ := hb; subst hc; rfl
  · intro n c nb b hc hb
    rcases n with _ | _ | n <;> simp at hc hb
    · obtain ⟨rfl, rfl⟩ := hb; subst hc; exact zero_typed
    · obtain ⟨rfl, rfl⟩ := hb; subst hc
      exact .ref (.root sucBranch_valid (by decide)) rfl rfl

/-- `suc zero : N` -/
theorem one_typed : HasType natCtx (.con 1 [.con 0 []]) (.var 0) :=
  HasType.con (n := 1) (c := sucC) (P := []) (as := [.con 0 []])
    (.root (i := 0) nat_valid (by decide)) rfl rfl .nil (.cons zero_typed .nil)

/-- split-β: `pred (suc zero) ≡ zero : N` -/
theorem pred_one :
    DefEq natCtx (.app (.split [.mk 0 (.con 0 []), .mk 2 (.var 1)]) (.con 1 [.con 0 []]))
      (.con 0 []) (.var 0) :=
  DefEq.splitBeta (i := 0) (st := []) (P := []) (ix := []) (C := .var 1) (n := 1) (c := sucC)
    (nb := 2) (b := .var 1) (as := [.con 0 []]) (ixs := []) pred_typed rfl .nil rfl rfl one_typed rfl
    rfl rfl

/-- the field of `suc`, at `N` -/
example : conFieldTele (.var 0) [] sucC = [.var 0] := rfl

/-- A symbolic motive, in the scope of the element: `F x`, where `F` is the
slot 4 of the context of the split. -/
def motive : Tm := .app (.var 5) (.var 0)

/-- the recursive result of `suc m | r`: `r : F m` (after the field `m`) -/
example : recTele (.var 0) [] motive sucC = [.app (.var 5) (.var 0)] := rfl

/-- the branch for `suc m | r`: `F (suc m)` (after `m` and `r`) -/
example : branchTy (.var 0) [] motive 1 sucC = .app (.var 6) (.con 1 [.var 1]) := rfl

/-- the branch for `zero`: `F zero` (no fields: `F` is the variable 4) -/
example : branchTy (.var 0) [] motive 0 zeroC = .app (.var 4) (.con 0 []) := rfl

/-- the recursive result of `suc a` for a split `sp`: `sp a` -/
example : recVals (.var 0) [] sucC (.var 7) [.var 3] = [.app (.var 7) (.var 3)] := rfl

/-! ## Vectors -/

/-- `cons (n : N) (x : A) (xs : Vec A n) : Vec A (suc n)`, in the scope of the
data type: the context (with `N` at slot 0), `Vec`, `A` -/
def consC : Ctor :=
  ⟨[.arg (.var 2), .arg (.var 1), .recur [] [.var 1]], [.con 1 [.var 2]]⟩

/-- the raw field types of `cons`: `N`, `A` and `Vec A n` -/
example : rawFieldTele 1 consC.fields =
    [.var 2, .var 1, .app (.app (.var 3) (.var 2)) (.var 1)] := rfl

/-- the field types of `cons` at `Vec := D` (slot 9) and `A := N` -/
example : conFieldTele (.var 9) [.var 0] consC =
    [.var 0, .var 1, .app (.app (.var 11) (.var 2)) (.var 1)] := rfl

/-- the target of `cons a b c`: `suc a` -/
example : conTarget 0 (.var 9) [.var 0] consC [.var 5, .var 6, .var 7] = [.con 1 [.var 5]] :=
  rfl

end Unit.Kernel.Examples
