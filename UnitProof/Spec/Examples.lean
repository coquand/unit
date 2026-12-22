module

public import UnitProof.Spec.Translate

/-!
# Examples of the translation relation

UnitProof/Spec/Examples.lean -- readings of small programs, which check that
the slots of the scope and of the kernel context agree.
-/

@[expose] public section

namespace Unit.Spec

open Unit.Kernel

/-- `level a ; A : U a ; f (x : A) : A = \x -> x` -/
def exProg : List Decl :=
  [.lvl "a", .par "A" "A" (.U (.var "a")),
   .defn "f" "f" (.pi "x" (.var "A") (.var "A")) (.lam "x" (.var "A") (.var "x"))]

/-- its reading: the empty data type, a level, a hypothesis and a definition -/
theorem exProg_tr : TrProgram exProg
    [.data [] [] .zero [], .lvl, .hyp (.U (.var 0)),
     .defn (.pi (.ref 0 []) (.ref 1 [])) (.lam (.ref 0 []))] := by
  exact ⟨_, _, _, .lvl (.par (.U rfl) (.defn (.pi (.var rfl) (.var rfl)) (.lam (A := .ref 0 []) (.var rfl)) .nil)), rfl⟩

/-- `record R { A : U 0 } ; r : R ; g : U 0 = r.A` -/
def recProg : List Decl :=
  [.mod "R" "R" (.record []) [.par "R.A" "A" (.U .zero)] #[],
   .par "r" "r" (.segT (.var "R") []),
   .defn "g" "g" (.U .zero) (.proj (.var "r") "A")]

/-- the context of `g`: the record and an element of it -/
def recCtx : Ctx :=
  [.hyp (.recT (.ref 0 []) []), .seg .record [.hyp (.U .zero)], .data [] [] .zero []]

/-- the context of `g` is valid -/
theorem recCtx_valid : ValidContext recCtx := by
  have v0 : ValidContext [.data [] [] .zero []] :=
    .data .nil (.mk (.mk .nil) (.mk .nil) .zero (by simp))
  have v1 : ValidContext [.seg .record [.hyp (.U .zero)], .data [] [] .zero []] :=
    .seg (.mk (.hyp (.univ (.univ v0 .zero)))) (fun _ => rfl)
  exact .hyp (.univ (l := .suc .zero) (.recT (.root v1 (by decide)) rfl (by simp) (.suc .zero)
    (.free rfl (.univ v1 .zero) .nil)))

/-- its reading: the member `A` is at position 0 of the record of the type of `r` -/
theorem recProg_tr : TrProgram recProg
    [.data [] [] .zero [], .seg .record [.hyp (.U .zero)], .hyp (.recT (.ref 0 []) []),
     .defn (.U .zero) (.proj (.ref 0 []) 0)] :=
  ⟨_, _, _, .mod (.par (.U rfl) .nil) rfl
    (.par (.segT (.var rfl rfl rfl) .nil)
      (.defn (.U rfl) (.proj (R := .ref 1 []) (fs := []) (.var rfl)
        (.ref (.root recCtx_valid (by decide)) rfl rfl) rfl rfl) .nil)), rfl⟩

end Unit.Spec
