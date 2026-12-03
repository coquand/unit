/-
Unit/Value.lean -- values and environments (port of section 2 of Seg.hs).

An access to a definition is the closure < f ; eta >: the unit as written
and the environment of its group.  Its body is evaluated when the head is
needed, under the lock strategy.
-/
import Std.Data.HashSet
import Unit.Syntax

namespace Unit

set_option genSizeOfSpec false in
mutual
inductive Env where
  | nil
  | var (r : Env) (x : String) (v : Val)
  /-- a declared variable of segment type: itself with the fields its type
  fixes (never dynamic) -/
  | decl (r : Env) (x : String) (v : Val)
  | lvl (r : Env) (x : String) (l : Lvl)
  /-- a mutual group, with the dynamic part below it (computed once) -/
  /-  mods: the module entries of the group's modules and instances,
      computed once, on demand (Haskell shares them by laziness) -/
  | defs (r : Env) (g : Grp) (dyn : List (String × Val))
      (mods : Array (Thunk (Except String Mod)))

/-- a segment: its units, the environment where it is declared, its
identity (id and the values of what it depends on), and, once all its
parameters are given, the instance environment -/
inductive Mod where
  | mk (id : String) (dyn : List Val) (units : List Decl) (items : Array Item)
       (env : Env) (inst : Option Env) (kind : SegKind)

inductive Val where
  | U (l : Lvl)
  | gen (i : Int)
  | const (i : String) (d : List Val)
  | ref (u : Decl) (r : Env)
  | vvar (x : String) (m : Mod) (fs : List (String × Val))
  | lvl (l : Lvl)
  | app (f a : Val)
  | lam (x : String) (b : Exp) (r : Env)
  | pi (a : Val) (x : String) (b : Exp) (r : Env)
  | con (c : String) (vs : List Val)
  | sum (t : String) (d : List Val) (ix : List (String × Exp)) (cs : List Label) (r : Env)
  | split (t : String) (d : List Val) (k : Int) (is : List Val) (bs : List Branch) (r : Env)
          (on : SplitOn)
  | sig (a : Val) (x : String) (b : Exp) (r : Env)
  | pair (a b : Val)
  | fst (a : Val)
  | snd (a : Val)
  | proj (a : Val) (l : String)
  | idT (a x y : Val)
  | refl (a : Val)
  | idJ (a x c d y p : Val)
  | lpi (x : String) (b : Exp) (r : Env)
  | llam (x : String) (b : Exp) (r : Env)
  | lapp (a : Val) (l : Lvl)
  | cpi (cs : List Cstr) (a : Val)
  | segT (m : Mod) (fs : List (String × Val))
  | inst (m : Mod) (r : Env)
  /-- an error, raised when the value is inspected -/
  | err (msg : String)
end

instance : Inhabited Val := ⟨.err "default"⟩
instance : Inhabited Env := ⟨.nil⟩
instance : Inhabited Mod := ⟨.mk "" [] [] #[] .nil none .module⟩

namespace Mod
def id : Mod → String | .mk i .. => i
def dyn : Mod → List Val | .mk _ d .. => d
def units : Mod → List Decl | .mk _ _ us .. => us
def items : Mod → Array Item | .mk _ _ _ it .. => it
def env : Mod → Env | .mk _ _ _ _ e .. => e
def inst : Mod → Option Env | .mk _ _ _ _ _ i _ => i
def kind : Mod → SegKind | .mk _ _ _ _ _ _ k => k
def withInst (m : Mod) (r : Option Env) : Mod :=
  match m with
  | .mk i d us it e _ k => .mk i d us it e r k
end Mod

------------------------------------------------------------------------
-- Internal errors.  A value  err  stands for a Haskell `error` thunk: it
-- is an error only when it is inspected.  Inspecting it records the error
-- in a global flag; the driver reports the declaration as an internal
-- error.

initialize internalErr : IO.Ref (Option String) ← IO.mkRef none

@[noinline] unsafe def sigImpl {α : Type} (msg : String) (x : α) : α :=
  unsafeBaseIO do
    internalErr.modify (fun o => match o with | some m => some m | none => some msg)
    pure x

/-- record an internal error and return x -/
@[implemented_by sigImpl] def sig {α : Type} (_msg : String) (x : α) : α := x

/-- a budget: when it is exhausted, conversion answers no and nothing is
unfolded any more, so that a runaway declaration ends (as an overrun) -/
initialize budgetDeadline : IO.Ref Nat ← IO.mkRef 0
initialize budgetOver : IO.Ref Bool ← IO.mkRef false
initialize budgetTick : IO.Ref Nat ← IO.mkRef 0

/-- is the budget exhausted?  (checked every 4096 calls) -/
@[noinline] unsafe def overBudgetImpl (v : Val) : Bool :=
  -- the address of v makes this depend on its argument: otherwise the
  -- compiler hoists the whole action into a constant, computed once
  let a := ptrAddrUnsafe v
  unsafeBaseIO do
    if ← budgetOver.get then return true
    let t ← budgetTick.modifyGet fun n => let m := n + 1 + (if a == 0 then 1 else 0); (m, m)
    if t % 4096 == 0 then
      let d ← budgetDeadline.get
      if d != 0 then
        let now ← IO.monoMsNow
        if now > d then
          budgetOver.set true
          return true
    return false

@[implemented_by overBudgetImpl] def overBudget (_v : Val) : Bool := false

@[noinline] unsafe def ptrEqImpl {α : Type} (a b : α) : Bool :=
  ptrAddrUnsafe a == ptrAddrUnsafe b

/-- the same heap object (a shortcut only) -/
@[implemented_by ptrEqImpl] def same {α : Type} (_a _b : α) : Bool := false

end Unit
