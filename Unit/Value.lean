module

public import Std.Data.HashSet
public import Unit.Syntax

/-!
# Values and environments

Unit/Value.lean -- values and environments (port of section 2 of Seg.hs).

An access to a definition is the closure < f ; eta >: the unit as written
and the environment of its group.  Its body is evaluated when the head is
needed, under the lock strategy.

## Main definitions

* `Env`, `Mod`, `Val`: the mutually defined environments, segments
  (modules and records, with their instances) and values.
* `Val.err` with `sig` and `internalErr`: errors raised lazily, when a value
  is inspected.
* `budgetDeadline` and `overBudget`: a time budget that stops a runaway
  declaration.
* `same`: pointer equality, as a shortcut.
* `defaultFuel`: the fuel of evaluation, reduction and conversion.
-/

@[expose] public section

namespace Unit

set_option genSizeOfSpec false in
mutual
/-- an environment: the values of variables and levels, and the frames of
mutual groups of definitions -/
inductive Env where
  /-- the empty environment -/
  | nil
  /-- a variable bound to a value -/
  | var (r : Env) (x : String) (v : Val)
  /-- a declared variable of segment type: itself with the fields its type
  fixes (never dynamic) -/
  | decl (r : Env) (x : String) (v : Val)
  /-- a level variable bound to a level -/
  | lvl (r : Env) (x : String) (l : Lvl)
  /-- a mutual group, with the dynamic part below it (computed once); mods:
  the module entries of the group's modules and instances, computed once, on
  demand (Haskell shares them by laziness) -/
  | defs (r : Env) (g : Grp) (dyn : List (String × Val))
      (mods : Array (Thunk (Except String Mod)))

/-- a segment: its units, the environment where it is declared, its
identity (id and the values of what it depends on), and, once all its
parameters are given, the instance environment -/
inductive Mod where
  /-- a segment with its id, the values it depends on, its units, its body as
  items, its environment, its instance environment, and its kind -/
  | mk (id : String) (dyn : List Val) (units : List Decl) (items : Array Item)
       (env : Env) (inst : Option Env) (kind : SegKind)

/-- a value (in weak head form only when forced) -/
inductive Val where
  /-- the universe at level l -/
  | U (l : Lvl)
  /-- a generic variable -/
  | gen (i : Int)
  /-- a rigid constant (a parameter or a primitive notion), with the values it
  depends on -/
  | const (i : String) (d : List Val)
  /-- the closure < f ; eta > of an access to a definition: the unit as
  written and the environment of its group -/
  | ref (u : Decl) (r : Env)
  /-- a variable of record type: itself, with its record and the head
  parameters its type gives (for its derived members) -/
  | vvar (x : String) (m : Mod) (fs : List (String × Val))
  /-- a level, inside dynamic parts -/
  | lvl (l : Lvl)
  /-- a neutral application -/
  | app (f a : Val)
  /-- a function: its domain and the closure of its body -/
  | lam (a : Val) (x : String) (b : Exp) (r : Env)
  /-- a Pi type: its domain and the closure of its codomain -/
  | pi (a : Val) (x : String) (b : Exp) (r : Env)
  /-- a constructor applied to its arguments -/
  | con (c : String) (vs : List Val)
  /-- a data type: its id, dynamic part, indices, constructors and environment -/
  | sum (t : String) (d : List Val) (ix : List (String × Exp)) (cs : List Label) (r : Env)
  /-- a split: its id, dynamic part, the number k of indices it absorbs and
  those absorbed so far, its branches, environment, and what it is on -/
  | split (t : String) (d : List Val) (k : Int) (is : List Val) (bs : List Branch) (r : Env)
          (on : SplitOn)
  /-- a Sigma type: its first component type and the closure of the second -/
  | sig (a : Val) (x : String) (b : Exp) (r : Env)
  /-- a pair -/
  | pair (a b : Val)
  /-- a neutral first projection -/
  | fst (a : Val)
  /-- a neutral second projection -/
  | snd (a : Val)
  /-- a neutral projection of a field -/
  | proj (a : Val) (l : String)
  /-- the identity type  Id a x y -/
  | idT (a x y : Val)
  /-- reflexivity -/
  | refl (a : Val)
  /-- a neutral eliminator J of the identity type -/
  | idJ (a x c d y p : Val)
  /-- a level-polymorphic type: the closure over a level variable -/
  | lpi (x : String) (b : Exp) (r : Env)
  /-- a level abstraction: the closure over a level variable -/
  | llam (x : String) (b : Exp) (r : Env)
  /-- a neutral application to a level -/
  | lapp (a : Val) (l : Lvl)
  /-- a type under level constraints -/
  | cpi (cs : List Cstr) (a : Val)
  /-- a segment (record) type, with its fixed fields -/
  | segT (m : Mod) (fs : List (String × Val))
  /-- an element  new R[..] : the record and the environment of its
  parameters and fields -/
  | inst (m : Mod) (r : Env)
  /-- an error, raised when the value is inspected -/
  | err (msg : String)
end

instance : Inhabited Val := ⟨.err "default"⟩
instance : Inhabited Env := ⟨.nil⟩
instance : Inhabited Mod := ⟨.mk "" [] [] #[] .nil none .module⟩

namespace Mod
/-- the identity of the segment -/
def id : Mod → String | .mk i .. => i
/-- the values of what the segment depends on -/
def dyn : Mod → List Val | .mk _ d .. => d
/-- the units of the segment -/
def units : Mod → List Decl | .mk _ _ us .. => us
/-- the body of the segment as items (units and groups of definitions) -/
def items : Mod → Array Item | .mk _ _ _ it .. => it
/-- the environment where the segment is declared -/
def env : Mod → Env | .mk _ _ _ _ e .. => e
/-- the instance environment, once all parameters are given -/
def inst : Mod → Option Env | .mk _ _ _ _ _ i _ => i
/-- whether the segment is a module or a record -/
def kind : Mod → SegKind | .mk _ _ _ _ _ _ k => k
/-- the segment with the given instance environment -/
def withInst (m : Mod) (r : Option Env) : Mod :=
  match m with
  | .mk i d us it e _ k => .mk i d us it e r k
end Mod

------------------------------------------------------------------------
-- Internal errors.  A value  err  stands for a Haskell `error` thunk: it
-- is an error only when it is inspected.  Inspecting it records the error
-- in a global flag; the driver reports the declaration as an internal
-- error.

/-- the first internal error recorded, if any -/
initialize internalErr : IO.Ref (Option String) ← IO.mkRef none

/-- the implementation of `sig`: record the first error -/
@[noinline] unsafe def sigImpl {α : Type} (msg : String) (x : α) : α :=
  unsafeBaseIO do
    internalErr.modify (fun o => match o with | some m => some m | none => some msg)
    pure x

/-- record an internal error and return x -/
@[implemented_by sigImpl] def sig {α : Type} (_msg : String) (x : α) : α := x

/-- a budget: when it is exhausted, conversion answers no and nothing is
unfolded any more, so that a runaway declaration ends (as an overrun) -/
initialize budgetDeadline : IO.Ref Nat ← IO.mkRef 0
/-- whether the budget is exhausted -/
initialize budgetOver : IO.Ref Bool ← IO.mkRef false
/-- a counter of budget checks -/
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

/-- is the budget exhausted?  (always false in the logic; see `overBudgetImpl`) -/
@[implemented_by overBudgetImpl] def overBudget (_v : Val) : Bool := false

/-- the implementation of `same`: pointer equality -/
@[noinline] unsafe def ptrEqImpl {α : Type} (a b : α) : Bool :=
  ptrAddrUnsafe a == ptrAddrUnsafe b

/-- the same heap object (a shortcut only) -/
@[implemented_by ptrEqImpl] def same {α : Type} (_a _b : α) : Bool := false

/-- the fuel given to evaluation, weak head reduction, conversion and
read-back at their entry points.  These can diverge, so each of their
recursive functions takes a first argument `fuel` and recursion is
structural on it: every recursive call consumes one unit, and when the fuel
is exhausted the function returns an error value (`.err "out of fuel"`, an
error, or `false` for conversion).  Fuel measures the depth of the
recursion, not the number of steps, so this ample constant (a scalar) is
never exhausted in practice. -/
def defaultFuel : Nat := 4611686018427387903

end Unit
