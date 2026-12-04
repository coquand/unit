module

public import Lean.Data.PersistentHashMap
public import Unit.Conv

/-!
# The checking context

Unit/Context.lean -- the checking context: the units seen so far (port of
section 8 of Seg.hs).

## Main definitions

* `Res`: the result monad of checking (`Except String`), with `failWith`
  and `inCtx`.
* `Cx`: the context: fresh-variable counter, environment, types of the
  variables, level theory, locks, and the tables for sorts and definition
  order.
* `programCx` and `ranksOf`: the initial context of a program.
* `Cx.extVar`, `Cx.extLvl`, `Cx.addCs`: extending the context; `Cx.ev`,
  `Cx.force`, `Cx.showV`: evaluating, normalising and printing in it.
-/

@[expose] public section

namespace Unit

/-- the result of checking: a value or an error message -/
abbrev Res := Except String

/-- the sorts (levels) of parameters by name, computed on demand -/
abbrev SortTable := List (String × Thunk (Res Lvl))

/-- the checking context -/
structure Cx where
  /-- the next fresh generic variable -/
  k : Int := 0
  /-- the environment of values of the names in scope -/
  env : Env := .nil
  /-- the types of the variables in scope -/
  tys : Lean.PersistentHashMap String Val := {}
  /-- the level theory: level variables and constraints in scope -/
  th : Theory := Theory.empty
  /-- the locked definitions, which are not unfolded -/
  locks : Locks := {}
  /-- the level variables in scope -/
  lvls : List String := []
  /-- sorts of the parameters of this body -/
  psorts : SortTable := []
  /-- per segment, its parameters' sorts -/
  segSort : Lean.PersistentHashMap String SortTable := {}
  /-- the order of the definitions -/
  rank : Std.HashMap String Nat := {}
  /-- the data type whose body is being filled -/
  dataFill : List String := []

instance : Inhabited Cx := ⟨{}⟩

/-- the definitions of a program numbered in order, through the bodies of
modules and records -/
def ranksOf (us0 : List Decl) : Std.HashMap String Nat :=
  let rec go (acc : Array String) : List Decl → Array String
    | [] => acc
    | u :: us =>
      match u with
      | .defn i .. => go (acc.push i) us
      | .mod _ _ _ vs _ => go (go acc vs) us
      | _ => go acc us
  let ids := go #[] us0
  ids.zipIdx.foldl (fun m (i, n) => if m.contains i then m.insert i n else m.insert i n) {}

/-- the initial context of a program -/
def programCx (us : List Decl) : Cx := { rank := ranksOf us }

/-- the conversion context of a checking context -/
def Cx.cc (cx : Cx) : CC := ⟨cx.k, cx.th, cx.locks, cx.rank, true⟩

/-- weak head normal form under the context's locks (an entry point: with
`defaultFuel`) -/
def Cx.force (cx : Cx) (v : Val) : Val := whnf defaultFuel cx.locks v

/-- evaluate an expression in the context's environment (an entry point:
with `defaultFuel`) -/
def Cx.ev (cx : Cx) (e : Exp) : Val := eval defaultFuel cx.env e

/-- the name of the fresh variable for the generic k -/
def freshVarName (k : Int) : String := "%v" ++ toString k

/-- a fresh variable of record type is itself, with its record and the
parameters its type gives -/
def etaV (t v : Val) : Val :=
  match whnfC defaultFuel false (fun _ => true) t, v with
  | .segT md fs, .gen k => .vvar (freshVarName k) md fs
  | _, _ => v

/-- extend by a variable of type t, bound to a fresh generic -/
def Cx.extVar (cx : Cx) (x : String) (t : Val) : Cx × Val :=
  let k := cx.k
  let v := etaV t (.gen k)
  ({ cx with k := k + 1, env := .var cx.env x v, tys := cx.tys.insert x t }, v)

/-- extend by a level variable, bound to a fresh level variable of the theory -/
def Cx.extLvl (cx : Cx) (x : String) : Cx × Lvl :=
  let k := cx.k
  let g := "%" ++ toString k
  let l := Lvl.var g
  ({ cx with k := k + 1, env := .lvl cx.env x l, th := cx.th.addVar g, lvls := x :: cx.lvls }, l)

/-- assume the constraints -/
def Cx.addCs (cx : Cx) (cs : List Cstr) : Cx :=
  { cx with th := cs.foldr Theory.addCstr cx.th }

/-- print a value, read back in the context -/
def Cx.showV (cx : Cx) (v : Val) : String := prettyAt 16 (rb defaultFuel false cx.locks cx.k v)

/-- fail with a message -/
def failWith {α : Type} (msg : String) : Res α := throw msg

/-- prefix the error of a result with a message -/
def inCtx {α : Type} (msg : String) (r : Res α) : Res α :=
  match r with
  | .error m => .error (msg ++ ":\n" ++ m)
  | .ok a => .ok a

end Unit
