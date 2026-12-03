/-
Unit/Context.lean -- the checking context: the units seen so far (port of
section 8 of Seg.hs).
-/
import Lean.Data.PersistentHashMap
import Unit.Conv

namespace Unit

abbrev Res := Except String

abbrev SortTable := List (String × Thunk (Res Lvl))

structure Cx where
  k : Int := 0
  env : Env := .nil
  tys : Lean.PersistentHashMap String Val := {}
  th : Theory := Theory.empty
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
partial def ranksOf (us0 : List Decl) : Std.HashMap String Nat :=
  let rec go (acc : Array String) : List Decl → Array String
    | [] => acc
    | u :: us =>
      match u with
      | .defn i .. => go (acc.push i) us
      | .mod _ _ _ vs _ => go (go acc vs) us
      | _ => go acc us
  let ids := go #[] us0
  ids.zipIdx.foldl (fun m (i, n) => if m.contains i then m.insert i n else m.insert i n) {}

def programCx (us : List Decl) : Cx := { rank := ranksOf us }

def Cx.cc (cx : Cx) : CC := ⟨cx.k, cx.th, cx.locks, cx.rank, true⟩

def Cx.force (cx : Cx) (v : Val) : Val := whnf cx.locks v

def Cx.ev (cx : Cx) (e : Exp) : Val := eval cx.env e

def freshVarName (k : Int) : String := "%v" ++ toString k

/-- a fresh variable of record type is itself, with its record and the
parameters its type gives -/
def etaV (t v : Val) : Val :=
  match whnfC false (fun _ => true) t, v with
  | .segT md fs, .gen k => .vvar (freshVarName k) md fs
  | _, _ => v

/-- extend by a variable of type t, bound to a fresh generic -/
def Cx.extVar (cx : Cx) (x : String) (t : Val) : Cx × Val :=
  let k := cx.k
  let v := etaV t (.gen k)
  ({ cx with k := k + 1, env := .var cx.env x v, tys := cx.tys.insert x t }, v)

def Cx.extLvl (cx : Cx) (x : String) : Cx × Lvl :=
  let k := cx.k
  let g := "%" ++ toString k
  let l := Lvl.var g
  ({ cx with k := k + 1, env := .lvl cx.env x l, th := cx.th.addVar g, lvls := x :: cx.lvls }, l)

def Cx.addCs (cx : Cx) (cs : List Cstr) : Cx :=
  { cx with th := cs.foldr Theory.addCstr cx.th }

def Cx.showV (cx : Cx) (v : Val) : String := prettyAt 16 (rb false cx.locks cx.k v)

def failWith {α : Type} (msg : String) : Res α := throw msg

def inCtx {α : Type} (msg : String) (r : Res α) : Res α :=
  match r with
  | .error m => .error (msg ++ ":\n" ++ m)
  | .ok a => .ok a

end Unit
