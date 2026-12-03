/-
Unit/Syntax.lean -- the deep embedding: the resolved core syntax of the
type theory (port of section 1 of Seg.hs).

A program, a module body and a let are lists of declarations (units):
parameters, definitions, level variables, constraints, modules and records
(segments), instances, locks and directives.
-/
import Std.Data.HashMap
import Unit.Level

namespace Unit

inductive Lv where
  | var (x : String)
  | suc (l : Lv)
  | max (a b : Lv)
  | zero
  deriving BEq, Inhabited, Repr

inductive Rel where
  | eq | le | lt
  deriving BEq, Inhabited, Repr

structure Cs where
  l : Lv
  rel : Rel
  m : Lv
  deriving BEq, Inhabited, Repr

/-- A module is a list of units with parameters (its body-less units), used
through instances; never a type.  A record has head parameters and fields;
it is a type, with the constructor `new` and an eliminator. -/
inductive SegKind where
  | module
  | record (hs : List String)
  deriving BEq, Inhabited, Repr

/-- What a split is on: a split with one branch and no recursive results may
be on a record; the filling pass decides. -/
inductive SplitOn where
  | unknown
  | data
  | record (ls : List String)
  deriving BEq, Inhabited, Repr

abbrev NameIndex := Std.HashMap String Nat

mutual
inductive Arg where
  | tm (e : Exp)
  | lv (l : Lv)

/-- a module expression:  M ,  e.N ,  e[args] -/
inductive MExp where
  | var (x : String)
  | sub (m : MExp) (x : String)
  | app (m : MExp) (as : List Arg)

/-- The recursive results of a branch: for the field at position j, with n
binders when it is a function field, the result named y; for an indexed
family, the indices of the field as terms of the branch. -/
inductive RecR where
  | mk (j n : Int) (es : List Exp) (y : String)

/-- a branch of a split: constructor, pattern variables, recursive results,
body -/
inductive Branch where
  | mk (c : String) (xs : List String) (rs : List RecR) (b : Exp)

/-- a label of a sum: its fields and its target indices -/
inductive Label where
  | mk (c : String) (tel : List (String × Exp)) (es : List Exp)

inductive Exp where
  | U (l : Lv)
  | var (x : String)
  | app (a b : Exp)
  | lam (x : String) (b : Exp)
  | pi (x : String) (a b : Exp)
  | letE (g : Grp) (b : Exp)
  | sum (t : String) (ix : List (String × Exp)) (cs : List Label)
  | con (c : String) (as : List Exp)
  | split (t : String) (k : Int) (bs : List Branch) (on : SplitOn)
  | sig (x : String) (a b : Exp)
  | pair (a b : Exp)
  | fst (a : Exp)
  | snd (a : Exp)
  | proj (a : Exp) (l : String)
  | idT (a x y : Exp)
  | refl (a : Exp)
  | idJ (a x c d y p : Exp)
  | lpi (x : String) (a : Exp)
  | llam (x : String) (a : Exp)
  | lapp (a : Exp) (l : Lv)
  | cpi (cs : List Cs) (a : Exp)
  | acc (m : MExp) (x : String)
  | segT (m : MExp) (fs : List (String × Arg))
  | new (m : MExp)
  | projU (a : Exp) (l : String)
  | mem (m : MExp) (as : List Arg) (l : String) (a : Exp)
  | hole
  | unfilled

inductive Decl where
  | defn (i x : String) (a b : Exp)
  | par (i x : String) (a : Exp)
  | lvl (x : String)
  | cstr (cs : List Cs)
  /-- a module or a record: its units, and the same units grouped -/
  | mod (i x : String) (k : SegKind) (us : List Decl) (items : Array Item)
  | inst (i x : String) (m : MExp)
  | lock (ids : List String)
  | dir (d : Directive)

inductive Directive where
  | normal (e : Exp)
  | type (e : Exp)
  | fails (us : List Decl)
  | conv (a b : Exp)

/-- a mutual group of definitions (or a single module or instance), with an
index from names and ids to positions -/
inductive Grp where
  | mk (us : Array Decl) (idx : NameIndex)

/-- an item of a segment body: a unit, or a group of consecutive definitions -/
inductive Item where
  | one (u : Decl)
  | grp (g : Grp)
end

instance : Inhabited Exp := ⟨.hole⟩
instance : Inhabited Decl := ⟨.lock []⟩
instance : Inhabited Grp := ⟨.mk #[] {}⟩
instance : Inhabited Arg := ⟨.lv .zero⟩
instance : Inhabited MExp := ⟨.var ""⟩
instance : Inhabited Label := ⟨.mk "" [] []⟩
instance : Inhabited Branch := ⟨.mk "" [] [] .hole⟩
instance : Inhabited RecR := ⟨.mk 0 0 [] ""⟩
instance : Inhabited Item := ⟨.one default⟩

def Decl.id : Decl → String
  | .defn i .. => i
  | .mod i .. => i
  | .inst i .. => i
  | .par i .. => i
  | _ => ""

def Decl.name : Decl → String
  | .defn _ x .. => x
  | .par _ x _ => x
  | .lvl x => x
  | .mod _ x .. => x
  | .inst _ x _ => x
  | _ => ""

def Decl.isDef : Decl → Bool
  | .defn .. => true
  | _ => false

def Grp.units : Grp → Array Decl
  | .mk us _ => us

def Grp.idx : Grp → NameIndex
  | .mk _ i => i

/-- the group of a list of units, indexed by name and by id -/
def mkGrp (us : List Decl) : Grp :=
  let arr := us.toArray
  let idx : NameIndex := Id.run do
    let mut m : NameIndex := {}
    -- later units do not override earlier ones (Map.fromList: the last
    -- wins; names in a group are distinct, so it does not matter)
    for h : k in [0:arr.size] do
      let u := arr[k]
      let x := u.name
      if x != "" then
        m := m.insert x k
        let i := u.id
        if i != "" && i != x then m := m.insert i k
    return m
  .mk arr idx

def Grp.find? (g : Grp) (x : String) : Option Decl :=
  match g.idx.get? x with
  | some k => g.units[k]?
  | none => none

/-- the items of a segment body: consecutive definitions form one group -/
def mkItems (us : List Decl) : Array Item := Id.run do
  let mut out : Array Item := #[]
  let mut cur : Array Decl := #[]
  for u in us do
    if u.isDef then cur := cur.push u
    else
      if !cur.isEmpty then
        out := out.push (.grp (mkGrp cur.toList))
        cur := #[]
      match u with
      | .mod .. | .inst .. => out := out.push (.grp (mkGrp [u]))
      | _ => out := out.push (.one u)
  if !cur.isEmpty then out := out.push (.grp (mkGrp cur.toList))
  return out

def Decl.mkMod (i x : String) (k : SegKind) (us : List Decl) : Decl :=
  .mod i x k us (mkItems us)

def Exp.mkLet (us : List Decl) (b : Exp) : Exp := .letE (mkGrp us) b

def Exp.letUnits : Exp → List Decl
  | .letE g _ => g.units.toList
  | _ => []

def RecR.y : RecR → String | .mk _ _ _ y => y
def RecR.j : RecR → Int | .mk j _ _ _ => j

def recNames (rs : List RecR) : List String := rs.map RecR.y

def Label.c : Label → String | .mk c _ _ => c
def Label.tel : Label → List (String × Exp) | .mk _ t _ => t
def Label.es : Label → List Exp | .mk _ _ es => es

def Branch.c : Branch → String | .mk c _ _ _ => c

def conOf (c : String) (cs : List Label) : Option (List (String × Exp) × List Exp) :=
  match cs.find? (·.c == c) with
  | some (.mk _ t es) => some (t, es)
  | none => none

def conNames (cs : List Label) : List String := cs.map Label.c

def findBranch (c : String) (bs : List Branch) : Option (List String × List RecR × Exp) :=
  match bs.find? (·.c == c) with
  | some (.mk _ xs rs b) => some (xs, rs, b)
  | none => none

/-- the last k explicit arguments of an application -/
def lastArgs (k : Nat) (e : Exp) : List Exp :=
  let rec go : Exp → List Exp
    | .app a b => b :: go a
    | .lapp a _ => go a
    | _ => []
  ((go e).take k).reverse

------------------------------------------------------------------------
-- Names

def isSepChar (c : Char) : Bool := c == '#' || c == '\x00' || c == '\x01'

/-- the printed name: drop the occurrence tag -/
def shortId (i : String) : String := String.ofList (i.toList.takeWhile (fun c => !isSepChar c))

/-- the printed name of a binder: without its code identity -/
def binderName (x : String) : String := String.ofList (x.toList.takeWhile (· != '\x01'))

def splitOnDot (s : String) : List String := s.splitOn "."

/-- the printed name of a definition: its own name, without its path -/
def shortName (i : String) : String :=
  if i.startsWith "#" then i
  else if i.contains '[' then i
  else
    let s := shortId i
    if (s.toList.filter (· == '.')).length ≤ 1 && !i.contains '/' then s
    else String.ofList ((s.toList.reverse.takeWhile (fun c => c != '.' && c != '/')).reverse)

/-- the printed name of a definition with the segment it belongs to:  M.f -/
def qualName (i : String) : String :=
  let base := String.ofList (i.toList.takeWhile (fun c => c != '#' && c != '\x00'))
  match (splitOnDot base).reverse with
  | f :: m :: _ =>
    if m != "" && !f.contains '/' then m ++ "." ++ f else shortName i
  | _ => shortName i

/-- the data definition of a sum (its occurrence is named after it) -/
def sumDef (i : String) : String := String.ofList (i.toList.takeWhile (· != '\x00'))

def recIdx (t : String) (i : Nat) : String := "%ix" ++ toString i ++ "\x01" ++ t
def recSelf (t c : String) (j : Int) : String := "%rec" ++ toString j ++ "\x01" ++ t ++ "/" ++ c
def recArg (t c : String) (j : Int) (i : Nat) : String :=
  "%y" ++ toString i ++ "\x01" ++ t ++ "/" ++ c ++ "/" ++ toString j
def recTyArg (t c : String) (j : Int) (i : Nat) : String :=
  "%z" ++ toString i ++ "\x01" ++ t ++ "/" ++ c ++ "/" ++ toString j
def recMot (t c : String) (j : Int) : String := "%mot" ++ toString j ++ "\x01" ++ t ++ "/" ++ c
def recFld (t c : String) (j : Int) : String := "%fld" ++ toString j ++ "\x01" ++ t ++ "/" ++ c

/-- the shape of a field of the data type d: `some n` when it is recursive -/
partial def recShape (d : String) (t : Exp) : Option Nat :=
  match t with
  | .pi _ _ b => (recShape d b).map (· + 1)
  | _ =>
    let rec headE : Exp → Exp
      | .app a _ => headE a
      | .lapp a _ => headE a
      | e => e
    match headE t with
    | .var i => if i == d then some 0 else none
    | _ => none

------------------------------------------------------------------------
-- Generic traversals

mutual
/-- rename free variables (binders are unique, so no capture) -/
partial def renameVars (ren : List (String × String)) (e : Exp) : Exp :=
  if ren.isEmpty then e else
  let go := renameVars ren
  match e with
  | .var x => .var ((ren.lookup x).getD x)
  | .app a b => .app (go a) (go b)
  | .lam x b => .lam x (go b)
  | .pi x a b => .pi x (go a) (go b)
  | .letE g b => .letE (mkGrp (g.units.toList.map (renameUnit ren))) (go b)
  | .sum i ix cs => .sum i (ix.map fun (x, a) => (x, go a))
      (cs.map fun (.mk c tel es) => .mk c (tel.map fun (x, a) => (x, go a)) (es.map go))
  | .con c as => .con c (as.map go)
  | .split i k bs on => .split i k (bs.map fun (.mk c xs rs b) =>
      .mk c xs (rs.map fun (.mk j n es y) => .mk j n (es.map go) y) (go b)) on
  | .sig x a b => .sig x (go a) (go b)
  | .pair a b => .pair (go a) (go b)
  | .fst a => .fst (go a)
  | .snd a => .snd (go a)
  | .proj a l => .proj (go a) l
  | .projU a l => .projU (go a) l
  | .idT a x y => .idT (go a) (go x) (go y)
  | .refl a => .refl (go a)
  | .idJ a x c d y p => .idJ (go a) (go x) (go c) (go d) (go y) (go p)
  | .lpi x a => .lpi x (go a)
  | .llam x a => .llam x (go a)
  | .lapp a l => .lapp (go a) l
  | .cpi cs a => .cpi cs (go a)
  | .acc m x => .acc (renameM ren m) x
  | .segT m fs => .segT (renameM ren m) (fs.map fun (x, a) => (x, renameArg ren a))
  | .new m => .new (renameM ren m)
  | .mem m as x a => .mem (renameM ren m) (as.map (renameArg ren)) x (go a)
  | _ => e

partial def renameArg (ren : List (String × String)) : Arg → Arg
  | .tm x => .tm (renameVars ren x)
  | a => a

partial def renameM (ren : List (String × String)) : MExp → MExp
  | .var x => .var x
  | .sub n x => .sub (renameM ren n) x
  | .app n as => .app (renameM ren n) (as.map (renameArg ren))

partial def renameUnit (ren : List (String × String)) : Decl → Decl
  | .defn i x a b => .defn i x (renameVars ren a) (renameVars ren b)
  | u => u
end

mutual
/-- the holes of a term whose filling failed become `unfilled` -/
partial def unfilledHoles (e : Exp) : Exp :=
  let go := unfilledHoles
  match e with
  | .hole => .unfilled
  | .app a b => .app (go a) (go b)
  | .lam x b => .lam x (go b)
  | .pi x a b => .pi x (go a) (go b)
  | .letE g b => .letE (mkGrp (g.units.toList.map fun u =>
      match u with
      | .defn i x a b => .defn i x (go a) (go b)
      | _ => u)) (go b)
  | .sum i ix cs => .sum i (ix.map fun (x, a) => (x, go a))
      (cs.map fun (.mk c tel es) => .mk c (tel.map fun (x, a) => (x, go a)) (es.map go))
  | .con c as => .con c (as.map go)
  | .split i k bs on => .split i k (bs.map fun (.mk c xs rs b) =>
      .mk c xs (rs.map fun (.mk j n es y) => .mk j n (es.map go) y) (go b)) on
  | .sig x a b => .sig x (go a) (go b)
  | .pair a b => .pair (go a) (go b)
  | .fst a => .fst (go a)
  | .snd a => .snd (go a)
  | .proj a l => .proj (go a) l
  | .projU a l => .projU (go a) l
  | .idT a x y => .idT (go a) (go x) (go y)
  | .refl a => .refl (go a)
  | .idJ a x c d y p => .idJ (go a) (go x) (go c) (go d) (go y) (go p)
  | .lpi x a => .lpi x (go a)
  | .llam x a => .llam x (go a)
  | .lapp a l => .lapp (go a) l
  | .cpi cs a => .cpi cs (go a)
  | .acc m x => .acc (unfilledM m) x
  | .segT m fs => .segT (unfilledM m) (fs.map fun (x, a) => (x, unfilledArg a))
  | .new m => .new (unfilledM m)
  | .mem m as x a => .mem (unfilledM m) (as.map unfilledArg) x (go a)
  | _ => e

partial def unfilledArg : Arg → Arg
  | .tm x => .tm (unfilledHoles x)
  | a => a

partial def unfilledM : MExp → MExp
  | .var x => .var x
  | .sub n x => .sub (unfilledM n) x
  | .app n as => .app (unfilledM n) (as.map unfilledArg)
end

end Unit
