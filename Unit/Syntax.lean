module

public import Std.Data.HashMap
public import Unit.Level

/-!
# Core syntax

Unit/Syntax.lean -- the deep embedding: the resolved core syntax of the
type theory (port of section 1 of Seg.hs).

A program, a module body and a let are lists of declarations (units):
parameters, definitions, level variables, constraints, modules and records
(segments), instances, locks and directives.

## Main definitions

* `Lv`, `Rel`, `Cs`: universe levels and level constraints.
* `SegKind`, `SplitOn`: what a segment is (module or record) and what a split is on.
* `Exp`, `Decl` and the mutually defined `Arg`, `MExp`, `RecR`, `Branch`, `Label`,
  `Directive`, `Grp`, `Item`: expressions, units (declarations) and groups of units.
* `mkGrp`, `mkItems`: groups indexed by name and id, and the items of a segment body.
* Name helpers (`shortId`, `shortName`, `qualName`, `sumDef`) and the internal
  names of recursive results (`recIdx`, `recSelf`, `recArg`, `recTyArg`, `recMot`, `recFld`).
* Generic traversals: `renameVars` and `unfilledHoles`.
-/

@[expose] public section

namespace Unit

/-- a universe level expression -/
inductive Lv where
  /-- a level variable -/
  | var (x : String)
  /-- the successor level `l+` -/
  | suc (l : Lv)
  /-- the maximum `a \/ b` of two levels -/
  | max (a b : Lv)
  /-- the level zero -/
  | zero
  deriving BEq, Inhabited, Repr

/-- the relation of a level constraint -/
inductive Rel where
  /-- `l = m` -/ | eq /-- `l <= m` -/ | le /-- `l < m` -/ | lt
  deriving BEq, Inhabited, Repr

/-- a level constraint `l rel m` -/
structure Cs where
  /-- the left-hand level -/
  l : Lv
  /-- the relation -/
  rel : Rel
  /-- the right-hand level -/
  m : Lv
  deriving BEq, Inhabited, Repr

/-- A module is a list of units with parameters (its body-less units), used
through instances; never a type.  A record has head parameters and fields;
it is a type, with the constructor `new` and an eliminator. -/
inductive SegKind where
  /-- a module, used through instances -/
  | module
  /-- a record, with its head parameters (given at formation) -/
  | record (hs : List String)
  deriving BEq, Inhabited, Repr

/-- What a split is on: a split with one branch and no recursive results may
be on a record; the filling pass decides. -/
inductive SplitOn where
  /-- not yet known: the filling pass decides -/
  | unknown
  /-- a split on a labelled sum -/
  | data
  /-- a split on a record, with its field names -/
  | record (ls : List String)
  deriving BEq, Inhabited, Repr

/-- an index from names (and ids) to positions in a group -/
abbrev NameIndex := Std.HashMap String Nat

mutual
/-- an argument of a module instance: a term or a level -/
inductive Arg where
  /-- a term argument -/
  | tm (e : Exp)
  /-- a level argument -/
  | lv (l : Lv)

/-- a module expression:  M ,  e.N ,  e[args] -/
inductive MExp where
  /-- a module name `M` -/
  | var (x : String)
  /-- a submodule `e.N` -/
  | sub (m : MExp) (x : String)
  /-- an instance `e[args]` -/
  | app (m : MExp) (as : List Arg)

/-- The recursive results of a branch: for the field at position j, with n
binders when it is a function field, the result named y; for an indexed
family, the indices of the field as terms of the branch. -/
inductive RecR where
  /-- field position j (-1 until the filling pass), binder count n, field indices es,
  result name y -/
  | mk (j n : Int) (es : List Exp) (y : String)

/-- a branch of a split: constructor, pattern variables, recursive results,
body -/
inductive Branch where
  /-- constructor c, pattern variables xs, recursive results rs, body b -/
  | mk (c : String) (xs : List String) (rs : List RecR) (b : Exp)

/-- a label of a sum: its fields and its target indices -/
inductive Label where
  /-- constructor c, its fields tel and its target indices es -/
  | mk (c : String) (tel : List (String × Exp)) (es : List Exp)

/-- the expressions of the core type theory -/
inductive Exp where
  /-- the universe `U l` -/
  | U (l : Lv)
  /-- a variable or a reference to a declaration (by id) -/
  | var (x : String)
  /-- application -/
  | app (a b : Exp)
  /-- typed abstraction `\ (x : a) -> b`; in `\ x -> b` the domain is a hole,
  which the filling pass writes -/
  | lam (x : String) (a b : Exp)
  /-- the dependent product `(x : a) -> b` -/
  | pi (x : String) (a b : Exp)
  /-- a let: a group of units scoping over a body -/
  | letE (g : Grp) (b : Exp)
  /-- a labelled sum: its occurrence id t, its indices ix, and its labels -/
  | sum (t : String) (ix : List (String × Exp)) (cs : List Label)
  /-- a constructor applied to its arguments -/
  | con (c : String) (as : List Exp)
  /-- a split: its occurrence id t, the number k of indices it absorbs (-1: not yet
  known), its branches, and what it is on -/
  | split (t : String) (k : Int) (bs : List Branch) (on : SplitOn)
  /-- the dependent sum `(x : a) * b` -/
  | sig (x : String) (a b : Exp)
  /-- a pair `(a, b)` -/
  | pair (a b : Exp)
  /-- the first projection `a.1` -/
  | fst (a : Exp)
  /-- the second projection `a.2` -/
  | snd (a : Exp)
  /-- the projection `a.l` of a record field -/
  | proj (a : Exp) (l : String)
  /-- the identity type `Id a x y` -/
  | idT (a x y : Exp)
  /-- reflexivity `refl a` -/
  | refl (a : Exp)
  /-- the eliminator `idJ A a C d b p` of the identity type -/
  | idJ (a x c d y p : Exp)
  /-- the level product `[x] a` -/
  | lpi (x : String) (a : Exp)
  /-- level abstraction `<x> a` -/
  | llam (x : String) (a : Exp)
  /-- level application `a @l` -/
  | lapp (a : Exp) (l : Lv)
  /-- the constraint product `[cs] a` -/
  | cpi (cs : List Cs) (a : Exp)
  /-- a member access `M[args].x` -/
  | acc (m : MExp) (x : String)
  /-- a segment as a type, some of its parameters fixed -/
  | segT (m : MExp) (fs : List (String × Arg))
  /-- an element `new M[args]` of a record -/
  | new (m : MExp)
  /-- `a.l` before the filling pass, which turns it into a value, a `mem` or a `proj` -/
  | projU (a : Exp) (l : String)
  /-- `R[ps].d` at the element a: the derived member d (written by the filling pass) -/
  | mem (m : MExp) (as : List Arg) (l : String) (a : Exp)
  /-- a hidden argument, filled before the core sees the term -/
  | hole
  /-- a hole whose filling failed (an error when used) -/
  | unfilled

/-- a unit: a declaration of a program, a module body or a let -/
inductive Decl where
  /-- a definition: id, name, type, body -/
  | defn (i x : String) (a b : Exp)
  /-- a parameter (at top level, a primitive notion): id, name, type -/
  | par (i x : String) (a : Exp)
  /-- a level variable -/
  | lvl (x : String)
  /-- level constraints -/
  | cstr (cs : List Cs)
  /-- a module or a record: its units, and the same units grouped -/
  | mod (i x : String) (k : SegKind) (us : List Decl) (items : Array Item)
  /-- an instance `module x = m`: id, name, module expression -/
  | inst (i x : String) (m : MExp)
  /-- the lock strategy from here on: the ids not unfolded -/
  | lock (ids : List String)
  /-- a directive -/
  | dir (d : Directive)

/-- a checking directive -/
inductive Directive where
  /-- `#normal e`: print the normal form of e -/
  | normal (e : Exp)
  /-- `#type e`: print the type of e -/
  | type (e : Exp)
  /-- `#fails { units }`: the units must fail to check -/
  | fails (us : List Decl)
  /-- `#conv a = b`: a and b must be convertible -/
  | conv (a b : Exp)

/-- a mutual group of definitions (or a single module or instance), with an
index from names and ids to positions -/
inductive Grp where
  /-- the units and the index -/
  | mk (us : Array Decl) (idx : NameIndex)

/-- an item of a segment body: a unit, or a group of consecutive definitions -/
inductive Item where
  /-- a single unit -/
  | one (u : Decl)
  /-- a group -/
  | grp (g : Grp)
end

/-- the default expression is a hole -/
instance : Inhabited Exp := ⟨.hole⟩
/-- the default unit is an empty lock -/
instance : Inhabited Decl := ⟨.lock []⟩
/-- the default group is empty -/
instance : Inhabited Grp := ⟨.mk #[] {}⟩
/-- the default argument is the level zero -/
instance : Inhabited Arg := ⟨.lv .zero⟩
/-- the default module expression is the empty name -/
instance : Inhabited MExp := ⟨.var ""⟩
/-- the default label is empty -/
instance : Inhabited Label := ⟨.mk "" [] []⟩
/-- the default branch is empty with a hole as body -/
instance : Inhabited Branch := ⟨.mk "" [] [] .hole⟩
/-- the default recursive result is empty -/
instance : Inhabited RecR := ⟨.mk 0 0 [] ""⟩
/-- the default item is the default unit -/
instance : Inhabited Item := ⟨.one default⟩

/-- the id of a unit (empty for units without one) -/
def Decl.id : Decl → String
  | .defn i .. => i
  | .mod i .. => i
  | .inst i .. => i
  | .par i .. => i
  | _ => ""

/-- the name of a unit (empty for units without one) -/
def Decl.name : Decl → String
  | .defn _ x .. => x
  | .par _ x _ => x
  | .lvl x => x
  | .mod _ x .. => x
  | .inst _ x _ => x
  | _ => ""

/-- whether a unit is a definition -/
def Decl.isDef : Decl → Bool
  | .defn .. => true
  | _ => false

/-- the units of a group -/
def Grp.units : Grp → Array Decl
  | .mk us _ => us

/-- the index of a group -/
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

/-- the unit of a group with the given name or id -/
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

/-- a module or record unit, with its items computed from its units -/
def Decl.mkMod (i x : String) (k : SegKind) (us : List Decl) : Decl :=
  .mod i x k us (mkItems us)

/-- a let of a list of units -/
def Exp.mkLet (us : List Decl) (b : Exp) : Exp := .letE (mkGrp us) b

/-- the units of a let (none for other expressions) -/
def Exp.letUnits : Exp → List Decl
  | .letE g _ => g.units.toList
  | _ => []

/-- the name of a recursive result -/
def RecR.y : RecR → String | .mk _ _ _ y => y
/-- the field position of a recursive result -/
def RecR.j : RecR → Int | .mk j _ _ _ => j

/-- the names of the recursive results -/
def recNames (rs : List RecR) : List String := rs.map RecR.y

/-- the constructor of a label -/
def Label.c : Label → String | .mk c _ _ => c
/-- the fields of a label -/
def Label.tel : Label → List (String × Exp) | .mk _ t _ => t
/-- the target indices of a label -/
def Label.es : Label → List Exp | .mk _ _ es => es

/-- the constructor of a branch -/
def Branch.c : Branch → String | .mk c _ _ _ => c

/-- the fields and target indices of the constructor c of a sum -/
def conOf (c : String) (cs : List Label) : Option (List (String × Exp) × List Exp) :=
  match cs.find? (·.c == c) with
  | some (.mk _ t es) => some (t, es)
  | none => none

/-- the constructor names of a sum -/
def conNames (cs : List Label) : List String := cs.map Label.c

/-- the pattern variables, recursive results and body of the branch for c -/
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

/-- the separator characters of internal names (occurrence tag and code identity) -/
def isSepChar (c : Char) : Bool := c == '#' || c == '\x00' || c == '\x01'

/-- the printed name: drop the occurrence tag -/
def shortId (i : String) : String := String.ofList (i.toList.takeWhile (fun c => !isSepChar c))

/-- the printed name of a binder: without its code identity -/
def binderName (x : String) : String := String.ofList (x.toList.takeWhile (· != '\x01'))

/-- split a qualified name at its dots -/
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

/-- the internal name of the i-th index of the split t, bound in a branch -/
def recIdx (t : String) (i : Nat) : String := "%ix" ++ toString i ++ "\x01" ++ t
/-- the internal name of the recursive self reference for field j of constructor c of the split t -/
def recSelf (t c : String) (j : Int) : String := "%rec" ++ toString j ++ "\x01" ++ t ++ "/" ++ c
/-- the internal name of the i-th binder of the recursive result for a function field j -/
def recArg (t c : String) (j : Int) (i : Nat) : String :=
  "%y" ++ toString i ++ "\x01" ++ t ++ "/" ++ c ++ "/" ++ toString j
/-- the internal name of the i-th binder of the type of that recursive result
(distinct from the lambda's) -/
def recTyArg (t c : String) (j : Int) (i : Nat) : String :=
  "%z" ++ toString i ++ "\x01" ++ t ++ "/" ++ c ++ "/" ++ toString j
/-- the internal name of the motive in the type of the recursive result for field j -/
def recMot (t c : String) (j : Int) : String := "%mot" ++ toString j ++ "\x01" ++ t ++ "/" ++ c
/-- the internal name of the field j in the type of its recursive result -/
def recFld (t c : String) (j : Int) : String := "%fld" ++ toString j ++ "\x01" ++ t ++ "/" ++ c

/-- the head of an application (through term and level applications) -/
def headE : Exp → Exp
  | .app a _ => headE a
  | .lapp a _ => headE a
  | e => e

/-- the shape of a field of the data type d: `some n` when it is recursive -/
def recShape (d : String) (t : Exp) : Option Nat :=
  match t with
  | .pi _ _ b => (recShape d b).map (· + 1)
  | _ =>
    match headE t with
    | .var i => if i == d then some 0 else none
    | _ => none

------------------------------------------------------------------------
-- Generic traversals

mutual
/-- rename free variables (binders are unique, so no capture) -/
def renameVars (ren : List (String × String)) (e : Exp) : Exp :=
  if ren.isEmpty then e else
  match e with
  | .var x => .var ((ren.lookup x).getD x)
  | .app a b => .app (renameVars ren a) (renameVars ren b)
  | .lam x a b => .lam x (renameVars ren a) (renameVars ren b)
  | .pi x a b => .pi x (renameVars ren a) (renameVars ren b)
  | .letE (.mk ⟨us⟩ _) b => .letE (mkGrp (renameUnits ren us)) (renameVars ren b)
  | .sum i ix cs => .sum i (renameTel ren ix) (renameLabels ren cs)
  | .con c as => .con c (renameExps ren as)
  | .split i k bs on => .split i k (renameBranches ren bs) on
  | .sig x a b => .sig x (renameVars ren a) (renameVars ren b)
  | .pair a b => .pair (renameVars ren a) (renameVars ren b)
  | .fst a => .fst (renameVars ren a)
  | .snd a => .snd (renameVars ren a)
  | .proj a l => .proj (renameVars ren a) l
  | .projU a l => .projU (renameVars ren a) l
  | .idT a x y => .idT (renameVars ren a) (renameVars ren x) (renameVars ren y)
  | .refl a => .refl (renameVars ren a)
  | .idJ a x c d y p => .idJ (renameVars ren a) (renameVars ren x) (renameVars ren c)
      (renameVars ren d) (renameVars ren y) (renameVars ren p)
  | .lpi x a => .lpi x (renameVars ren a)
  | .llam x a => .llam x (renameVars ren a)
  | .lapp a l => .lapp (renameVars ren a) l
  | .cpi cs a => .cpi cs (renameVars ren a)
  | .acc m x => .acc (renameM ren m) x
  | .segT m fs => .segT (renameM ren m) (renameFields ren fs)
  | .new m => .new (renameM ren m)
  | .mem m as x a => .mem (renameM ren m) (renameArgs ren as) x (renameVars ren a)
  | _ => e

/-- `renameVars` on each expression of a list -/
def renameExps (ren : List (String × String)) : List Exp → List Exp
  | [] => []
  | a :: as => renameVars ren a :: renameExps ren as

/-- `renameVars` on the types of a telescope -/
def renameTel (ren : List (String × String)) : List (String × Exp) → List (String × Exp)
  | [] => []
  | (x, a) :: tel => (x, renameVars ren a) :: renameTel ren tel

/-- `renameVars` in the fields and target indices of the labels of a sum -/
def renameLabels (ren : List (String × String)) : List Label → List Label
  | [] => []
  | .mk c tel es :: ls => .mk c (renameTel ren tel) (renameExps ren es) :: renameLabels ren ls

/-- `renameVars` in the indices of recursive results -/
def renameRecRs (ren : List (String × String)) : List RecR → List RecR
  | [] => []
  | .mk j n es y :: rs => .mk j n (renameExps ren es) y :: renameRecRs ren rs

/-- `renameVars` in the recursive results and bodies of the branches of a split -/
def renameBranches (ren : List (String × String)) : List Branch → List Branch
  | [] => []
  | .mk c xs rs b :: bs => .mk c xs (renameRecRs ren rs) (renameVars ren b) :: renameBranches ren bs

/-- rename the free variables of a module argument -/
def renameArg (ren : List (String × String)) : Arg → Arg
  | .tm x => .tm (renameVars ren x)
  | a => a

/-- `renameArg` on each argument of a list -/
def renameArgs (ren : List (String × String)) : List Arg → List Arg
  | [] => []
  | a :: as => renameArg ren a :: renameArgs ren as

/-- `renameArg` on the fixed parameters of a segment type -/
def renameFields (ren : List (String × String)) : List (String × Arg) → List (String × Arg)
  | [] => []
  | (x, a) :: fs => (x, renameArg ren a) :: renameFields ren fs

/-- rename the free variables of the arguments of a module expression -/
def renameM (ren : List (String × String)) : MExp → MExp
  | .var x => .var x
  | .sub n x => .sub (renameM ren n) x
  | .app n as => .app (renameM ren n) (renameArgs ren as)

/-- rename the free variables of a definition -/
def renameUnit (ren : List (String × String)) : Decl → Decl
  | .defn i x a b => .defn i x (renameVars ren a) (renameVars ren b)
  | u => u

/-- `renameUnit` on each unit of a list -/
def renameUnits (ren : List (String × String)) : List Decl → List Decl
  | [] => []
  | u :: us => renameUnit ren u :: renameUnits ren us
end

mutual
/-- the holes of a term whose filling failed become `unfilled` -/
def unfilledHoles (e : Exp) : Exp :=
  match e with
  | .hole => .unfilled
  | .app a b => .app (unfilledHoles a) (unfilledHoles b)
  | .lam x a b => .lam x (unfilledHoles a) (unfilledHoles b)
  | .pi x a b => .pi x (unfilledHoles a) (unfilledHoles b)
  | .letE (.mk ⟨us⟩ _) b => .letE (mkGrp (unfilledUnits us)) (unfilledHoles b)
  | .sum i ix cs => .sum i (unfilledTel ix) (unfilledLabels cs)
  | .con c as => .con c (unfilledExps as)
  | .split i k bs on => .split i k (unfilledBranches bs) on
  | .sig x a b => .sig x (unfilledHoles a) (unfilledHoles b)
  | .pair a b => .pair (unfilledHoles a) (unfilledHoles b)
  | .fst a => .fst (unfilledHoles a)
  | .snd a => .snd (unfilledHoles a)
  | .proj a l => .proj (unfilledHoles a) l
  | .projU a l => .projU (unfilledHoles a) l
  | .idT a x y => .idT (unfilledHoles a) (unfilledHoles x) (unfilledHoles y)
  | .refl a => .refl (unfilledHoles a)
  | .idJ a x c d y p => .idJ (unfilledHoles a) (unfilledHoles x) (unfilledHoles c)
      (unfilledHoles d) (unfilledHoles y) (unfilledHoles p)
  | .lpi x a => .lpi x (unfilledHoles a)
  | .llam x a => .llam x (unfilledHoles a)
  | .lapp a l => .lapp (unfilledHoles a) l
  | .cpi cs a => .cpi cs (unfilledHoles a)
  | .acc m x => .acc (unfilledM m) x
  | .segT m fs => .segT (unfilledM m) (unfilledFields fs)
  | .new m => .new (unfilledM m)
  | .mem m as x a => .mem (unfilledM m) (unfilledArgs as) x (unfilledHoles a)
  | _ => e

/-- `unfilledHoles` on each expression of a list -/
def unfilledExps : List Exp → List Exp
  | [] => []
  | a :: as => unfilledHoles a :: unfilledExps as

/-- `unfilledHoles` on the types of a telescope -/
def unfilledTel : List (String × Exp) → List (String × Exp)
  | [] => []
  | (x, a) :: tel => (x, unfilledHoles a) :: unfilledTel tel

/-- `unfilledHoles` in the fields and target indices of the labels of a sum -/
def unfilledLabels : List Label → List Label
  | [] => []
  | .mk c tel es :: ls => .mk c (unfilledTel tel) (unfilledExps es) :: unfilledLabels ls

/-- `unfilledHoles` in the indices of recursive results -/
def unfilledRecRs : List RecR → List RecR
  | [] => []
  | .mk j n es y :: rs => .mk j n (unfilledExps es) y :: unfilledRecRs rs

/-- `unfilledHoles` in the recursive results and bodies of the branches of a split -/
def unfilledBranches : List Branch → List Branch
  | [] => []
  | .mk c xs rs b :: bs => .mk c xs (unfilledRecRs rs) (unfilledHoles b) :: unfilledBranches bs

/-- `unfilledHoles` on a module argument -/
def unfilledArg : Arg → Arg
  | .tm x => .tm (unfilledHoles x)
  | a => a

/-- `unfilledArg` on each argument of a list -/
def unfilledArgs : List Arg → List Arg
  | [] => []
  | a :: as => unfilledArg a :: unfilledArgs as

/-- `unfilledArg` on the fixed parameters of a segment type -/
def unfilledFields : List (String × Arg) → List (String × Arg)
  | [] => []
  | (x, a) :: fs => (x, unfilledArg a) :: unfilledFields fs

/-- `unfilledHoles` on the arguments of a module expression -/
def unfilledM : MExp → MExp
  | .var x => .var x
  | .sub n x => .sub (unfilledM n) x
  | .app n as => .app (unfilledM n) (unfilledArgs as)

/-- `unfilledHoles` on the type and body of a definition (other units unchanged) -/
def unfilledUnit : Decl → Decl
  | .defn i x a b => .defn i x (unfilledHoles a) (unfilledHoles b)
  | u => u

/-- `unfilledUnit` on each unit of a list -/
def unfilledUnits : List Decl → List Decl
  | [] => []
  | u :: us => unfilledUnit u :: unfilledUnits us
end

end Unit
