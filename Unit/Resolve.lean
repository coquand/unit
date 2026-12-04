module

public import Lean.Data.PersistentHashMap
public import Unit.Raw
public import Unit.Quote

/-!
# The resolver

Unit/Resolve.lean -- the resolver (port of the resolution part of
SegParse.hs).

The resolver turns the raw syntax into the core: it decides what a name is
(variable, definition, level, module, opened member, constructor) from
scope alone, gives every declaration its qualified id, and inserts a hole
at each hidden argument position.  It needs no types.

## Main definitions

* `RS`, `SInfo`, `ModInfo`: the resolver state, what a name in scope is, and
  what is known of a module.
* `resE`, `resTel`, `resM`, `resUnits`: the resolution of expressions,
  telescopes, module expressions and units; `insertHoles` fills the hidden
  argument positions given by the masks (`Pos`).
* `numberUnits`: every let is numbered within its declaration;
  `pathUnits`: splits and sums are named by their path in their definition;
  `binderUnits`: every local binder gets a unique internal name.
* `shadowReport`, `splitReport`, `recordReport`, `positivityReport`: the
  checks of shadowing, of the placement of splits and data types, and of
  strict positivity.
* `resolveProgram`: the whole resolver, from raw units to declarations.
-/

public section

namespace Unit

/-- the kind of a module parameter -/
inductive PKind where
  /-- a term parameter -/
  | tm
  /-- a level parameter -/
  | lv
  deriving BEq, Inhabited, Repr

/-- explicit, hidden, level -/
inductive Pos where
  /-- an explicit argument -/
  | e
  /-- a hidden argument -/
  | h
  /-- a level argument -/
  | l
  deriving BEq, Inhabited, Repr

/-- the argument mask of a telescope: one position per bound name -/
def telMask (tel : List TItem) : List Pos :=
  tel.flatMap fun t => match t with
    | .vars xs _ => xs.map fun _ => Pos.e
    | .varsH xs _ => xs.map fun _ => Pos.h
    | .lvls xs => xs.map fun _ => Pos.l
    | .cs _ => []

/-- what the resolver knows of a module or record -/
inductive ModInfo where
  /-- its parameters with their kinds, its members (with the information of those that are submodules), its qualified path, the argument masks of its members with hidden parameters, and its kind -/
  | mk (params : List (String × PKind)) (members : List (String × Option ModInfo))
      (path : String) (masks : List (String × List Pos)) (kind : SegKind)

instance : Inhabited ModInfo := ⟨.mk [] [] "" [] .module⟩

/-- the parameters of a module, with their kinds -/
def ModInfo.params : ModInfo → List (String × PKind) | .mk p _ _ _ _ => p
/-- the members of a module; a submodule carries its own information -/
def ModInfo.members : ModInfo → List (String × Option ModInfo) | .mk _ m _ _ _ => m
/-- the qualified path of a module -/
def ModInfo.path : ModInfo → String | .mk _ _ p _ _ => p
/-- the argument masks of the members with hidden parameters -/
def ModInfo.masks : ModInfo → List (String × List Pos) | .mk _ _ _ m _ => m
/-- whether this is a module or a record -/
def ModInfo.kind : ModInfo → SegKind | .mk _ _ _ _ k => k
/-- the same module with its parameters supplied -/
def ModInfo.noParams : ModInfo → ModInfo | .mk _ m p ms k => .mk [] m p ms k

/-- whether this is a record (usable as a type) -/
def ModInfo.isRecord (mi : ModInfo) : Bool :=
  match mi.kind with
  | .record _ => true
  | .module => false

/-- `record` or `module`, for messages -/
def ModInfo.kindWord (mi : ModInfo) : String := if mi.isRecord then "record" else "module"

/-- the error for a module used as a type -/
def ModInfo.notRecord (mi : ModInfo) : String :=
  mi.path ++ " is a module; declare it with `record` to use it as a type"

/-- what a name in scope is -/
inductive SInfo where
  /-- a term variable -/
  | var
  /-- a level variable -/
  | lvl
  /-- a definition, with its qualified id -/
  | defn (i : String)
  /-- a module or record, with its qualified id and information -/
  | mod (i : String) (mi : ModInfo)
  /-- a variable whose type is a record, for `open c` -/
  | varS (mi : ModInfo)
  /-- a field reached by opening the element variable `c` -/
  | field (c : String)
  /-- a member of the opened module expression `m` with path `p`; a submodule carries its information -/
  | opened (m : MExp) (p : String) (mi : Option ModInfo)

instance : Inhabited SInfo := ⟨.var⟩

/-- persistent hash maps -/
abbrev PMap := Lean.PersistentHashMap

/-- the state of the resolver: the scope and the context of the current declaration -/
structure RS where
  /-- the bindings in scope, the latest first -/
  scope : List (String × SInfo) := []
  /-- the length of `scope` -/
  scopeLen : Nat := 0
  /-- the constructors of the program, with their numbers of explicit fields -/
  labels : List (String × Nat) := []
  /-- the names of the constructors -/
  labelSet : Std.HashSet String := {}
  /-- the qualified prefix of the current module or definition -/
  path : String := ""
  /-- the ids of the definitions currently made opaque -/
  locks : List String := []
  /-- the scope as a map: the binding of each name that is visible -/
  scopeM : PMap String SInfo := {}
  /-- the argument masks of the names in scope (empty when without hidden parameters) -/
  masksM : PMap String (List Pos) := {}
  /-- survey mode: modules are accepted where records are expected -/
  survey : Bool := false
  /-- the constructors of the indexed families, if there are any -/
  ixLabels : Option (List String) := none

instance : Inhabited RS := ⟨{}⟩

/-- the binding of a name in scope -/
def RS.look (rs : RS) (x : String) : Option SInfo := rs.scopeM.find? x

/-- the first binding of a name in xs wins -/
def RS.bind (rs : RS) (xs : List (String × SInfo)) : RS :=
  let sm := xs.reverse.foldl (fun m (x, s) => m.insert x s) rs.scopeM
  let mm := xs.reverse.foldl (fun m (x, _) => m.insert x []) rs.masksM
  { rs with scope := xs ++ rs.scope, scopeLen := rs.scopeLen + xs.length, scopeM := sm, masksM := mm }

/-- records the argument masks of names that have hidden parameters -/
def RS.withMasks (rs : RS) (ms : List (String × List Pos)) : RS :=
  let ms' := ms.filter fun (_, ps) => ps.contains .h
  { rs with masksM := ms'.reverse.foldl (fun m (x, ps) => m.insert x ps) rs.masksM }

/-- the resolution monad: failure with a message -/
abbrev Rz := Except String

/-- fails if a name occurs twice in the list -/
def dupCheck : List String → Rz Unit
  | [] => pure ()
  | x :: xs => if xs.contains x then throw ("the name " ++ x ++ " is declared twice") else dupCheck xs

/-- fails if a name is already declared (no shadowing), except opened members and fields, which may be shadowed -/
def fresh (rs : RS) (x : String) : Rz Unit :=
  match rs.look x with
  | some (.opened ..) => pure ()
  | some (.field _) => pure ()
  | some _ => throw ("the name " ++ x ++ " is already declared (no shadowing)")
  | none => pure ()

/-- the names bound by a telescope -/
def telNames (tel : List TItem) : List String :=
  tel.flatMap fun t => match t with
    | .vars ys _ => ys
    | .varsH ys _ => ys
    | .lvls ys => ys
    | .cs _ => []

/-- the names of a telescope (except `_`) are fresh and distinct -/
def freshTel (rs : RS) (tel : List TItem) : Rz Unit := do
  let xs := (telNames tel).filter (· != "_")
  xs.forM (fresh rs)
  dupCheck xs

/-- resolves a raw expression as a level -/
partial def resLv (rs : RS) (r : R) : Rz Lv :=
  match r with
  | .var x => match rs.look x with
    | some .lvl => pure (.var x)
    | _ => throw ("not a level variable: " ++ x)
  | .suc a => (resLv rs a).map .suc
  | .max a b => do pure (.max (← resLv rs a) (← resLv rs b))
  | _ => throw ("not a level: " ++ r.show)

/-- resolves a constraint between levels -/
def resCs (rs : RS) : RCs → Rz Cs
  | .mk l rel m => do pure ⟨← resLv rs l, rel, ← resLv rs m⟩

/-- a resolved binder of a telescope -/
inductive Bind where
  /-- a term variable with its type -/
  | var (x : String) (a : Exp)
  /-- a level variable -/
  | lvl (x : String)
  /-- constraints between levels -/
  | cs (cs : List Cs)

/-- the product over a list of binders -/
def piB (bs : List Bind) (b : Exp) : Exp :=
  bs.foldr (fun bd e => match bd with
    | .var x a => .pi x a e
    | .lvl x => .lpi x e
    | .cs cs => .cpi cs e) b

/-- the abstraction over a list of binders (constraints bind nothing) -/
def lamB (bs : List Bind) (b : Exp) : Exp :=
  bs.foldr (fun bd e => match bd with
    | .var x _ => .lam x e
    | .lvl x => .llam x e
    | .cs _ => e) b

/-- whether a raw expression is a name or a dotted name, the heads that can have a mask -/
def isHeadR : R → Bool
  | .var _ | .dot .. => true
  | _ => false

/-- whether an argument is a hidden one `{..}` -/
def isHidR : (R ⊕ R) → Bool
  | .inl (.hid _) => true
  | _ => false

/-- the head of a raw application and its term (left) and level (right) arguments -/
def spineL (r : R) (as : List (R ⊕ R)) : R × List (R ⊕ R) :=
  match r with
  | .app a b => spineL a (.inl b :: as)
  | .lapp a l => spineL a (.inr l :: as)
  | _ => (r, as)

/-- the head of a raw application and its term arguments -/
def spineR (r : R) (as : List R) : R × List R :=
  match r with
  | .app a b => spineR a (b :: as)
  | _ => (r, as)

/-- the constructors declared by data units, with their numbers of explicit fields -/
def labelsOf (us : List RUnit) : List (String × Nat) :=
  us.flatMap fun u => match u with
    | .data _ _ _ _ ls => ls.map fun (c, tel, _) =>
      (c, (tel.map fun t => match t with | .vars xs _ => xs.length | _ => 0).sum)
    | _ => []

/-- the leading products of a resolved type: the indices of an annotation -/
def piTel : Exp → List (String × Exp)
  | .pi y a b => (y, a) :: piTel b
  | _ => []

/-- the head of a resolved application and its term (left) and level (right) arguments -/
def expSpine (e : Exp) (acc : List (Exp ⊕ Lv)) : Exp × List (Exp ⊕ Lv) :=
  match e with
  | .app a b => expSpine a (.inl b :: acc)
  | .lapp a l => expSpine a (.inr l :: acc)
  | _ => (e, acc)

/-- the target  D ps es  of a constructor: its k index expressions -/
def targetIdx (x i : String) (bs : List Bind) (k : Nat) (c : String) (tg : Exp) : Rz (List Exp) := do
  let bad := "the target of " ++ c ++ " must be " ++ x ++ " applied to its parameters and its indices"
  let ps : List (String ⊕ String) := bs.filterMap fun b => match b with
    | .var y _ => some (.inl y)
    | .lvl y => some (.inr y)
    | .cs _ => none
  let toP : (Exp ⊕ Lv) → (String ⊕ String) := fun a => match a with
    | .inl (.var y) => .inl y
    | .inr (.var y) => .inr y
    | _ => .inl "?"
  match expSpine tg [] with
  | (.var h, as) =>
    if h != i then throw bad
    else if as.length != ps.length + k then
      throw ("the target of " ++ c ++ " applies " ++ x ++ " to " ++ toString as.length
        ++ " arguments: its " ++ toString ps.length ++ " parameters and "
        ++ toString k ++ " indices are expected")
    else if (as.take ps.length).map toP != ps then
      throw ("the target of " ++ c ++ ": " ++ x ++ " is not applied to exactly its parameters (they are uniform)")
    else (as.drop ps.length).mapM fun a => match a with
      | .inl e => pure e
      | .inr _ => throw ("the target of " ++ c ++ ": an index is a term, not a level")
  | _ => throw bad

mutual
/-- the constructor lists of the indexed families declared in units -/
partial def ixGo (us : List RUnit) : List (List String) := us.flatMap ixOne
/-- the constructor lists of the indexed families declared in a unit -/
partial def ixOne (u : RUnit) : List (List String) :=
  match u with
  | .data _ _ _ (some t) ls =>
    match t with
    | .pi .. | .arr .. => [ls.map (·.1)]
    | _ => []
  | .defn _ _ _ _ (some (.mk e ws)) => ixGo ws ++ ixInR e
  | .module _ _ _ us => ixGo us
  | .fails us => ixGo us
  | _ => []
/-- the constructor lists of the indexed families declared in a raw expression -/
partial def ixInR (e : R) : List (List String) :=
  match e with
  | .letE us b => ixGo us ++ ixInR b
  | .split _ bs => bs.flatMap fun (_, _, _, .mk b ws) => ixGo ws ++ ixInR b
  | .lam _ b => ixInR b
  | .app a b => ixInR a ++ ixInR b
  | _ => []
end

/-- the constructors of all the indexed families of the program, if there are any -/
def ixLabels (rus : List RUnit) : Option (List String) :=
  match ixGo rus with
  | [] => none
  | ds => some ds.flatten

mutual
/-- the constructors declared in units, also in modules, lets and wheres -/
partial def allLabels (us : List RUnit) : List (String × Nat) := us.flatMap alGo
/-- the constructors declared in a unit -/
partial def alGo (u : RUnit) : List (String × Nat) :=
  match u with
  | .data .. => labelsOf [u]
  | .defn _ _ _ _ (some (.mk e ws)) => allLabels ws ++ alInR e
  | .module _ _ _ us => allLabels us
  | .fails us => allLabels us
  | _ => []
/-- the constructors declared in a raw expression -/
partial def alInR (e : R) : List (String × Nat) :=
  match e with
  | .letE us b => allLabels us ++ alInR b
  | .split _ bs => bs.flatMap fun (_, _, _, .mk b ws) => allLabels ws ++ alInR b
  | .lam _ b => alInR b
  | .app a b => alInR a ++ alInR b
  | _ => []
end

/-- the units that may not occur in a record -/
def notInRecord : RUnit → Bool
  | .module .. | .modInst .. | .level _ | .cstr _ | .importU _ => true
  | _ => false

/-- the constructor of a record:  mkM (params) (fields) : M[params] = new M[params, fields] -/
def recordCon (x : String) (tel : List TItem) (body : List RUnit) : Option RUnit :=
  let fields := body.filterMap fun u => match u with
    | .defn _ y ftel a none => some (y, if ftel.isEmpty then a else R.pi ftel a)
    | _ => none
  let bad := fun (u : RUnit) => match u with
    | .defn _ _ ftel _ none => ftel.any fun t => match t with | .varsH .. => true | _ => false
    | .level _ | .cstr _ => true
    | _ => false
  if fields.isEmpty || body.any bad then none else
  let params := telNames (tel.filter fun t => match t with | .cs _ => false | _ => true)
  let pos := fun (y : String) => ((none : Option String), R.var y)
  let resTy := if params.isEmpty then R.var x else R.inst (.var x) (params.map pos)
  some (.defn 0 ("mk" ++ x) (tel ++ fields.map fun (y, a) => TItem.vars [y] a) resTy
    (some (.mk (.new (.inst (.var x) ((params ++ fields.map (·.1)).map pos))) [])))

/-- the names a unit declares -/
def definedNames : RUnit → List String
  | .defn _ y .. => [y]
  | .data _ y .. => [y]
  | .module _ y .. => [y]
  | .modInst y _ => [y]
  | _ => []

/-- the name of a definition or data type, for messages -/
def unitNm : RUnit → String
  | .defn _ x .. => x
  | .data _ x .. => x
  | _ => "?"

/-- the kind of a declaration that is a parameter -/
def paramKind : Decl → Option PKind
  | .par .. => some .tm
  | .lvl _ => some .lv
  | _ => none

/-- the members a module body added to the scope -/
def membersOf (after before : RS) : List (String × Option ModInfo) :=
  (after.scope.take (after.scopeLen - before.scopeLen)).filterMap fun (x, s) =>
    match s with
    | .var | .varS _ | .defn _ => some (x, none)
    | .mod _ mi => some (x, some mi)
    | _ => none

mutual

/-- a variable of segment type remembers the segment, for  open c -/
partial def varInfo (rs : RS) (a : R) : SInfo :=
  let rec segInfo (r : R) : Option ModInfo :=
    match r with
    | .var _ | .dot .. => match resM rs r with
      | .ok (_, mi) => some mi
      | .error _ => none
    | .inst h _ => segInfo h
    | _ => none
  match segInfo a with
  | some mi => .varS mi
  | none => .var

/-- resolves a telescope: its binders and the state with them in scope -/
partial def resTel (rs : RS) (tel : List TItem) : Rz (List Bind × RS) :=
  match tel with
  | [] => pure ([], rs)
  | t :: ts => match t with
    | .vars xs a => do
      let a' ← resE rs a
      let (bs, rs') ← resTel (rs.bind (xs.map fun x => (x, varInfo rs a))) ts
      pure (xs.map (Bind.var · a') ++ bs, rs')
    | .varsH xs a => resTel rs (.vars xs a :: ts)
    | .lvls xs => do
      let (bs, rs') ← resTel (rs.bind (xs.map fun x => (x, SInfo.lvl))) ts
      pure (xs.map Bind.lvl ++ bs, rs')
    | .cs cs => do
      let cs' ← cs.mapM (resCs rs)
      let (bs, rs') ← resTel rs ts
      pure (.cs cs' :: bs, rs')

/-- resolves a module expression: a name, a dotted name or an instantiation `M[..]` -/
partial def resM (rs : RS) (r : R) : Rz (MExp × ModInfo) :=
  match r with
  | .var x => match rs.look x with
    | some (.mod i mi) => pure (.var i, mi)
    | some (.opened m _ (some mi)) => pure (.sub m x, mi)
    | _ => throw ("not a module: " ++ x)
  | .dot a x => do
    let (m, mi) ← resM rs a
    if !mi.params.isEmpty then throw ("module " ++ mi.path ++ " needs arguments")
    match mi.members.lookup x with
    | some (some mi') => pure (.sub m x, mi')
    | _ => throw ("no submodule " ++ x ++ " in " ++ mi.path)
  | .inst a as => do
    let (m, mi) ← resM rs a
    let fs ← resArgs rs mi as
    let ps := mi.params
    match ps.filter (fun (x, _) => !(fs.map (·.1)).contains x) with
    | [] => pure (.app m (ps.filterMap fun (x, _) => fs.lookup x), mi.noParams)
    | missing => throw (mi.kindWord ++ " " ++ mi.path ++ ": no argument for "
        ++ " ".intercalate (missing.map (·.1)))
  | _ => throw ("not a module expression: " ++ r.show)

/-- resolves the arguments of `M[..]` (positional, then named) against the parameters of `M` -/
partial def resArgs (rs : RS) (mi : ModInfo) (as : List (Option String × R)) : Rz (List (String × Arg)) := do
  let ps := mi.params
  let pos := as.takeWhile (·.1.isNone)
  let named := as.dropWhile (·.1.isNone)
  if pos.length > ps.length then throw (mi.kindWord ++ " " ++ mi.path ++ ": too many arguments")
  let posNamed := (ps.map (·.1)).zip (pos.map (·.2))
  let named' ← named.mapM fun (n, e) => match n with
    | some x => pure (x, e)
    | none => throw "positional argument after a named one"
  let all' := posNamed ++ named'
  dupCheck (all'.map (·.1))
  all'.mapM fun (x, e) => match ps.lookup x with
    | some .tm => do pure (x, Arg.tm (← resE rs e))
    | some .lv => do pure (x, Arg.lv (← resLv rs e))
    | none => throw (mi.kindWord ++ " " ++ mi.path ++ " has no parameter " ++ x)

/-- resolves the head of an instantiation as a module -/
partial def resHead (rs : RS) (r : R) : Rz (MExp × ModInfo) :=
  match r with
  | .var _ | .dot .. => resM rs r
  | _ => throw "not a segment"

/-- the argument mask of a head name: a local declaration or a member -/
partial def headMask (rs : RS) (h : R) : List Pos :=
  match h with
  | .var x => (rs.masksM.find? x).getD []
  | .dot a l =>
    match resM rs a with
    | .ok (_, mi) => (mi.masks.lookup l).getD []
    | .error _ =>
      match a with
      | .var c => match rs.look c with
        | some (.varS mi) => (mi.masks.lookup l).getD []
        | _ => []
      | _ => []
  | _ => []

/-- resolves an expression, inserting holes at its hidden argument positions -/
partial def resE (rs : RS) (r : R) : Rz Exp :=
  let (h, as) := spineL r []
  if !as.isEmpty || isHeadR h then
    let ps := headMask rs h
    if ps.contains .h || as.any isHidR then do
      let h' ← resE0 rs h
      insertHoles rs h' ps as
    else resE0 rs r
  else resE0 rs r

/-- applies a resolved head to its arguments following the mask; a hole at each hidden position without an argument `{..}` -/
partial def insertHoles (rs : RS) (acc : Exp) (ps : List Pos) (as : List (R ⊕ R)) : Rz Exp :=
  let plain := fun (e : R) => match e with
    | .hid _ => throw "a hidden argument {..} where the declaration has an explicit one"
    | _ => resE rs e
  match ps, as with
  | .h :: ps, .inl (.hid e) :: as => do insertHoles rs (.app acc (← resE rs e)) ps as
  | .h :: ps, as => insertHoles rs (.app acc .hole) ps as
  | .e :: ps, .inl e :: as => do insertHoles rs (.app acc (← plain e)) ps as
  | .l :: ps, .inr l :: as => do insertHoles rs (.lapp acc (← resLv rs l)) ps as
  | [], as => as.foldlM (fun acc a => match a with
      | .inl e => do pure (Exp.app acc (← plain e))
      | .inr l => do pure (Exp.lapp acc (← resLv rs l))) acc
  | _, [] => pure acc
  | .l :: _, .inl _ :: _ => throw "a level argument (@l) is expected here"
  | .e :: _, .inr _ :: _ => throw "a term argument is expected here, not a level"

/-- whether a raw expression resolves as a module expression -/
partial def isModExp (rs : RS) (r : R) : Bool :=
  match resM rs r with
  | .ok _ => true
  | .error _ => false

/-- resolves an expression without inserting holes at its head -/
partial def resE0 (rs : RS) (r : R) : Rz Exp :=
  let asType := fun (mi : ModInfo) (e : Exp) =>
    if mi.isRecord || rs.survey then pure e else throw mi.notRecord
  let recordHead : R → Option ModInfo := fun a =>
    match a with
    | .inst h _ => match resHead rs h with
      | .ok (_, mi) => if mi.isRecord then some mi else none
      | .error _ => none
    | .var _ | .dot .. => match resM rs a with
      | .ok (_, mi) => if mi.isRecord then some mi else none
      | .error _ => none
    | _ => none
  let conCase : Option (Rz Exp) :=
    match spineR r [] with
    | (.var x, as) =>
      if (rs.look x).isNone && rs.labels.contains (x, as.length) then
        some ((as.mapM (resE rs)).map (.con x))
      else none
    | _ => none
  match conCase with
  | some res => res
  | none =>
  match r with
  | .var x => match rs.look x with
    | some .var => pure (.var x)
    | some (.defn i) => pure (.var i)
    | some .lvl => throw ("level variable used as a term: " ++ x)
    | some (.varS _) => pure (.var x)
    | some (.field c) => pure (.projU (.var c) x)
    | some (.mod i mi) => asType mi (.segT (.var i) [])
    | some (.opened m _ none) => pure (.acc m x)
    | some (.opened m _ (some mi)) => asType mi (.segT (.sub m x) [])
    | none =>
      if rs.labels.contains (x, 0) then pure (.con x [])
      else if rs.labelSet.contains x then
        throw ("constructor " ++ x ++ " applied to the wrong number of arguments")
      else throw ("not in scope: " ++ x)
  | .U l => (resLv rs l).map .U
  | .app a b => do pure (.app (← resE rs a) (← resE rs b))
  | .lapp a l => do pure (.lapp (← resE rs a) (← resLv rs l))
  | .lam xs b => do
    let b' ← resE (rs.bind (xs.map (·, SInfo.var))) b
    pure (xs.foldr Exp.lam b')
  | .llam xs b => do
    let b' ← resE (rs.bind (xs.map (·, SInfo.lvl))) b
    pure (xs.foldr Exp.llam b')
  | .lpi xs b => do
    let b' ← resE (rs.bind (xs.map (·, SInfo.lvl))) b
    pure (xs.foldr Exp.lpi b')
  | .cpi cs b => do
    let cs' ← cs.mapM (resCs rs)
    pure (.cpi cs' (← resE rs b))
  | .pi tel b => do
    let (bs, rs') ← resTel rs tel
    pure (piB bs (← resE rs' b))
  | .arr a b => do pure (.pi "_" (← resE rs a) (← resE rs b))
  | .sig tel b => do
    let (bs, rs') ← resTel rs tel
    let b' ← resE rs' b
    bs.foldrM (fun bd acc => match bd with
      | .var x a => pure (Exp.sig x a acc)
      | _ => throw "only term binders in a Sigma") b'
  | .times a b => do pure (.sig "_" (← resE rs a) (← resE rs b))
  | .letE us b => do
    let (us', rs') ← resLocal rs us
    pure (Exp.mkLet us' (← resE rs' b))
  | .tuple es => do
    let es' ← es.mapM (resE rs)
    match es'.reverse with
    | [] => throw "empty tuple"
    | l :: init => pure (init.foldl (fun acc e => Exp.pair e acc) l)
  | .fst a => (resE rs a).map .fst
  | .snd a => (resE rs a).map .snd
  | .dot a l =>
    if isModExp rs a then do
      let (m, mi) ← resM rs a
      if mi.isRecord then throw ("the member " ++ l ++ " of the record " ++ mi.path
        ++ " is reached through an element, not through the record")
      if !mi.params.isEmpty then throw ("module " ++ mi.path ++ " needs arguments")
      match mi.members.lookup l with
      | some none => pure (.acc m l)
      | some (some mi') => asType mi' (.segT (.sub m l) [])
      | none => throw ("no member " ++ l ++ " in module " ++ mi.path)
    else match recordHead a with
      | some mi => throw ("the member " ++ l ++ " of the record " ++ mi.path
          ++ " is reached through an element, not through the record")
      | none => do pure (.projU (← resE rs a) l)
  | .inst a as => do
    let (m, mi) ← resHead rs a
    if !(mi.isRecord || rs.survey) then
      match resM rs r with
      | .error e => throw e
      | .ok _ => throw mi.notRecord
    let fs ← resArgs rs mi as
    pure (.segT m fs)
  | .new a => do
    let (m, mi) ← resM rs a
    if !(mi.isRecord || rs.survey) then throw ("new " ++ mi.path ++ ": " ++ mi.notRecord)
    if !mi.params.isEmpty then throw ("new " ++ mi.path ++ ": arguments missing")
    pure (.new m)
  | .split o bs => do
    dupCheck (bs.map (·.1))
    let bs' ← bs.mapM fun (c, xs, ys, b) => do
      dupCheck ((xs ++ ys).filter (· != "_"))
      let b' ← resBody (rs.bind ((xs ++ ys).map (·, SInfo.var))) b
      pure (Branch.mk c xs (ys.map fun y => RecR.mk (-1) (-1) [] y) b')
    let ls := bs.map (·.1)
    let k : Int := match rs.ixLabels with
      | some ixl => if ls.isEmpty || ls.any ixl.contains then -1 else 0
      | none => 0
    let on := match bs with
      | [(_, _, [], _)] => SplitOn.unknown
      | _ => SplitOn.data
    pure (.split (rs.path ++ "split#" ++ toString o) k bs' on)
  | .idT a x y => do pure (.idT (← resE rs a) (← resE rs x) (← resE rs y))
  | .refl a => (resE rs a).map .refl
  | .idJ a x c d y p => do
    pure (.idJ (← resE rs a) (← resE rs x) (← resE rs c) (← resE rs d) (← resE rs y) (← resE rs p))
  | .hid _ => throw "a hidden argument {..} applied to a name without hidden parameters"
  | .hole => pure .hole
  | .suc _ => throw "a level used as a term"
  | .max .. => throw "a level used as a term"

/-- resolves a body with its where block -/
partial def resBody (rs : RS) (b : RBody) : Rz Exp :=
  match b with
  | .mk e [] => resE rs e
  | .mk e us => do
    let (us', rs') ← resLocal rs us
    pure (Exp.mkLet us' (← resE rs' e))

/-- a let / where block: definitions only, one mutual group -/
partial def resLocal (rs : RS) (us : List RUnit) : Rz (List Decl × RS) := do
  let names := us.filterMap fun u => match u with
    | .defn _ x .. => some x
    | .data _ x .. => some x
    | _ => none
  if us.length != names.length then throw "only definitions may appear in a let or where block"
  let newLabels := labelsOf us
  sequentialDefs { rs with labels := rs.labels ++ newLabels,
                           labelSet := newLabels.foldl (fun s (c, _) => s.insert c) rs.labelSet }
    true (fun o x => rs.path ++ x ++ "#" ++ toString o) us

/-- resolves definitions in order, each in scope of the next -/
partial def sequentialDefs (rs0 : RS) (local_ : Bool) (idOf : Nat → String → String) (us : List RUnit) :
    Rz (List Decl × RS) := do
  let mut r := rs0
  let mut acc : Array Decl := #[]
  for v in us do
    let (x, i, m) := match v with
      | .defn o y tel _ _ => (y, idOf o y, telMask tel)
      | .data o y .. => (y, idOf o y, [])
      | _ => ("", "", [])
    let v' ← resDef r local_ v
    acc := acc.push v'
    r := (r.bind [(x, .defn i)]).withMasks [(x, m)]
  return (acc.toList, r)

/-- resolves a definition, with its name in the error message -/
partial def resDef (rs : RS) (local_ : Bool) (u : RUnit) : Rz Decl :=
  match resDef' rs local_ u with
  | .ok d => pure d
  | .error m => throw ("in " ++ rs.path ++ unitNm u ++ ": " ++ m)

/-- resolves a definition or a data type -/
partial def resDef' (rs : RS) (local_ : Bool) (u : RUnit) : Rz Decl :=
  let idOf := fun (x : String) (o : Nat) => rs.path ++ x ++ (if local_ then "#" ++ toString o else "")
  let rec nameSplit (i : String) (e : Exp) : Exp :=
    match e with
    | .split _ k bs on => .split i k bs on
    | .letE g b => .letE g (nameSplit i b)
    | _ => e
  match u with
  | .defn o x tel a mb => do
    let (bs, rs1) ← resTel rs tel
    let a' ← resE rs1 a
    let i := idOf x o
    match mb with
    | none => throw ("a definition without a body in a let: " ++ x)
    | some b => do
      let b' ← resBody { rs1 with path := i ++ "/" } b
      pure (.defn i x (piB bs a') (lamB bs (nameSplit i b')))
  | .data o x tel ty ls => do
    dupCheck (ls.map (·.1))
    let (bs, rs1) ← resTel rs tel
    let ty' ← match ty with
      | none => pure (Exp.U .zero)
      | some t => resE rs1 t
    let ix := (piTel ty').zipIdx.map fun ((y, a), n) =>
      (if y == "_" then "%ix" ++ toString (n + 1) else y, a)
    let k := ix.length
    let i := idOf x o
    let rsF := rs1.bind [(x, .defn i)]
    let ixNames := ((piTel ty').map (·.1)).filter (· != "_")
    let chk : Rz Unit := do
      ixNames.forM (fresh rsF)
      dupCheck ixNames
    match chk with
    | .error m => throw ("in the indices of " ++ x ++ ": " ++ m)
    | .ok () => pure ()
    let ls' ← ls.mapM fun (c, ctel, mt) => do
      freshTel rsF ctel
      let (cbs, rsC) ← resTel rsF ctel
      let tel' ← cbs.mapM fun bd => match bd with
        | .var y a => pure (y, a)
        | _ => throw "only term binders in a constructor"
      let es : List Exp ← match mt with
        | none =>
          if k == 0 then pure []
          else throw ("the constructor " ++ c ++ " of the indexed family " ++ x
            ++ " needs its target:  " ++ c ++ " .. : " ++ x ++ " ps es")
        | some tg =>
          if k == 0 then
            throw ("the constructor " ++ c ++ " has a target, but " ++ x ++ " has no indices")
          else do
            let tg' ← resE rsC tg
            targetIdx x i bs k c tg'
      pure (Label.mk c tel' es)
    pure (.defn i x (piB bs ty') (lamB bs ((ix.map (·.1)).foldr Exp.lam (.sum i ix ls'))))
  | _ => throw "not a definition"

/-- the id of the definition named in `opaque` or `transparent` -/
partial def lockId (rs : RS) (e : R) : Rz String :=
  let rec withArgs (r : R) : Bool :=
    match r with
    | .inst .. => true
    | .dot b _ => withArgs b
    | _ => false
  let rec lockMod (r : R) : Rz ModInfo :=
    match r with
    | .dot b y => do
      let mi ← lockMod b
      match mi.members.lookup y with
      | some (some mi') => pure mi'
      | _ => throw ("opaque/transparent: no submodule " ++ y ++ " in " ++ mi.path)
    | _ => (resM rs r).map (·.2)
  match e with
  | .var x => match rs.look x with
    | some (.defn i) => pure i
    | some (.opened _ p none) => pure (p ++ "." ++ x)
    | _ => throw ("opaque/transparent: not a definition: " ++ x)
  | .dot a x =>
    if withArgs a then
      throw ("opaque/transparent: a lock belongs to a declaration, not to an instance: write "
        ++ "it without the arguments (M.x for M[..].x): " ++ x)
    else do
      let mi ← lockMod a
      match mi.members.lookup x with
      | some none => pure (mi.path ++ "." ++ x)
      | _ => throw ("opaque/transparent: no definition " ++ x ++ " in " ++ mi.path)
  | _ => throw "opaque/transparent: expected a name"

/-- the units of a module body or of the program, in order -/
partial def resUnits (rs : RS) (us0 : List RUnit) (n : Nat) : Rz (List Decl × RS) :=
  match us0 with
  | [] => pure ([], rs)
  | u :: us =>
    let directive := fun (me : Rz Directive) => do
      let d ← me
      let (us', rs') ← resUnits rs us n
      pure (Decl.dir d :: us', rs')
    let lockCmd := fun (e : R) (f : String → List String → List String) => do
      let i ← lockId rs e
      let s := f i rs.locks
      let (us', rs') ← resUnits { rs with locks := s } us n
      pure (Decl.lock s :: us', rs')
    match u with
    | .level xs => do
      xs.forM (fresh rs)
      let (us', rs') ← resUnits (rs.bind (xs.map (·, SInfo.lvl))) us n
      pure (xs.map Decl.lvl ++ us', rs')
    | .cstr cs => do
      let cs' ← cs.mapM (resCs rs)
      let (us', rs') ← resUnits rs us n
      pure (.cstr cs' :: us', rs')
    | .defn _ x tel a none => do
      fresh rs x
      let (bs, rs1) ← resTel rs tel
      let a' ← resE rs1 a
      let info := if tel.isEmpty then varInfo rs a else .var
      let (us', rs') ← resUnits ((rs.bind [(x, info)]).withMasks [(x, telMask tel)]) us n
      pure (.par (rs.path ++ x) x (piB bs a') :: us', rs')
    | .module isRec x tel body => do
      fresh rs x
      if isRec && body.any notInRecord then
        throw ("the record " ++ x ++ " may contain only fields, definitions and opens (no module, record, level or constraint)")
      let rsIn := { rs with path := rs.path ++ x ++ "." }
      match freshTel rs tel with
      | .error m => throw ("in the head of " ++ x ++ ": " ++ m)
      | .ok () => pure ()
      let (bs, rsTel) ← resTel rsIn tel
      let varOf := fun (y : String) => (rsTel.scopeM.find? y).getD .var
      let headUnits := bs.map fun bd => match bd with
        | .var y a => Decl.par (rsIn.path ++ y) y a
        | .lvl y => Decl.lvl y
        | .cs cs => Decl.cstr cs
      let rsHead := rsIn.bind (bs.flatMap fun bd => match bd with
        | .var y _ => [(y, varOf y)]
        | .lvl y => [(y, SInfo.lvl)]
        | .cs _ => [])
      let (bodyUnits, rsBody) ← resUnits rsHead body 0
      let all' := headUnits ++ bodyUnits
      let mems := membersOf rsBody rsHead
      let heads := SegKind.record (headUnits.filterMap fun v =>
        match paramKind v with | some _ => some v.name | none => none)
      let kind := if isRec then heads else .module
      let ukind := if rs.survey then heads else kind
      let mi := ModInfo.mk (all'.filterMap fun v => (paramKind v).map (v.name, ·))
        (mems ++ headUnits.filterMap fun v => match v with
          | .par .. => some (v.name, none)
          | _ => none)
        (rs.path ++ x)
        (mems.filterMap fun (y, _) => match rsBody.masksM.find? y with
          | some ps => if ps.contains .h then some (y, ps) else none
          | none => none)
        kind
      let rsAfter := { (rs.bind [(x, .mod (rs.path ++ x) mi)]) with locks := rsBody.locks }
      let us2 := match recordCon x tel body with
        | some c@(.defn _ mk ..) =>
          if isRec && !(us.flatMap definedNames).contains mk
            && (match resUnits rsAfter [c] n with | .ok _ => true | .error _ => false)
          then c :: us else us
        | _ => us
      let (us', rs') ← resUnits rsAfter us2 n
      pure (Decl.mkMod (rs.path ++ x) x ukind all' :: us', rs')
    | .modInst x e => do
      fresh rs x
      match e with
      | .inst h _ => match resHead rs h with
        | .ok (_, mi) => if mi.isRecord then
            throw ("module " ++ x ++ " = " ++ mi.path ++ "[..]: a record is not a module")
        | .error _ => pure ()
      | _ => pure ()
      let (m, mi) ← resM rs e
      let recArgs := match m with
        | .app .. => mi.isRecord
        | _ => false
      if recArgs then throw ("module " ++ x ++ " = " ++ mi.path ++ "[..]: a record is not a module")
      if !mi.params.isEmpty && !mi.isRecord then throw ("module " ++ mi.path ++ " needs arguments")
      let (us', rs') ← resUnits (rs.bind [(x, .mod (rs.path ++ x) mi)]) us n
      pure (.inst (rs.path ++ x) x m :: us', rs')
    | .openU o e =>
      let varCase : Option ModInfo := match e with
        | .var c => match rs.look c with
          | some (.varS mi) => some mi
          | _ => none
        | _ => none
      match varCase with
      | some mi =>
        let opened := mi.members.filterMap fun (y, k) =>
          if k.isNone && !rs.scopeM.contains y then some (y, SInfo.field (match e with | .var c => c | _ => ""))
          else none
        resUnits ((rs.bind opened).withMasks mi.masks) us n
      | none => do
        match e with
        | .inst h _ => match resHead rs h with
          | .ok (_, mi) => if mi.isRecord then
              throw ("open " ++ mi.path ++ "[..]: a record is not a module (open an element)")
          | .error _ => pure ()
        | _ => pure ()
        let (m, mi) ← resM rs e
        if mi.isRecord then throw ("open " ++ mi.path ++ ": a record is not a module (open an element)")
        if !mi.params.isEmpty then throw ("module " ++ mi.path ++ " needs arguments")
        let (pre, m') := match m with
          | .app .. =>
            let nm := "open#" ++ toString o ++ "@" ++ rs.path.map (fun c => if c == '.' then '/' else c)
            ([Decl.inst (rs.path ++ nm) nm m], MExp.var (rs.path ++ nm))
          | _ => ([], m)
        let opened := mi.members.filterMap fun (y, k) =>
          if !rs.scopeM.contains y then some (y, SInfo.opened m' mi.path k) else none
        let (us', rs') ← resUnits ((rs.bind opened).withMasks mi.masks) us n
        pure (pre ++ us', rs')
    | .importU x => throw ("import " ++ x ++ " was not expanded")
    | .opaque e => lockCmd e (fun i s => i :: s.filter (· != i))
    | .transparent e => lockCmd e (fun i s => s.filter (· != i))
    | .transAll => do
      let (us', rs') ← resUnits { rs with locks := [] } us n
      pure (.lock [] :: us', rs')
    | .normal e => directive ((resE rs e).map .normal)
    | .type e => directive ((resE rs e).map .type)
    | .conv a b => directive (do pure (.conv (← resE rs a) (← resE rs b)))
    | .fails xs => match resUnits rs xs n with
      | .error msg => directive (pure (.fails [.dir (.normal (.var ("#resolution failed: " ++ msg)))]))
      | .ok (xs', _) => directive (pure (.fails xs'))
    | _ => do
      let isDefU := fun (v : RUnit) => match v with
        | .defn _ _ _ _ (some _) => true
        | .data .. => true
        | _ => false
      let g := (u :: us).takeWhile isDefU
      let rest := (u :: us).dropWhile isDefU
      let names := g.filterMap fun v => match v with
        | .defn _ x .. => some x
        | .data _ x .. => some x
        | _ => none
      names.forM (fresh rs)
      dupCheck names
      let (g', rsG) ← sequentialDefs rs false (fun _ x => rs.path ++ x) g
      let (us', rs') ← resUnits rsG rest n
      pure (g' ++ us', rs')

end

------------------------------------------------------------------------
-- Occurrences: every let is numbered within its declaration

/-- maps along a list, threading a counter -/
def mapL {α β : Type} (f : Nat → α → Nat × β) (n : Nat) (xs : List α) : Nat × List β :=
  xs.foldl (fun (k, acc) x => let (k', y) := f k x; (k', acc ++ [y])) (n, [])

mutual
/-- numbers the lets of declarations; the `k`-th unit is named `pre@k` -/
partial def numberUnits (pre : String) (us : List Decl) : List Decl :=
  us.zipIdx.map fun (u, k) => numberUnit (pre ++ "@" ++ toString k) u

/-- numbers the lets of a declaration -/
partial def numberUnit (here : String) (u : Decl) : Decl :=
  match u with
  | .defn i x a b => .defn i x (numE0 (i ++ ":") a) (numE0 (i ++ "=") b)
  | .par i x a => .par i x (numE0 (i ++ ":") a)
  | .mod i x k us _ => Decl.mkMod i x k (numberUnits i us)
  | .inst i x m => .inst i x (numM (i ++ "=") 0 m).2
  | .dir d => .dir (match d with
    | .normal e => .normal (numE0 here e)
    | .type e => .type (numE0 here e)
    | .conv a b => let (n, a') := numE here 0 a; .conv a' (numE here n b).2
    | .fails vs => .fails (numberUnits here vs))
  | _ => u

/-- numbers the lets of an expression from 0 -/
partial def numE0 (pre : String) (e : Exp) : Exp := (numE pre 0 e).2

/-- numbers the lets of an expression from `n`, returning the next number -/
partial def numE (pre : String) (n : Nat) (e : Exp) : Nat × Exp :=
  let one := fun (f : Exp → Exp) (a : Exp) => let (n', a') := numE pre n a; (n', f a')
  let two := fun (f : Exp → Exp → Exp) (a b : Exp) =>
    let (n1, a') := numE pre n a
    let (n2, b') := numE pre n1 b
    (n2, f a' b')
  let numTel := fun (m : Nat) (tel : List (String × Exp)) =>
    mapL (fun k (x, a) => let (k', a') := numE pre k a; (k', (x, a'))) m tel
  match e with
  | .app a b => two .app a b
  | .lam x b => one (.lam x) b
  | .pi x a b => two (.pi x) a b
  | .sig x a b => two (.sig x) a b
  | .letE g b =>
    let us' := numberUnits (pre ++ "#" ++ toString n ++ "let") g.units.toList
    let (n', b') := numE pre (n + 1) b
    (n', Exp.mkLet us' b')
  | .sum t ix cs =>
    let (n0, ix') := numTel n ix
    let (n', cs') := mapL (fun m (Label.mk c tel es) =>
      let (m', tel') := numTel m tel
      let (m'', es') := mapL (numE pre) m' es
      (m'', Label.mk c tel' es')) n0 cs
    (n', .sum t ix' cs')
  | .con c as => let (n', as') := mapL (numE pre) n as; (n', .con c as')
  | .split t k bs on =>
    let (n', bs') := mapL (fun m (Branch.mk c xs rs b) =>
      let (m', b') := numE pre m b; (m', Branch.mk c xs rs b')) n bs
    (n', .split t k bs' on)
  | .pair a b => two .pair a b
  | .fst a => one .fst a
  | .snd a => one .snd a
  | .proj a l => one (.proj · l) a
  | .projU a l => one (.projU · l) a
  | .mem m as l a => one (.mem m as l) a
  | .idT a x y =>
    match mapL (numE pre) n [a, x, y] with
    | (n', [a', x', y']) => (n', .idT a' x' y')
    | _ => (n, e)
  | .refl a => one .refl a
  | .idJ a x c d y p =>
    match mapL (numE pre) n [a, x, c, d, y, p] with
    | (n', [a', x', c', d', y', p']) => (n', .idJ a' x' c' d' y' p')
    | _ => (n, e)
  | .lpi x a => one (.lpi x) a
  | .llam x a => one (.llam x) a
  | .lapp a l => one (.lapp · l) a
  | .cpi cs a => one (.cpi cs) a
  | .acc m x => let (n', m') := numM pre n m; (n', .acc m' x)
  | .segT m fs =>
    let (n1, m') := numM pre n m
    let (n2, fs') := mapL (fun k (x, a) => let (k', a') := numA pre k a; (k', (x, a'))) n1 fs
    (n2, .segT m' fs')
  | .new m => let (n', m') := numM pre n m; (n', .new m')
  | _ => (n, e)

/-- numbers the lets of a module expression -/
partial def numM (pre : String) (n : Nat) (m : MExp) : Nat × MExp :=
  match m with
  | .var _ => (n, m)
  | .sub a x => let (n', a') := numM pre n a; (n', .sub a' x)
  | .app a as =>
    let (n1, a') := numM pre n a
    let (n2, as') := mapL (numA pre) n1 as
    (n2, .app a' as')

/-- numbers the lets of an argument -/
partial def numA (pre : String) (n : Nat) (a : Arg) : Nat × Arg :=
  match a with
  | .tm e => let (n', e') := numE pre n e; (n', .tm e')
  | .lv _ => (n, a)
end

------------------------------------------------------------------------
-- Splits and sums are named by their definition and their path in it

/-- one level of subexpressions -/
def mapExp (f : Exp → Exp) (e : Exp) : Exp :=
  match e with
  | .app a b => .app (f a) (f b)
  | .lam x b => .lam x (f b)
  | .pi x a b => .pi x (f a) (f b)
  | .sig x a b => .sig x (f a) (f b)
  | .pair a b => .pair (f a) (f b)
  | .fst a => .fst (f a)
  | .snd a => .snd (f a)
  | .con c as => .con c (as.map f)
  | .proj a l => .proj (f a) l
  | .projU a l => .projU (f a) l
  | .idT a x y => .idT (f a) (f x) (f y)
  | .refl a => .refl (f a)
  | .idJ a x c d y p => .idJ (f a) (f x) (f c) (f d) (f y) (f p)
  | .lpi x a => .lpi x (f a)
  | .llam x a => .llam x (f a)
  | .lapp a l => .lapp (f a) l
  | .cpi cs a => .cpi cs (f a)
  | _ => e

/-- the id of a split or sum: the id of its definition and its path in it -/
def pathId (i : String) (p : List (List String)) : String := i ++ "\x00" ++ encodePath p

mutual
/-- names the splits and sums of declarations by their path -/
partial def pathUnits (us : List Decl) : List Decl := us.map pathUnit

/-- names the splits and sums of a declaration by their path -/
partial def pathUnit (u : Decl) : Decl :=
  match u with
  | .defn i x a b => .defn i x (pathInner a) (pathE i [] b)
  | .par i x a => .par i x (pathInner a)
  | .mod i x k us _ => Decl.mkMod i x k (pathUnits us)
  | .dir (.fails vs) => .dir (.fails (pathUnits vs))
  | _ => u

/-- names the splits and sums of the lets in an expression not in canonical position -/
partial def pathInner (e : Exp) : Exp :=
  match e with
  | .letE g b => Exp.mkLet (pathUnits g.units.toList) (pathInner b)
  | _ => mapExp pathInner e

/-- names the splits and sums of a definition body, following its lambdas, branches and lets -/
partial def pathE (i : String) (p : List (List String)) (e : Exp) : Exp :=
  match e with
  | .lam x b => .lam x (pathE i (p ++ [["v", x]]) b)
  | .llam x b => .llam x (pathE i (p ++ [["l", x]]) b)
  | .split _ k bs on =>
    .split (pathId i p) k (bs.map fun (Branch.mk c xs rs b) =>
      Branch.mk c xs rs (pathE i (p ++ [("c" :: c :: xs)]) b)) on
  | .sum _ ix cs => .sum (pathId i p) ix cs
  | .letE g b => Exp.mkLet (pathUnits g.units.toList) (pathE i p b)
  | _ => e
end

------------------------------------------------------------------------
-- Placement of splits and sums

/-- the immediate subexpressions, for the placement check -/
def subExpsS (e : Exp) : List Exp :=
  match e with
  | .app a b => [a, b]
  | .lam _ b => [b]
  | .pi _ a b => [a, b]
  | .sig _ a b => [a, b]
  | .pair a b => [a, b]
  | .fst a => [a]
  | .snd a => [a]
  | .con _ as => as
  | .proj a _ => [a]
  | .projU a _ => [a]
  | .idT a x y => [a, x, y]
  | .refl a => [a]
  | .idJ a x c d y p => [a, x, c, d, y, p]
  | .lpi _ a => [a]
  | .llam _ a => [a]
  | .lapp a _ => [a]
  | .cpi _ a => [a]
  | .segT _ fs => fs.filterMap fun (_, a) => match a with | .tm a => some a | _ => none
  | _ => []

/-- an id without its occurrence suffix `#..` -/
def shortI (i : String) : String := String.ofList (i.toList.takeWhile (· != '#'))

mutual
/-- the definitions with a split or a data type that is not the body of a definition of a segment -/
partial def splitReport (us : List Decl) : List String := us.flatMap srUnit

/-- the misplaced splits and data types of a unit -/
partial def srUnit (u : Decl) : List String :=
  match u with
  | .defn i _ a b => srOther i a ++ srCanon i b
  | .par i _ a => srOther i a
  | .mod _ _ _ us _ => us.flatMap srUnit
  | .dir (.fails _) => []
  | .inst i _ m => (srMargs m).flatMap (srOther i)
  | .dir (.normal e) => srOther "#normal" e
  | .dir (.type e) => srOther "#type" e
  | .dir (.conv a b) => srOther "#conv" a ++ srOther "#conv" b
  | _ => []

/-- the misplaced splits and data types of a local unit: none may occur -/
partial def srLocal (u : Decl) : List String :=
  match u with
  | .defn i _ a b => srOther i a ++ srOther i b
  | _ => srUnit u

/-- the term arguments of a module expression -/
partial def srMargs (m : MExp) : List Exp :=
  match m with
  | .var _ => []
  | .sub n _ => srMargs n
  | .app n as => srMargs n ++ as.filterMap fun a => match a with | .tm a => some a | _ => none

/-- the misplaced splits and data types in canonical position, where they are allowed -/
partial def srCanon (i : String) (e : Exp) : List String :=
  match e with
  | .lam _ b => srCanon i b
  | .llam _ b => srCanon i b
  | .split _ _ bs _ => bs.flatMap fun (Branch.mk _ _ _ b) => srCanon i b
  | .sum _ ix cs => ix.flatMap (fun (_, t) => srOther i t)
      ++ cs.flatMap fun (Label.mk _ tel es) => (tel.map (·.2) ++ es).flatMap (srOther i)
  | .letE g b => g.units.toList.flatMap srLocal ++ srCanon i b
  | _ => srOther i e

/-- the misplaced splits and data types outside canonical position: all of them -/
partial def srOther (i : String) (e : Exp) : List String :=
  match e with
  | .split .. => [shortI i]
  | .sum .. => [shortI i]
  | .letE g b => g.units.toList.flatMap srLocal ++ srOther i b
  | _ => (subExpsS e).flatMap (srOther i)
end

/-- the members of records that contain a split or a data type -/
partial def recordReport (us : List Decl) : List String :=
  us.flatMap fun u => match u with
    | .mod _ _ (.record _) vs _ => vs.flatMap fun v => match v with
      | .defn i _ a b => splitReport [.par i "" a, .par i "" b]
      | .par i _ a => splitReport [.par i "" a]
      | _ => []
    | .mod _ _ _ vs _ => recordReport vs
    | _ => []

------------------------------------------------------------------------
-- No shadowing between variables and levels

/-- sets of names -/
abbrev SSet := Std.HashSet String

mutual
/-- the names in units that shadow a name in `sc`; `w` says where -/
partial def shadowUnits (w : String) (sc : SSet) (us : List Decl) : List String :=
  match us with
  | [] => []
  | u :: us =>
    match u with
    | .par i x a => shNew i sc x ++ shExpr i sc a ++ shadowUnits w (sc.insert x) us
    | .lvl x => shNew w sc x ++ shadowUnits w ((sc.insert ("%" ++ x)).insert x) us
    | .defn i _ a b => shExpr i sc a ++ shExpr i sc b ++ shadowUnits w sc us
    | .mod i _ _ vs _ => shadowUnits i sc vs ++ shadowUnits w sc us
    | .inst i _ m => shMexp i sc m ++ shadowUnits w sc us
    | .dir (.fails _) => shadowUnits w sc us
    | .dir d =>
      let es := match d with
        | .normal e => [e]
        | .type e => [e]
        | .conv a b => [a, b]
        | _ => []
      es.flatMap (shExpr w sc) ++ shadowUnits w sc us
    | _ => shadowUnits w sc us

/-- the report of `x` if it shadows a name in scope -/
partial def shNew (w : String) (sc : SSet) (x : String) : List String :=
  if x != "_" && sc.contains x then
    [w ++ ": " ++ x ++ (if sc.contains ("%" ++ x) then " (a level)" else " (a variable)")]
  else []

/-- checks the binders `xs`, then continues with them in scope -/
partial def shBinds (w : String) (sc : SSet) (xs : List String) (k : SSet → List String) : List String :=
  xs.flatMap (shNew w sc) ++ k (xs.foldr (fun x s => s.insert x) sc)

/-- the names in an expression that shadow a name in scope -/
partial def shExpr (w : String) (sc : SSet) (e : Exp) : List String :=
  match e with
  | .lam x b => shBinds w sc [x] fun sc' => shExpr w sc' b
  | .pi x a b => shExpr w sc a ++ shBinds w sc [x] fun sc' => shExpr w sc' b
  | .sig x a b => shExpr w sc a ++ shBinds w sc [x] fun sc' => shExpr w sc' b
  | .lpi x a => shBinds w sc [x] fun sc' => shExpr w (sc'.insert ("%" ++ x)) a
  | .llam x a => shBinds w sc [x] fun sc' => shExpr w (sc'.insert ("%" ++ x)) a
  | .split _ _ bs _ => bs.flatMap fun (Branch.mk _ xs rs b) =>
      shBinds w sc (xs ++ recNames rs) fun sc' => shExpr w sc' b
  | .sum _ _ cs => cs.flatMap fun (Label.mk _ t es) =>
      shTel w sc t ++ es.flatMap (shExpr w (t.foldr (fun (x, _) s => s.insert x) sc))
  | .letE g b => g.units.toList.flatMap (fun u => match u with
      | .defn _ _ a t => shExpr w sc a ++ shExpr w sc t
      | _ => []) ++ shExpr w sc b
  | .acc m _ => shMexp w sc m
  | .segT m fs => shMexp w sc m ++ fs.flatMap fun (_, a) => match a with
      | .tm a => shExpr w sc a
      | _ => []
  | .new m => shMexp w sc m
  | .app a b => shExpr w sc a ++ shExpr w sc b
  | .pair a b => shExpr w sc a ++ shExpr w sc b
  | .fst a | .snd a | .proj a _ | .projU a _ | .refl a | .lapp a _ | .cpi _ a => shExpr w sc a
  | .con _ as => as.flatMap (shExpr w sc)
  | .idT a x y => [a, x, y].flatMap (shExpr w sc)
  | .idJ a x c d y p => [a, x, c, d, y, p].flatMap (shExpr w sc)
  | _ => []

/-- the names in a telescope that shadow a name in scope -/
partial def shTel (w : String) (sc : SSet) (t : List (String × Exp)) : List String :=
  match t with
  | [] => []
  | (x, a) :: t => shNew w sc x ++ shExpr w sc a ++ shTel w (sc.insert x) t

/-- the names in a module expression that shadow a name in scope -/
partial def shMexp (w : String) (sc : SSet) (m : MExp) : List String :=
  match m with
  | .var _ => []
  | .sub a _ => shMexp w sc a
  | .app a as => shMexp w sc a ++ as.flatMap fun x => match x with
    | .tm e => shExpr w sc e
    | _ => []
end

/-- the names that shadow a variable or level in scope, with where they occur -/
def shadowReport (us : List Decl) : List String := shadowUnits "" {} us

------------------------------------------------------------------------
-- Code identities: every local binder gets a unique internal name x\1id

/-- the renaming of the variables in scope to their internal names -/
abbrev Ren := Std.HashMap String String

/-- renames the variables of a level -/
def renLv (ren : Ren) : Lv → Lv
  | .var x => .var (ren.getD x x)
  | .suc m => .suc (renLv ren m)
  | .max a b => .max (renLv ren a) (renLv ren b)
  | .zero => .zero

mutual
/-- gives the binders of an expression unique internal names `x\x01pre n` -/
partial def binderE (pre : String) (e0 : Exp) : Exp := (bGo pre {} 0 e0).2

/-- a fresh internal name for the binder `x` (`_` stays `_`) -/
partial def bBind (pre : String) (ren : Ren) (n : Nat) (x : String) : String × Ren × Nat :=
  if x == "_" then (x, ren.erase x, n)
  else let x' := x ++ "\x01" ++ pre ++ toString n; (x', ren.insert x x', n + 1)

/-- gives the binders of an expression internal names, numbered from `n` -/
partial def bGo (pre : String) (ren : Ren) (n : Nat) (e : Exp) : Nat × Exp :=
  let go := bGo pre
  let one := fun (f : Exp → Exp) (a : Exp) => let (n1, a') := go ren n a; (n1, f a')
  let two := fun (f : Exp → Exp → Exp) (a b : Exp) =>
    let (n1, a') := go ren n a
    let (n2, b') := go ren n1 b
    (n2, f a' b')
  match e with
  | .var x => (n, .var (ren.getD x x))
  | .U l => (n, .U (renLv ren l))
  | .app a b => two .app a b
  | .lam x b =>
    let (x', ren', n1) := bBind pre ren n x
    let (n2, b') := go ren' n1 b
    (n2, .lam x' b')
  | .pi x a b =>
    let (n1, a') := go ren n a
    let (x', ren', n2) := bBind pre ren n1 x
    let (n3, b') := go ren' n2 b
    (n3, .pi x' a' b')
  | .sig x a b =>
    let (n1, a') := go ren n a
    let (x', ren', n2) := bBind pre ren n1 x
    let (n3, b') := go ren' n2 b
    (n3, .sig x' a' b')
  | .lpi x a =>
    let (x', ren', n1) := bBind pre ren n x
    let (n2, a') := go ren' n1 a
    (n2, .lpi x' a')
  | .llam x a =>
    let (x', ren', n1) := bBind pre ren n x
    let (n2, a') := go ren' n1 a
    (n2, .llam x' a')
  | .lapp a l => let (n1, a') := go ren n a; (n1, .lapp a' (renLv ren l))
  | .cpi cs a =>
    let (n1, a') := go ren n a
    (n1, .cpi (cs.map fun c => ⟨renLv ren c.l, c.rel, renLv ren c.m⟩) a')
  | .letE g b =>
    let (n1, us') := mapL (fun k u => match u with
      | .defn i x a t =>
        let (k1, a') := go ren k a
        let (k2, t') := go ren k1 t
        (k2, Decl.defn i x a' t')
      | _ => (k, u)) n g.units.toList
    let (n2, b') := go ren n1 b
    (n2, Exp.mkLet us' b')
  | .sum t ix cs =>
    let (n0, ix') := mapL (fun k (x, a) => let (k', a') := go ren k a; (k', (ren.getD x x, a'))) n ix
    let (n1, cs') := mapL (fun k (Label.mk c tel es) =>
      let (k', tel') := bTel pre ren k tel
      let ren' := tel.foldr (fun (x, _) r => r.erase x) ren
      let (k'', es') := mapL (go ren') k' es
      (k'', Label.mk c tel' es')) n0 cs
    (n1, .sum t ix' cs')
  | .con c as => let (n1, as') := mapL (go ren) n as; (n1, .con c as')
  | .split t sk bs on =>
    let (n1, bs') := mapL (fun k (Branch.mk c xs rs b) =>
      let (xs', ren1, k1) := xs.foldl (fun (acc, r, kk) x =>
        let (x', r', kk') := bBind pre r kk x; (acc ++ [x'], r', kk')) ([], ren, k)
      let (ys', ren2, k2) := (recNames rs).foldl (fun (acc, r, kk) x =>
        let (x', r', kk') := bBind pre r kk x; (acc ++ [x'], r', kk')) ([], ren1, k1)
      let (k3, b') := go ren2 k2 b
      (k3, Branch.mk c xs' ((rs.zip ys').map fun (RecR.mk j m es _, y) => RecR.mk j m es y) b')) n bs
    (n1, .split t sk bs' on)
  | .pair a b => two .pair a b
  | .fst a => one .fst a
  | .snd a => one .snd a
  | .proj a l => one (.proj · l) a
  | .projU a l => one (.projU · l) a
  | .mem m as l a => one (.mem m as l) a
  | .idT a x y =>
    match mapL (go ren) n [a, x, y] with
    | (n1, [a', x', y']) => (n1, .idT a' x' y')
    | _ => (n, e)
  | .refl a => one .refl a
  | .idJ a x c d y p =>
    match mapL (go ren) n [a, x, c, d, y, p] with
    | (n1, [a', x', c', d', y', p']) => (n1, .idJ a' x' c' d' y' p')
    | _ => (n, e)
  | .acc m x => let (n1, m') := bGoM pre ren n m; (n1, .acc m' x)
  | .segT m fs =>
    let (n1, m') := bGoM pre ren n m
    let (n2, fs') := mapL (fun k (x, a) => let (k', a') := bGoA pre ren k a; (k', (x, a'))) n1 fs
    (n2, .segT m' fs')
  | .new m => let (n1, m') := bGoM pre ren n m; (n1, .new m')
  | _ => (n, e)

/-- a constructor telescope: the field names stay, and hide the outer renamings -/
partial def bTel (pre : String) (ren : Ren) (k : Nat) (tel : List (String × Exp)) :
    Nat × List (String × Exp) :=
  match tel with
  | [] => (k, [])
  | (x, a) :: t =>
    let (k1, a') := bGo pre ren k a
    let (k2, t') := bTel pre (ren.erase x) k1 t
    (k2, (x, a') :: t')

/-- gives internal names to the binders in a module expression -/
partial def bGoM (pre : String) (ren : Ren) (n : Nat) (m : MExp) : Nat × MExp :=
  match m with
  | .var _ => (n, m)
  | .sub a x => let (n1, a') := bGoM pre ren n a; (n1, .sub a' x)
  | .app a as =>
    let (n1, a') := bGoM pre ren n a
    let (n2, as') := mapL (bGoA pre ren) n1 as
    (n2, .app a' as')

/-- gives internal names to the binders in an argument -/
partial def bGoA (pre : String) (ren : Ren) (n : Nat) (a : Arg) : Nat × Arg :=
  match a with
  | .tm e => let (n1, e') := bGo pre ren n e; (n1, .tm e')
  | .lv l => (n, .lv (renLv ren l))
end

/-- gives unique internal names to the binders in the arguments of a module expression -/
partial def binderM (pre : String) (m : MExp) : MExp :=
  match m with
  | .var _ => m
  | .sub a x => .sub (binderM pre a) x
  | .app a as => .app (binderM pre a) (as.zipIdx.map fun (a', k) => match a' with
    | .tm e => .tm (binderE (pre ++ toString k ++ ".") e)
    | .lv _ => a')

/-- gives unique internal names to the binders of every declaration -/
partial def binderUnits (us : List Decl) : List Decl :=
  us.map fun u => match u with
    | .defn i x a b => .defn i x (binderE (i ++ ":") a) (binderE (i ++ "=") b)
    | .par i x a => .par i x (binderE (i ++ ":") a)
    | .mod i x k us _ => Decl.mkMod i x k (binderUnits us)
    | .inst i x m => .inst i x (binderM (i ++ "=") m)
    | .dir d => .dir (match d with
      | .normal e => .normal (binderE "dir" e)
      | .type e => .type (binderE "dir" e)
      | .conv a b => .conv (binderE "dir1" a) (binderE "dir2" b)
      | .fails vs => .fails (binderUnits vs))
    | _ => u

------------------------------------------------------------------------
-- Strict positivity (port of Term.hs)

/-- the immediate subexpressions, including those of lets and of module expressions -/
def tSubExps (e : Exp) : List Exp :=
  let mexps := fun (m : MExp) =>
    let rec go (m : MExp) : List Exp := match m with
      | .var _ => []
      | .sub n _ => go n
      | .app n as => go n ++ as.filterMap fun a => match a with | .tm a => some a | _ => none
    go m
  match e with
  | .app a b => [a, b]
  | .lam _ b => [b]
  | .pi _ a b => [a, b]
  | .letE g b => g.units.toList.flatMap (fun u => match u with
      | .defn _ _ a t => [a, t]
      | _ => []) ++ [b]
  | .sum _ ix cs => ix.map (·.2) ++ cs.flatMap fun (Label.mk _ tel es) => tel.map (·.2) ++ es
  | .con _ as => as
  | .split _ _ bs _ => bs.map fun (Branch.mk _ _ _ b) => b
  | .sig _ a b => [a, b]
  | .pair a b => [a, b]
  | .fst a | .snd a | .proj a _ | .projU a _ | .refl a | .lpi _ a | .llam _ a | .lapp a _
  | .cpi _ a => [a]
  | .idT a x y => [a, x, y]
  | .idJ a x c d y p => [a, x, c, d, y, p]
  | .acc m _ => mexps m
  | .segT m fs => mexps m ++ fs.filterMap fun (_, a) => match a with | .tm a => some a | _ => none
  | .new m => mexps m
  | .mem m as _ a => mexps m ++ as.filterMap (fun x => match x with | .tm x => some x | _ => none) ++ [a]
  | _ => []

/-- whether the name `d` occurs in an expression -/
partial def occursE (d : String) (e : Exp) : Bool :=
  match e with
  | .var x => x == d
  | _ => (tSubExps e).any (occursE d)

/-- the term arguments of a module expression -/
partial def tMargs (m : MExp) : List Exp :=
  match m with
  | .var _ => []
  | .sub n _ => tMargs n
  | .app n as => tMargs n ++ as.filterMap fun a => match a with | .tm a => some a | _ => none

mutual
/-- the mutual groups (maximal runs of definitions) of declarations, also the nested ones -/
partial def tGroups (us : List Decl) : List (List Decl) :=
  match us with
  | [] => []
  | u :: rest =>
    match u with
    | .defn .. =>
      let g := us.takeWhile Decl.isDef
      let rest' := us.dropWhile Decl.isDef
      g :: g.flatMap tInUnit ++ tGroups rest'
    | _ => tInUnit u ++ tGroups rest

/-- the mutual groups nested in a declaration -/
partial def tInUnit (v : Decl) : List (List Decl) :=
  match v with
  | .defn _ _ a b => tInExp a ++ tInExp b
  | .par _ _ a => tInExp a
  | .mod _ _ _ vs _ => tGroups vs
  | .inst _ _ m => (tMargs m).flatMap tInExp
  | .dir (.normal e) => tInExp e
  | .dir (.type e) => tInExp e
  | .dir (.conv a b) => tInExp a ++ tInExp b
  | _ => []

/-- the mutual groups in the lets of an expression -/
partial def tInExp (e : Exp) : List (List Decl) :=
  match e with
  | .letE g b => tGroups g.units.toList ++ tInExp b
  | _ => (tSubExps e).flatMap tInExp
end

/-- the number of indices and the constructors of a data type definition (a sum under its lambdas) -/
def dataBody : Exp → Option (Nat × List Label)
  | .lam _ b => dataBody b
  | .llam _ b => dataBody b
  | .sum _ ix cs => some (ix.length, cs)
  | _ => none

/-- the parameters of a data type definition: its lambdas before the `k` index lambdas -/
def dataParams (k : Nat) (e0 : Exp) : List (String ⊕ String) :=
  let rec go (e : Exp) : List (String ⊕ String) := match e with
    | .lam x b => .inl x :: go b
    | .llam x b => .inr x :: go b
    | _ => []
  let all' := go e0
  all'.take (all'.length - k)

/-- the strict positivity error of a field type of the data type `d`, if any -/
partial def fieldError (d : String) (ps : List (String ⊕ String)) (k : Nat) (t : Exp) : Option String :=
  if !occursE d t then none else
  match t with
  | .pi _ a b =>
    if occursE d a then some (shortName d ++ " occurs not strictly positively")
    else fieldError d ps k b
  | _ =>
    let toP : (Exp ⊕ Lv) → (String ⊕ String) := fun a => match a with
      | .inl (.var x) => .inl x
      | .inr (.var x) => .inr x
      | _ => .inl "?"
    match expSpine t [] with
    | (.var i, as) =>
      if i == d then
        if (as.take ps.length).map toP == ps && as.length == ps.length + k then
          if (as.drop ps.length).any (fun a => match a with | .inl x => occursE d x | _ => false) then
            some (shortName d ++ " occurs in an index")
          else none
        else some (shortName d ++ " is not applied to exactly its parameters"
          ++ (if k > 0 then " and " ++ toString k ++ " indices" else ""))
      else some (shortName d ++ " occurs not strictly positively (only " ++ shortName d
        ++ " ps or (ys : Psi) -> " ++ shortName d ++ " ps)")
    | _ => some (shortName d ++ " occurs not strictly positively (only " ++ shortName d
        ++ " ps or (ys : Psi) -> " ++ shortName d ++ " ps)")

/-- the strict positivity errors of the data types in the program -/
def positivityReport (us : List Decl) : List String :=
  (tGroups us).flatMap fun g =>
    let hasData := g.any fun u => match u with
      | .defn _ _ _ b => (dataBody b).isSome
      | _ => false
    if !hasData then [] else
    g.flatMap fun u => match u with
      | .defn i x _ b => match dataBody b with
        | some (k, cs) =>
          let ps := dataParams k b
          cs.flatMap fun (Label.mk c tel es) =>
            let fieldErrs := tel.filterMap fun (f, t) => (fieldError i ps k t).map (some f, ·)
            let idxErrs := if es.any (occursE i) then [(none, shortName i ++ " occurs in an index")] else []
            (fieldErrs ++ idxErrs).map fun (f, msg) =>
              shortName x ++ "." ++ c ++ ": " ++ msg ++ (match f with
                | some f => " in the field " ++ f
                | none => " in the target")
        | none => []
      | _ => []

/-- the positivity and termination errors (only positivity is checked) -/
def termErrors (_whole part : List Decl) : List String := positivityReport part

/-- a `fails` block with a placement or termination error is replaced by that error -/
partial def failsTerm (whole : List Decl) (u : Decl) : Decl :=
  match u with
  | .dir (.fails vs) =>
    let errs := (splitReport vs).map ("#placement: a split or a data type in " ++ ·)
      ++ (recordReport vs).map ("#placement: in a record: " ++ ·)
      ++ (termErrors whole vs).map ("#termination: " ++ ·)
    match errs with
    | [] => .dir (.fails (vs.map (failsTerm whole)))
    | m :: _ => .dir (.fails [.dir (.normal (.var m))])
  | .mod i x k vs _ => Decl.mkMod i x k (vs.map (failsTerm whole))
  | _ => u

------------------------------------------------------------------------
-- Entry point

/-- Haskell's `unlines` -/
def unlinesH (ls : List String) : String := String.join (ls.map (· ++ "\n"))

/-- the resolver: resolution, numbering, internal names and the checks of shadowing, placement and (when `term`) positivity -/
def resolveProgramWith (term : Bool) (rus : List RUnit) : Except String (List Decl) := do
  let labels := allLabels rus
  let rs0 : RS := { labels := labels, labelSet := labels.foldl (fun s (c, _) => s.insert c) {},
                    ixLabels := ixLabels rus }
  let (us, _) ← resUnits rs0 rus 0
  let us1 := numberUnits "" us
  let us' := pathUnits (binderUnits us1)
  match shadowReport us' with
  | [] => pure ()
  | bad => throw (unlinesH ("a variable or level may not have the name of a variable or level in scope (no shadowing):"
      :: (bad.take 400).map ("  " ++ ·)))
  match splitReport us' with
  | [] => pure ()
  | bad => throw (unlinesH ("a split or a data type must be the body of a definition of a segment, not of a let or where (after its lambdas and the branches of its splits):"
      :: (bad.take 10).map ("  in " ++ ·)))
  match recordReport us' with
  | [] => pure ()
  | bad => throw (unlinesH ("a record contains no data type, no split and no record (as no module, level or constraint):"
      :: (bad.take 10).map ("  in " ++ ·)))
  if !term then return us'
  match termErrors us' us' with
  | [] => pure ()
  | bad => throw (unlinesH ("positivity and termination:" :: (bad.take 20).map ("  " ++ ·)))
  return us'.map (failsTerm us')

/-- the resolver, with the positivity check -/
def resolveProgram (rus : List RUnit) : Except String (List Decl) := resolveProgramWith true rus

end Unit
