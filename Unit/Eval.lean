module

public import Unit.Value

/-!
# Evaluation

Unit/Eval.lean -- evaluation (lock-agnostic), environments, segments and
instances (port of section 3 of Seg.hs).

## Main definitions

* `evalLv`, `evalCs`: levels and constraints in an environment.
* `dynOf`, `lookupDyn`, and the structural `findVal`, `findMember`,
  `findMod`: looking up names in environments; `lookupVal`, `lookupMember`,
  `lookupMod` then unfold what they find.
* `mkGroup`, `mkRef`: frames for mutual groups and accesses to definitions.
* `modEntry`, `evalMod`, `instUnits`, `instOf`: segments and their instances.
* `eval`, with the computing eliminators `vapp` (including splits), `vfst`,
  `vsnd`, `vproj`, `vlapp` and `vidj`.
* `selfEnvFixed`, `memberAt`: the derived members of records.
-/

@[expose] public section

namespace Unit

/-- evaluate a level expression, looking up its variables with the given function -/
def evalLvWith (lookup : String → Lvl) : Lv → Lvl
  | .var x => lookup x
  | .suc m => (evalLvWith lookup m).suc
  | .max a b => Lvl.max (evalLvWith lookup a) (evalLvWith lookup b)
  | .zero => Lvl.zero

/-- the values of the variables and levels of an environment, innermost
first; the definition groups are static -/
def dynOf : Env → List (String × Val)
  | .nil => []
  | .var r x v => (x, v) :: dynOf r
  | .decl r _ _ => dynOf r
  | .lvl r x l => (x, .lvl l) :: dynOf r
  | .defs _ _ d _ => d

/-- the values of the dynamic part of an environment -/
def dynVals (r : Env) : List Val := (dynOf r).map (·.2)

/-- every variable binding -/
def allBound : Env → List (String × Val)
  | .nil => []
  | .var r x v => (x, v) :: allBound r
  | .decl r x v => (x, v) :: allBound r
  | .lvl r x l => (x, .lvl l) :: allBound r
  | .defs r _ _ _ => allBound r

/-- the level bound to x (the variable x itself if unbound) -/
def lookupLvl (r0 : Env) (x : String) : Lvl :=
  match r0 with
  | .nil => Lvl.var x
  | .var r _ _ => lookupLvl r x
  | .decl r _ _ => lookupLvl r x
  | .lvl r y l => if x == y then l else lookupLvl r x
  | .defs r _ _ _ => lookupLvl r x

/-- evaluate a level expression in an environment -/
def evalLv (r : Env) (l : Lv) : Lvl := evalLvWith (lookupLvl r) l

/-- evaluate a constraint in an environment -/
def evalCs (r : Env) (c : Cs) : Cstr :=
  match c.rel with
  | .eq => .eq (evalLv r c.l) (evalLv r c.m)
  | .le => .le (evalLv r c.l) (evalLv r c.m)
  | .lt => .lt (evalLv r c.l) (evalLv r c.m)

/-- the value of a dependency: a variable or a level -/
def lookupDyn (r0 : Env) (x : String) : Val :=
  match r0 with
  | .nil => .const x []
  | .var r y v => if x == y then v else lookupDyn r x
  | .decl r y v => if x == y then v else lookupDyn r x
  | .lvl r y l => if x == y then .lvl l else lookupDyn r x
  | .defs r _ _ _ => lookupDyn r x

/-- does a segment have parameters (term or level)? -/
def hasParams (us : List Decl) : Bool :=
  us.any fun u => match u with | .par .. => true | .lvl _ => true | _ => false

/-- the names of the parameters (term and level) of a segment, in order -/
def paramNames (us : List Decl) : List String :=
  us.filterMap fun u => match u with | .par _ y _ => some y | .lvl y => some y | _ => none

/-- the names of the term parameters of a segment, in order -/
def termParams (us : List Decl) : List String :=
  us.filterMap fun u => match u with | .par _ y _ => some y | _ => none

/-- the unit of a segment with the given name -/
def memberUnit (us : List Decl) (x : String) : Option Decl := us.find? (·.name == x)

/-- a data type: its unfolding exposes its constructors -/
def isDataDef : Decl → Bool
  | .defn _ _ _ b =>
    let rec go : Exp → Bool
      | .lam _ _ e => go e
      | .llam _ e => go e
      | .sum .. => true
      | _ => false
    go b
  | _ => false

/-- a record's constructor  mkM = \params fields. new M[params, fields] -/
def isNewDef : Decl → Bool
  | .defn _ _ _ b =>
    let bound (xs : List String) (a : Arg) : Bool :=
      match a with
      | .tm (.var y) => xs.contains y
      | .lv (.var y) => xs.contains y
      | _ => false
    let rec go (xs : List String) : Exp → Bool
      | .lam x _ e => go (x :: xs) e
      | .llam x e => go (x :: xs) e
      | .new (.app (.var _) as) => !xs.isEmpty && as.all (bound xs)
      | _ => false
    go [] b
  | _ => false

/-- the head parameters of a record (none for a module) -/
def Mod.recordHeads (md : Mod) : List String :=
  match md.kind with
  | .record hs => hs
  | .module => []

/-- the fields of a record: its term parameters that are not heads -/
def Mod.recordFieldNames (md : Mod) : List String :=
  match md.kind with
  | .record hs => (termParams md.units).filter (fun x => !hs.contains x)
  | .module => []

/-- the units of the head parameters of a record -/
def Mod.headUnits (md : Mod) : List Decl :=
  let hs := md.recordHeads
  md.units.filter fun u => match u with
    | .par _ p _ => hs.contains p
    | .lvl p => hs.contains p
    | _ => false

/-- is l a derived member (a definition) of a record? -/
def Mod.isDerived (md : Mod) (l : String) : Bool :=
  match md.kind, memberUnit md.units l with
  | .record _, some (.defn ..) => true
  | _, _ => false

/-- bind the absorbed indices of a split on t to their names -/
def recIdxBind (t : String) (is : List Val) (r : Env) : Env :=
  (is.zipIdx 1).foldl (fun e (v, i) => .var e (recIdx t i) v) r

/-- the recursive result for a function-typed recursive field x with n
arguments:  \ys. rec es (x ys) -/
def recLam (t c : String) (j : Int) (n : Nat) (es : List Exp) (x : String) : Exp :=
  let ys := (List.range n).map fun i => recArg t c j (i + 1)
  ys.foldr (fun y b => .lam y .hole b)
    (.app (es.foldl (fun a e => .app a e) (.var (recSelf t c j)))
          (ys.foldl (fun a y => .app a (.var y)) (.var x)))

/-- the instance environment of a segment (an error if it has parameters
without arguments) -/
def instOf (md : Mod) : Except String Env :=
  match md.inst with
  | some r => .ok r
  | none => .error "a module with parameters used without arguments"

/-- bind the names to the values (`none` if the lengths differ) -/
def bindAll (r : Env) (xs : List String) (vs : List Val) : Option Env :=
  match xs, vs with
  | [], [] => some r
  | x :: xs, v :: vs => bindAll (.var r x v) xs vs
  | _, _ => none

/-- the fields of a constructed record -/
def recordFields (v : Val) : Option (List Val) :=
  match v with
  | .inst m r => some (m.recordFieldNames.map (lookupDyn r))
  | _ => none

/-- a split with no indices absorbed -/
def splitBase (v : Val) : Val :=
  match v with
  | .split t d k _ bs r on => .split t d k [] bs r on
  | _ => v

/-- the first projection, computing on pairs -/
def vfst (v : Val) : Val :=
  match v with
  | .pair u _ => u
  | w => .fst w

/-- the second projection, computing on pairs -/
def vsnd (v : Val) : Val :=
  match v with
  | .pair _ u => u
  | w => .snd w

/-- the eliminator J, computing on reflexivity -/
def vidj (a x c d y p : Val) : Val :=
  match p with
  | .refl _ => d
  | _ => .idJ a x c d y p

/-- what a name denotes in an environment, before anything is unfolded: a
value, or a definition of a group with the environment of its frame -/
inductive Found where
  /-- a value (possibly an error) -/
  | val (v : Val)
  /-- a definition, with the environment of its group's frame -/
  | defn (u : Decl) (r : Env)

/-- find a variable: a bound value, a definition of a group, or (if unbound)
a rigid constant; structural on the environment -/
def findVal (r0 : Env) (x : String) : Found :=
  match r0 with
  | .nil => .val (.const x [])
  | .var r y v => if x == y then .val v else findVal r x
  | .decl r y v => if x == y then .val v else findVal r x
  | .lvl r y _ => if x == y then .val (.err ("level used as a term: " ++ x)) else findVal r x
  | .defs r g _ _ =>
    match g.find? x with
    | some u@(.defn ..) => .defn u r0
    | _ => findVal r x

/-- find a member of an instance by its name in the segment; structural on
the environment -/
def findMember (r0 : Env) (x : String) : Found :=
  match r0 with
  | .nil => .val (.err ("no member: " ++ x))
  | .var r y v => if x == y then .val v else findMember r x
  | .decl r y v => if x == y then .val v else findMember r x
  | .lvl r y _ => if x == y then .val (.err ("level used as a term: " ++ x)) else findMember r x
  | .defs r g _ _ =>
    match g.find? x with
    | some u@(.defn _ y ..) => if y == x then .defn u r0 else findMember r x
    | some (.mod _ y ..) =>
      if y == x then .val (.err ("module used as a term: " ++ x)) else findMember r x
    | some (.inst _ y _) =>
      if y == x then .val (.err ("module used as a term: " ++ x)) else findMember r x
    | _ => findMember r x

/-- find the unit of the segment named x, with the environment of its group's
frame; structural on the environment -/
def findMod (r0 : Env) (x : String) : Except String (Env × Decl) :=
  match r0 with
  | .nil => .error ("unbound module: " ++ x)
  | .var r _ _ => findMod r x
  | .decl r _ _ => findMod r x
  | .lvl r _ _ => findMod r x
  | .defs r g _ _ =>
    match g.find? x with
    | some u@(.mod ..) => .ok (r0, u)
    | some u@(.inst ..) => .ok (r0, u)
    | some _ => .error ("not a module: " ++ x)
    | none => findMod r x

/-- the step of `selfEnvFixed` for one item: the environment so far and
whether %self is bound yet; `vp` gives the projections of the element t and
`grp` the frames of groups -/
def selfStep (md : Mod) (heads fixed : List (String × Val)) (t : Val) (vp : String → Val)
    (grp : Env → Grp → Env) (st : Env × Bool) (it : Item) : Env × Bool :=
  let (r, self) := st
  let hs := md.recordHeads
  let headVal := fun p => (heads.lookup p).getD (.const p [])
  -- bind %self (once) before the first item that is not a head parameter
  let withSelf := if self then r else .var r "%self" t
  match it with
  | .one (.par _ p _) =>
    if hs.contains p then (.var r p (headVal p), self)
    else (.decl withSelf p ((fixed.lookup p).getD (vp p)), true)
  | .one (.lvl p) =>
    match headVal p with
    | .lvl l => (.lvl r p l, self)
    | _ => (withSelf, true)
  | .one (.cstr _) => (r, self)
  | .grp g => (grp withSelf g, true)
  | .one _ => (withSelf, true)

/-!
## Termination of evaluation

Evaluation is not total on arbitrary expressions (`(\x -> x x) (\x -> x x)`),
so fuel cannot be avoided entirely.  But it is spent only where evaluation
leaves the expression it was given:

* entering the body of a closure (`capp`, `lcapp`),
* unfolding a definition (`unfoldRef`),
* the body of a branch of a split (`vapp`) and a recursive result (`recVal`),
* computing a module entry from its unit (`modEntryRaw`),
* computing a derived member of a record (`memberAt`).

Everything else terminates by a lexicographic measure
`(fuel, size, rank)`: `eval`, `evalMod` and `evalArg` recurse on subterms
(size `sizeOf e + 1`), and the functions on values (size 0) call one another
only downwards in rank, or with less fuel.  Lookups in environments are the
structural `findVal`, `findMember` and `findMod`, outside the group.
-/

/-- the decreasing proofs of the evaluator: less fuel, or the same fuel and a
smaller term or rank -/
macro "eval_decreasing" : tactic =>
  `(tactic| (simp_wf
             simp only [Prod.lex_def, true_and, and_true]
             first
             | decide
             | omega
             | (have h := List.sizeOf_lt_of_mem ‹_ ∈ _›
                try simp only [Prod.mk.sizeOf_spec] at h
                omega)))

mutual

/-- the value of a variable; a definition gives an access to it, and an
unbound name is a rigid constant -/
def lookupVal (fuel : Nat) (r0 : Env) (x : String) : Val :=
  match findVal r0 x with
  | .val v => v
  | .defn u r => mkRef fuel u r
termination_by (fuel, 0, 4)
decreasing_by all_goals eval_decreasing

/-- a frame for a group; its module entries are computed on demand in the
same frame without them (a module never refers to itself) -/
def mkGroup (fuel : Nat) (r : Env) (g : Grp) : Env :=
  let dyn := dynOf r
  let hasMods := g.units.any fun u => match u with
    | .mod .. | .inst .. => true
    | _ => false
  if !hasMods then .defs r g dyn #[] else
  let frame0 := Env.defs r g dyn #[]
  .defs r g dyn (g.units.map fun u => Thunk.mk fun _ => modEntryRaw fuel frame0 u)
termination_by (fuel, 0, 2)
decreasing_by all_goals eval_decreasing

/-- an access to a definition; a record's constructor is its body -/
def mkRef (fuel : Nat) (u : Decl) (r : Env) : Val :=
  if isNewDef u then unfoldRef fuel u r else .ref u r
termination_by (fuel, 0, 3)
decreasing_by all_goals eval_decreasing

/-- the body of a definition, evaluated in its environment (spends fuel) -/
def unfoldRef (fuel : Nat) (u : Decl) (r : Env) : Val :=
  match fuel with
  | 0 => .err "out of fuel"
  | fuel + 1 =>
    match u with
    | .defn _ _ _ b => eval fuel r b
    | _ => .err "unfoldRef: not a definition"
termination_by (fuel, 0, 2)
decreasing_by all_goals eval_decreasing

/-- the module entry of a unit of a group -/
def modEntry (fuel : Nat) (rho : Env) (u : Decl) : Except String Mod :=
  match rho with
  | .defs _ g _ mods =>
    match g.idx.get? u.id with
    | some k => match mods[k]? with
      | some t => t.get
      | none => modEntryRaw fuel rho u
    | none => modEntryRaw fuel rho u
  | _ => modEntryRaw fuel rho u
termination_by (fuel, 0, 2)
decreasing_by all_goals eval_decreasing

/-- compute the module entry of a module or instance unit; a module without
parameters gets its instance environment (spends fuel) -/
def modEntryRaw (fuel : Nat) (rho : Env) (u : Decl) : Except String Mod :=
  match fuel with
  | 0 => .error "out of fuel"
  | fuel + 1 =>
    match u with
    | .mod i _ k mus items =>
      .ok (.mk i (dynVals rho) mus items rho
        (if hasParams mus then none else some (instUnits fuel rho items.toList [])) k)
    | .inst _ _ m => evalMod fuel rho m
    | _ => .error "not a module"
termination_by (fuel, 0, 1)
decreasing_by all_goals eval_decreasing

/-- a member of an instance, by its name in the segment -/
def lookupMember (fuel : Nat) (r0 : Env) (x : String) : Val :=
  match findMember r0 x with
  | .val v => v
  | .defn u r => mkRef fuel u r
termination_by (fuel, 0, 4)
decreasing_by all_goals eval_decreasing

/-- the segment named x in an environment -/
def lookupMod (fuel : Nat) (r0 : Env) (x : String) : Except String Mod :=
  match findMod r0 x with
  | .ok (r, u) => modEntry fuel r u
  | .error msg => .error msg
termination_by (fuel, 0, 3)
decreasing_by all_goals eval_decreasing

/-- instantiate a module body: parameters bound to the arguments in order,
groups of definitions in between -/
def instUnits (fuel : Nat) (r : Env) (items : List Item) (vs : List Val) : Env :=
  (items.foldl (fun (st : Env × List Val) it =>
    let (r, vs) := st
    match it with
    | .grp g => (mkGroup fuel r g, vs)
    | .one u =>
      match u, vs with
      | .par _ x _, v :: vs' => (.var r x v, vs')
      | .lvl x, .lvl l :: vs' => (.lvl r x l, vs')
      | .par _ x _, [] => (.var r x (.err ("missing argument for " ++ x)), [])
      | .lvl x, _ => (.lvl r x (Lvl.var x), vs)
      | _, _ => (r, vs)) (r, vs)).1
termination_by (fuel, 0, 3)
decreasing_by all_goals eval_decreasing

/-- evaluate a module expression: a name, a submodule or an application to
arguments -/
def evalMod (fuel : Nat) (r : Env) (m : MExp) : Except String Mod :=
  match m with
  | .var x => lookupMod fuel r x
  | .sub n x => do
    let md ← evalMod fuel r n
    let ri ← instOf md
    lookupMod fuel ri x
  | .app n as => do
    let md ← evalMod fuel r n
    pure (md.withInst (some (instUnits fuel md.env md.items.toList
      (as.attach.map fun ⟨a, _⟩ => evalArg fuel r a))))
termination_by (fuel, SizeOf.sizeOf m + 1, 0)
decreasing_by all_goals eval_decreasing

/-- evaluate an argument: a term, or a level -/
def evalArg (fuel : Nat) (r : Env) (a : Arg) : Val :=
  match a with
  | .tm e => eval fuel r e
  | .lv l => .lvl (evalLv r l)
termination_by (fuel, SizeOf.sizeOf a + 1, 0)
decreasing_by all_goals eval_decreasing

/-- evaluate an expression in an environment -/
def eval (fuel : Nat) (r : Env) (e : Exp) : Val :=
  match e with
  | .U l => .U (evalLv r l)
  | .var x => lookupVal fuel r x
  | .app a b => vapp fuel (eval fuel r a) (eval fuel r b)
  | .lam x a b => .lam (eval fuel r a) x b r
  | .pi x a b => .pi (eval fuel r a) x b r
  | .letE g b => eval fuel (mkGroup fuel r g) b
  | .sum t ix cs => .sum t (dynVals r) ix cs r
  | .con c as => .con c (as.map fun a => eval fuel r a)
  | .split t k bs on => .split t (dynVals r) k [] bs r on
  | .sig x a b => .sig (eval fuel r a) x b r
  | .pair a b => .pair (eval fuel r a) (eval fuel r b)
  | .fst a => vfst (eval fuel r a)
  | .snd a => vsnd (eval fuel r a)
  | .proj a l => vproj fuel (eval fuel r a) l
  | .idT a x y => .idT (eval fuel r a) (eval fuel r x) (eval fuel r y)
  | .refl a => .refl (eval fuel r a)
  | .idJ a x c d y p =>
    vidj (eval fuel r a) (eval fuel r x) (eval fuel r c) (eval fuel r d) (eval fuel r y)
      (eval fuel r p)
  | .lpi x a => .lpi x a r
  | .llam x a => .llam x a r
  | .lapp a l => vlapp fuel (eval fuel r a) (evalLv r l)
  | .cpi cs a => .cpi (cs.map (evalCs r)) (eval fuel r a)
  | .acc m x =>
    match evalMod fuel r m >>= instOf with
    | .ok ri => lookupMember fuel ri x
    | .error msg => .err msg
  | .segT m fs =>
    match evalMod fuel r m with
    | .ok md => .segT md (fs.attach.map fun ⟨(x, a), _⟩ => (x, evalArg fuel r a))
    | .error msg => .err msg
  | .new m =>
    match evalMod fuel r m with
    | .ok md => match instOf md with
      | .ok ri => .inst md ri
      | .error msg => .err msg
    | .error msg => .err msg
  | .projU a l => vproj fuel (eval fuel r a) l
  | .mem m as l a =>
    match evalMod fuel r m with
    | .ok md =>
      memberAt fuel md ((paramNames md.headUnits).zip (as.attach.map fun ⟨b, _⟩ => evalArg fuel r b))
        (eval fuel r a) l
    | .error msg => .err msg
  | .hole => .const "_unfilled" []
  | .unfilled => .err "a hidden argument was not filled (its definition failed)"
termination_by (fuel, SizeOf.sizeOf e + 1, 0)
decreasing_by all_goals eval_decreasing

/-- apply a closure to a value (spends fuel) -/
def capp (fuel : Nat) (x : String) (b : Exp) (r : Env) (v : Val) : Val :=
  match fuel with
  | 0 => .err "out of fuel"
  | fuel + 1 => eval fuel (.var r x v) b
termination_by (fuel, 0, 1)
decreasing_by all_goals eval_decreasing

/-- apply a level closure to a level (spends fuel) -/
def lcapp (fuel : Nat) (x : String) (b : Exp) (r : Env) (l : Lvl) : Val :=
  match fuel with
  | 0 => .err "out of fuel"
  | fuel + 1 => eval fuel (.lvl r x l) b
termination_by (fuel, 0, 1)
decreasing_by all_goals eval_decreasing

/-- application; a split on an indexed family first absorbs its indices (the
body of a branch spends fuel) -/
def vapp (fuel : Nat) (f v : Val) : Val :=
  match f with
  | .lam _ x b r => capp fuel x b r v
  | .split t d k is bs r on =>
    if (is.length : Int) < k then .split t d k (is ++ [v]) bs r on
    else if overBudget f then .app f v
    else
      match _h : fuel with
      | 0 => .err "out of fuel"
      | fuel' + 1 =>
      match v with
      | .con c vs =>
        match findBranch c bs with
        | some (xs, rs, b) =>
          match bindAll r xs vs with
          | some r1 => eval fuel' (recBind fuel t c f (recIdxBind t is r1) xs vs rs) b
          | none => .err "split: constructor arity mismatch"
        | none => if k < 0 then .app f v else .err ("split: no branch for " ++ c)
      | .err m => sig m (.app f v)
      | _ =>
        match recordFields v, bs with
        | some vs, [.mk _ xs _ b] =>
          match bindAll r xs vs with
          | some r1 => eval fuel' r1 b
          | none => .err "split: constructor arity mismatch"
        | _, _ =>
          match on, bs with
          | .record ls, [.mk _ xs _ b] =>
            match bindAll r xs (ls.map fun l => vproj fuel v l) with
            | some r1 => eval fuel' r1 b
            | none => .err "split: constructor arity mismatch"
          | _, _ => .app f v
  | _ => .app f v
termination_by (fuel, 0, 9)
decreasing_by all_goals eval_decreasing

/-- the recursive results of a branch: the split itself applied to the
recursive fields (strict) -/
def recBind (fuel : Nat) (t c : String) (f : Val) (r0 : Env) (xs : List String) (vs : List Val)
    (rs : List RecR) : Env :=
  rs.foldl (fun r rr =>
    match rr with
    | .mk j _ _ y =>
      if j < 0 then
        .var r y (.err ("recursive result " ++ shortName y ++ " of " ++ shortId t
                        ++ ": the split was not annotated (its definition failed)"))
      else .var r y (recVal fuel t c (splitBase f) r0 xs vs rr)) r0
termination_by (fuel, 0, 8)
decreasing_by all_goals eval_decreasing

/-- the recursive result of a recursive field (spends fuel) -/
def recVal (fuel : Nat) (t c : String) (f : Val) (r0 : Env) (xs : List String) (vs : List Val)
    (rr : RecR) : Val :=
  match fuel with
  | 0 => .err "out of fuel"
  | fuel + 1 =>
    match rr with
    | .mk j n es _ =>
      if n == 0 then
        vapp fuel (es.foldl (fun a e => vapp fuel a (eval fuel r0 e)) f) (vs.getD j.toNat default)
      else eval fuel (.var r0 (recSelf t c j) f) (recLam t c j n.toNat es (xs.getD j.toNat ""))
termination_by (fuel, 0, 7)
decreasing_by all_goals eval_decreasing

/-- the projection of a field or derived member, computing on records -/
def vproj (fuel : Nat) (w : Val) (l : String) : Val :=
  match w with
  | .vvar _ md fs =>
    -- a field the variable's type fixes is that value (as the checker types
    -- it); other fields are neutral
    if md.isDerived l then memberAt fuel md fs w l else (fs.lookup l).getD (.proj w l)
  | .inst m r =>
    if m.isDerived l then memberAt fuel m (m.recordHeads.map fun h => (h, lookupDyn r h)) w l
    else lookupMember fuel r l
  | _ => .proj w l
termination_by (fuel, 0, 6)
decreasing_by all_goals eval_decreasing

/-- application to a level, computing on level abstractions -/
def vlapp (fuel : Nat) (w : Val) (l : Lvl) : Val :=
  match w with
  | .llam x b r => lcapp fuel x b r l
  | _ => .lapp w l
termination_by (fuel, 0, 2)
decreasing_by all_goals eval_decreasing

/-- the environment of the derived members of a record at the element t;
with the fields a type fixes bound to their values -/
def selfEnvFixed (fuel : Nat) (md : Mod) (heads fixed : List (String × Val)) (t : Val) : Env :=
  (md.items.toList.foldl
    (selfStep md heads fixed t (fun p => vproj fuel t p) (fun r g => mkGroup fuel r g))
    (md.env, false)).1
termination_by (fuel, 0, 8)
decreasing_by all_goals eval_decreasing

/-- the environment of the derived members of a record at the element t.  The
given values are its heads and, for a variable of a refined record type, the
fields that type fixes: those fields are bound to their values, so that a
derived member agrees with the projection of the field (`vproj`).  For an
element `new R[..]` only heads are given, and its fields are projected. -/
def selfEnv (fuel : Nat) (md : Mod) (heads : List (String × Val)) (t : Val) : Env :=
  selfEnvFixed fuel md heads heads t
termination_by (fuel, 0, 9)
decreasing_by all_goals eval_decreasing

/-- the member l of a record at the element t (spends fuel) -/
def memberAt (fuel : Nat) (md : Mod) (heads : List (String × Val)) (t : Val) (l : String) : Val :=
  match fuel with
  | 0 => .err "out of fuel"
  | fuel + 1 => lookupMember fuel (selfEnv fuel md heads t) l
termination_by (fuel, 0, 5)
decreasing_by all_goals eval_decreasing

end

/-- what a split on the type t is on, when t is a record type -/
def recordFieldsOf (t : Val) : SplitOn :=
  match t with
  | .segT md _ => match md.kind with
    | .record _ => .record md.recordFieldNames
    | .module => .unknown
  | _ => .unknown

/-- a split that has absorbed its indices: its next argument is the
scrutinee -/
def saturated (v : Val) : Bool :=
  match v with
  | .split _ _ k is _ _ _ => (is.length : Int) >= k
  | _ => true

end Unit
