module

public import Unit.Context

/-!
# Type checking

Unit/Check.lean -- type checking (port of sections 9 and 10 of Seg.hs):
bidirectional checking with cumulativity at the top, records and segments,
splits on data types, indexed families and records, J, and module
instances.

## Main definitions

* `check`, `checkW`, `checkInfer`: checking a term against a type.
* `infer`, `inferD`: inferring the type of a term (`inferD` discharges
  valid constraint products).
* `checkType`, `inferSort`: types and their levels; `sub`: cumulativity.
* `checkSplit`, `checkSplitI`, `recordBranch`: splits on data types,
  indexed families and records, with `recCx`, `recCxI` for the recursive
  results.
* `checkSegT`, `checkMod`, `checkModHead`, `checkInst`: segment types,
  module expressions and their arguments.
* `checkLocal`, `enterGroup`: let groups and mutual groups.
-/

@[expose] public section

namespace Unit

/-- the level variables free in a level, outside the bound names `bs` -/
def freeLv (bs : List String) : Lv → List String
  | .var x => if bs.contains x then [] else [x]
  | .suc m => freeLv bs m
  | .max a b => freeLv bs a ++ freeLv bs b
  | .zero => []

mutual
/-- the names free in an expression, outside the bound names `bs` -/
def freeGo (bs : List String) (e : Exp) : List String :=
  match e with
  | .var x => if bs.contains x then [] else [x]
  | .U l => freeLv bs l
  | .app a b => freeGo bs a ++ freeGo bs b
  | .lam x a b => freeGo bs a ++ freeGo (x :: bs) b
  | .pi x a b => freeGo bs a ++ freeGo (x :: bs) b
  | .sig x a b => freeGo bs a ++ freeGo (x :: bs) b
  | .letE (.mk ⟨us⟩ _) b =>
    let bs' := us.map Decl.name ++ bs
    freeUnits bs' us ++ freeGo bs' b
  | .sum _ ix cs => freeTel bs ix ++ freeLabels bs cs
  | .con _ as => freeExps bs as
  | .split _ _ br _ => freeBranches bs br
  | .pair a b => freeGo bs a ++ freeGo bs b
  | .fst a => freeGo bs a
  | .snd a => freeGo bs a
  | .proj a _ => freeGo bs a
  | .projU a _ => freeGo bs a
  | .mem m as _ a => freeM bs m ++ freeArgs bs as ++ freeGo bs a
  | .idT a x y => freeGo bs a ++ freeGo bs x ++ freeGo bs y
  | .refl a => freeGo bs a
  | .idJ a x c d y p =>
    freeGo bs a ++ (freeGo bs x ++ (freeGo bs c ++ (freeGo bs d ++ (freeGo bs y ++ freeGo bs p))))
  | .lpi x a => freeGo (x :: bs) a
  | .llam x a => freeGo (x :: bs) a
  | .lapp a l => freeGo bs a ++ freeLv bs l
  | .cpi cs a => cs.flatMap (fun c => freeLv bs c.l ++ freeLv bs c.m) ++ freeGo bs a
  | .acc m _ => freeM bs m
  | .segT m fs => freeM bs m ++ freeFields bs fs
  | .new m => freeM bs m
  | .hole => []
  | .unfilled => []

/-- `freeGo` on each expression of a list -/
def freeExps (bs : List String) : List Exp → List String
  | [] => []
  | a :: as => freeGo bs a ++ freeExps bs as

/-- the names free in a telescope, each type in the scope of the earlier binders -/
def freeTel (bs : List String) : List (String × Exp) → List String
  | [] => []
  | (x, a) :: t => freeGo bs a ++ freeTel (x :: bs) t

/-- the names free in the labels of a sum: the fields, and the targets in the scope of the fields -/
def freeLabels (bs : List String) : List Label → List String
  | [] => []
  | .mk _ t es :: ls => freeTel bs t ++ freeExps (t.map (·.1) ++ bs) es ++ freeLabels bs ls

/-- the names free in the bodies of the branches of a split -/
def freeBranches (bs : List String) : List Branch → List String
  | [] => []
  | .mk _ xs rs b :: br => freeGo (xs ++ recNames rs ++ bs) b ++ freeBranches bs br

/-- the names free in the types and bodies of the definitions of a group -/
def freeUnits (bs : List String) : List Decl → List String
  | [] => []
  | .defn _ _ a t :: us => (freeGo bs a ++ freeGo bs t) ++ freeUnits bs us
  | _ :: us => freeUnits bs us

/-- the names free in a module argument -/
def freeArg (bs : List String) : Arg → List String
  | .tm a => freeGo bs a
  | .lv l => freeLv bs l

/-- `freeArg` on each argument of a list -/
def freeArgs (bs : List String) : List Arg → List String
  | [] => []
  | a :: as => freeArg bs a ++ freeArgs bs as

/-- `freeArg` on the fixed parameters of a segment type -/
def freeFields (bs : List String) : List (String × Arg) → List String
  | [] => []
  | (_, a) :: fs => freeArg bs a ++ freeFields bs fs

/-- the names free in a module expression -/
def freeM (bs : List String) : MExp → List String
  | .var x => if bs.contains x then [] else [x]
  | .sub n _ => freeM bs n
  | .app n as => freeM bs n ++ freeArgs bs as
end

/-- the names occurring free in an expression -/
def freeNamesE (e0 : Exp) : List String := freeGo [] e0

/-- check that the level variables of a level are in scope -/
def checkLv (cx : Cx) : Lv → Res Unit
  | .var x => if cx.lvls.contains x then pure () else failWith ("unknown level variable " ++ x)
  | .suc m => checkLv cx m
  | .max a b => do checkLv cx a; checkLv cx b
  | .zero => pure ()

/-- check a level constraint and evaluate it -/
def checkCs (cx : Cx) (c : Cs) : Res Cstr := do
  checkLv cx c.l
  checkLv cx c.m
  pure (evalCs cx.env c)

/-- the terms whose type is inferred (eliminations and names) -/
def inferable : Exp → Bool
  | .var _ | .app .. | .fst _ | .snd _ | .proj .. | .projU .. | .acc .. | .mem .. | .lapp ..
  | .idJ .. => true
  | _ => false

/-- the environment of a constructor's fields, bound to vs -/
def telEnv (r : Env) (tel : List (String × Exp)) (vs : List Val) : Env :=
  (tel.zip vs).foldl (fun e ((z, _), v) => .var e z v) r

/-- the indices of an instance of a sum -/
def sumIndices (ix : List (String × Exp)) (r : Env) : List Val := ix.map fun (x, _) => lookupVal defaultFuel r x

/-- a fresh variable of type a, not bound to a name -/
def freshIdx (cx : Cx) (a : Val) : Cx × Val :=
  ({ cx with k := cx.k + 1 }, etaV a (.gen cx.k))

/-- open the first `n` binders of a function type at fresh variables: the extended context, the variables and the remaining type -/
def peelGens (cx : Cx) (n : Nat) (t : Val) : Cx × List Val × Val :=
  match n with
  | 0 => (cx, [], t)
  | n + 1 =>
    match cx.force t with
    | .pi a x b r =>
      let (cx', g) := freshIdx cx a
      let (cx'', gs, rest) := peelGens cx' n (capp defaultFuel x b r g)
      (cx'', g :: gs, rest)
    | w => (cx, [], w)

/-- the type of a split applied to values -/
def motiveAt (cx : Cx) (t : Val) : List Val → Val
  | [] => t
  | v :: vs => match cx.force t with
    | .pi _ x b r => motiveAt cx (capp defaultFuel x b r v) vs
    | w => w

/-- the motive as a function of the k indices and the element -/
def motiveLam (cx : Cx) (k : Nat) (t : Val) : Option Val :=
  let rec lams : Nat → Exp → Option Exp
    | 0, e => some e
    | m + 1, e => match e with
      | .pi x a e' => (lams m e').map (.lam x a)
      | _ => none
  match cx.force t with
  | .pi a z b r => (lams k b).map fun b' => .lam a z b' r
  | _ => none

/-- the first binder of t whose type is an indexed family whose labels
include ls -/
def peelIndexed (fuel : Nat) (cx0 : Cx) (ls : List String) (t0 : Val) : Option (Res Nat) :=
  let rec go (fuel : Nat) (cx : Cx) (gs : List Val) (t : Val) : Option (Res Nat) :=
    match fuel with
    | 0 => some (failWith "out of fuel")
    | fuel + 1 =>
      match cx.force t with
      | .pi a x b r =>
        let other := fun (_ : Unit) =>
          let (cx', g) := freshIdx cx a
          go fuel cx' (gs ++ [g]) (capp fuel x b r g)
        match cx.force a with
        | .sum _ _ ix@(_ :: _) cs ra =>
          if ls.all (conNames cs).contains then
            if ix.length != gs.length || !((sumIndices ix ra).zip gs).all (fun (p, q) => eqVal fuel p q) then
              some (failWith ("split on " ++ cx.showV a ++ ", a family with " ++ toString ix.length
                ++ " indices: the type of the split must be  (i1 .. ik) -> (x : D ps i1 .. ik) -> P ,"
                ++ " the indices being the variables just bound (for other indices, split at"
                ++ " variable indices and add an equation on the index)"))
            else
              -- the same family at fresh indices: the parameters must be the same
              let uniform := fun (k : Nat) =>
                let (cx2, _, rest) := peelGens cx0 k t0
                match cx2.force rest with
                | .pi a2 .. => match cx2.force a2 with
                  | .sum _ _ _ _ r2 => convs fuel cx2.cc ((dynVals ra).drop k) ((dynVals r2).drop k)
                  | _ => false
                | _ => false
              if !uniform ix.length then
                some (failWith ("split on " ++ cx.showV a ++ ": the parameters of the family depend on its indices"))
              else some (pure gs.length)
          else other ()
        | _ => other ()
      | _ => none
  go fuel cx0 [] t0

/-- the number of indices a split absorbs, from its type t and the domain d -/
def splitIndices (fuel : Nat) (cx : Cx) (k : Int) (ls : List String) (t d : Val) : Res Nat :=
  let sameSet := fun (a b : List String) => a.all b.contains && b.all a.contains
  if k == 0 then
    match d with
    | .sum _ _ (_ :: _) _ _ => (peelIndexed fuel cx ls t).getD (pure 0)
    | _ => pure 0
  else
    match d with
    | .sum _ _ [] cs _ => if sameSet ls (conNames cs) then pure 0 else (peelIndexed fuel cx ls t).getD (pure 0)
    | _ => (peelIndexed fuel cx ls t).getD (pure 0)

/-- bind the variables of a branch to the fields of a constructor, as fresh variables of their types -/
def openTel (cx : Cx) : List String → List (String × Exp) → Env → Res (Cx × List Val)
  | [], [], _ => pure (cx, [])
  | x :: xs, (y, ta) :: tel, r => do
    let (cx', v) := cx.extVar x (eval defaultFuel r ta)
    let (cx'', vs) ← openTel cx' xs tel (.var r y v)
    pure (cx'', v :: vs)
  | _, _, _ => failWith "split: a branch binds the wrong number of variables"

/-- the indices of a field (ys : Psi) -> d ps es, under its binders bound to
fresh variables named recArg -/
def fieldIdx (cx0 : Cx) (si c : String) (j : Int) (k : Nat) (fe0 : Env) (ft0 : Exp) :
    Cx × List Val :=
  let rec go (cx : Cx) (fe : Env) (ft : Exp) (i : Nat) : Cx × List Val :=
    match ft with
    | .pi z a b =>
      let (cx', g) := cx.extVar (recArg si c j i) (eval defaultFuel fe a)
      go cx' (.var fe z g) b (i + 1)
    | _ => (cx, (lastArgs k ft).map (eval defaultFuel fe))
  go cx0 fe0 ft0 1

/-- whether the annotated indices `es` of a recursive result agree with the indices of the field's type -/
def recIdxAgree (cx : Cx) (si c : String) (j : Int) (k : Nat) (fe : Env) (ft : Exp)
    (es : List Exp) : Bool :=
  let (cx', want) := fieldIdx cx si c j k fe ft
  es.length == k && ((es.map cx'.ev).zip want).all fun (a, b) => conv defaultFuel cx'.cc a b

/-- the type of that result: (ys : Psi) -> mot es (x ys) -/
def recTyExp (t c : String) (j : Int) (k : Nat) (ft : Exp) : Exp :=
  let rec go (i : Nat) (ren : List (String × String)) : Exp → Exp
    | .pi z a b =>
      let y := recTyArg t c j i
      .pi y (renameVars ren a) (go (i + 1) ((z, y) :: ren) b)
    | e =>
      .app ((lastArgs k e).map (renameVars ren) |>.foldl (fun a b => .app a b) (.var (recMot t c j)))
           (ren.reverse.foldl (fun a (_, y) => .app a (.var y)) (.var (recFld t c j)))
  go 1 [] ft

/-- the segment of a module expression in the environment -/
def lookupModCx (x : String) (r0 : Env) : Res Mod :=
  match lookupMod defaultFuel r0 x with
  | .ok md => .ok md
  | .error m =>
    if m.startsWith "unbound module" then failWith ("unknown module " ++ x)
    else if m.startsWith "not a module" then failWith (x ++ " is not a module")
    else failWith m

/-- the level parameter `x` of a segment: fixed in `vs`, otherwise from the segment's environment -/
def segLvl (md : Mod) (vs : List (String × Val)) (x : String) : Lvl :=
  match vs.lookup x with
  | some (.lvl l) => l
  | _ => lookupLvl md.env x

/-- the units of a segment body, walked in order with its groups -/
def itemUnits (md : Mod) : List Item := md.items.toList

/-- cumulativity, at the top only -/
def sub (fuel : Nat) (cx : Cx) (t' t : Val) : Bool :=
  let outer := fun (a b : Val) => match a, b with
    | .U l, .U m => cx.th.leq l m
    | _, _ => conv' fuel cx.cc a b
  convNames fuel cx.cc t' t || compareBy fuel cx.cc outer t' t

/-- a constructor's target indices must be convertible with the indices of
the expected type -/
def checkConIndices (fuel : Nat) (cx : Cx) (c : String) (as : List Exp) (tel : List (String × Exp))
    (es : List Exp) (ix : List (String × Exp)) (r : Env) (t : Val) : Res Unit :=
  if ix.isEmpty then pure () else
  let got := es.map (eval fuel (telEnv r tel (as.map cx.ev)))
  let want := sumIndices ix r
  let pairs := got.zip want
  if pairs.all (fun (g, w) => conv fuel cx.cc g w) then pure ()
  else failWith ("constructor " ++ c ++ " builds an element at the indices  "
    ++ " ".intercalate (got.map cx.showV) ++ "  , not at the indices of " ++ cx.showV t
    ++ String.join (pairs.filter (fun (g, w) => !conv fuel cx.cc g w) |>.map fun (g, w) =>
        "\n  not convertible:  " ++ cx.showV g ++ "   /=   " ++ cx.showV w))

/-- the branch of the eliminator of a record type -/
def recordBranch (fuel : Nat) (cx : Cx) (d : Val) (xs : List String) : Option (Cx × Val) :=
  match d with
  | .segT md fs =>
    match md.kind with
    | .record hs =>
      if xs.length != md.recordFieldNames.length then none else
      let rec go (c : Cx) (r : Env) : List Item → List String → Option (Cx × Val)
        | [], [] => some (c, .inst md r)
        | .grp g :: us, ys => go c (mkGroup fuel r g) us ys
        | .one u :: us, ys =>
          match u with
          | .par _ p a =>
            if hs.contains p then
              match fs.lookup p with
              | some v => go c (.var r p v) us ys
              | none => none
            else
              match ys with
              | y :: ys' =>
                match fs.lookup p with
                | some v => go { c with env := .var c.env y v, tys := c.tys.insert y (eval fuel r a) }
                    (.var r p v) us ys'
                | none =>
                  let (c', g) := c.extVar y (eval fuel r a)
                  go c' (.var r p g) us ys'
              | [] => none
          | .lvl p =>
            match fs.lookup p with
            | some (.lvl l) => go c (.lvl r p l) us ys
            | _ => none
          | _ => go c r us ys
        | [], _ :: _ => none
      go cx md.env (itemUnits md) xs
    | .module => none
  | _ => none

/-- the recursive results of a branch, as variables of their types -/
def recCx (fuel : Nat) (cx0 : Cx) (t c : String) (tel : List (String × Exp)) (r : Env)
    (f : Val) (vs : List Val) (rs : List RecR) : Res Cx :=
  let fieldEnv := fun (j : Nat) => (((tel.zip vs).take j)).foldl (fun e ((z, _), v) => .var e z v) r
  rs.foldlM (fun cx (rr : RecR) =>
    match rr with
    | .mk j n _ y =>
      if j < 0 then failWith ("split: the recursive results of " ++ c ++ " are not annotated (internal)")
      else
        let jn := j.toNat
        let vj := vs.getD jn default
        let ty := if n == 0 then vapp fuel f vj
          else eval fuel (.var (.var (fieldEnv jn) (recFld t c j) vj) (recMot t c j) f)
                 (recTyExp t c j 0 (tel.getD jn ("", .hole)).2)
        pure (cx.extVar y ty).1) cx0

/-- the recursive results of a branch of a split on an indexed family, as variables of their types -/
def recCxI (fuel : Nat) (cx0 : Cx) (si t c : String) (k : Nat) (tel : List (String × Exp)) (r : Env)
    (ty : Val) (vs : List Val) (rs : List RecR) : Res Cx :=
  let fieldEnv := fun (j : Nat) => telEnv r (tel.take j) vs
  rs.foldlM (fun cx (rr : RecR) =>
    match rr with
    | .mk j n es y =>
      if j < 0 then failWith ("split: the recursive results of " ++ c ++ " are not annotated (internal)")
      else do
        let jn := j.toNat
        let ft := (tel.getD jn ("", .hole)).2
        let fe := fieldEnv jn
        if recIdxAgree cx si c j k fe ft es then pure ()
        else failWith ("split: the indices of the recursive field " ++ toString (jn + 1) ++ " of " ++ c
          ++ " are not annotated (internal)")
        let rty ← if n == 0 then pure (motiveAt cx ty ((lastArgs k ft).map (eval fuel fe) ++ [vs.getD jn default]))
          else match motiveLam cx k ty with
            | some mot => pure (eval fuel (.var (.var fe (recFld t c j) (vs.getD jn default)) (recMot t c j) mot)
                (recTyExp t c j k ft))
            | none => failWith ("split: the recursive function field " ++ toString (jn + 1) ++ " of " ++ c
                ++ " needs the type of the split written as products"
                ++ "  (i1 : I1) .. (ik : Ik) -> (x : D ps i1 .. ik) -> P")
        pure (cx.extVar y rty).1) cx0

/-- enter a mutual group: the members are in the environment and their
types in the context -/
def enterGroup (fuel : Nat) (cx : Cx) (g : Grp) : Cx :=
  let r := mkGroup fuel cx.env g
  let tys := g.units.foldl (fun m u => match u with
    | .defn i _ a _ => m.insert i (eval fuel r a)
    | _ => m) cx.tys
  { cx with env := r, tys := tys }

/-- a module without parameters is used bare: its constraints are checked
at every use, in the theory of the use -/
def assumed (cx : Cx) (m : MExp) (md : Mod) : Res Mod :=
  match md.inst with
  | some r =>
    if hasParams md.units then pure md else
    let bad := md.units.flatMap (fun u => match u with
      | .cstr cs => (cs.map (evalCs r)).filter (fun c => !cx.th.validCstr c)
      | _ => [])
    if bad.isEmpty then pure md
    else failWith ("the module " ++ showM m ++ " assumes the constraint "
      ++ commaSep (bad.map fun c => prettyCs c.toCs) ++ ", which is not valid here")
  | none => pure md

mutual

/-- check that a term is a type (possibly large) -/
def checkType (fuel : Nat) (cx : Cx) (e : Exp) : Res Unit :=
  match fuel with
  | 0 => failWith "out of fuel"
  | fuel + 1 =>
    match e with
    | .pi x a b => do
      checkType fuel cx a
      checkType fuel (cx.extVar x (cx.ev a)).1 b
    | .sig x a b => do
      checkType fuel cx a
      checkType fuel (cx.extVar x (cx.ev a)).1 b
    | .lpi a b => checkType fuel (cx.extLvl a).1 b
    | .cpi cs b => do
      let vs ← cs.mapM (checkCs cx)
      checkType fuel (cx.addCs vs) b
    | .segT m fs => do let _ ← checkSegT fuel cx m fs; pure ()
    | .letE g b => do
      let cx' ← checkLocal fuel cx g
      checkType fuel cx' b
    | _ => do
      let t ← inferD fuel cx e
      match cx.force t with
      | .U _ => pure ()
      | t' => failWith ("not a type: " ++ pretty e ++ "\n  it has type " ++ cx.showV t')

/-- the level of a small type -/
def inferSort (fuel : Nat) (cx : Cx) (e : Exp) : Res Lvl :=
  match fuel with
  | 0 => failWith "out of fuel"
  | fuel + 1 => do
    let t ← inferD fuel cx e
    match cx.force t with
    | .U l => pure l
    | t' => failWith ("not a small type: " ++ pretty e ++ "\n  it has type " ++ cx.showV t')

/-- check a term against a type: discharge constraint products, then infer or check by the form of the term -/
def check (fuel : Nat) (cx : Cx) (e : Exp) (t0 : Val) : Res Unit :=
  match fuel with
  | 0 => failWith "out of fuel"
  | fuel + 1 =>
    match whnfFolded fuel t0 with
    | .cpi cs a => check fuel (cx.addCs cs) e a
    | _ => if inferable e then checkInfer fuel cx e t0 else checkW fuel cx e t0

/-- check a term against a type by the forms of both (introductions, data types, splits, let) -/
def checkW (fuel : Nat) (cx : Cx) (e : Exp) (t0 : Val) : Res Unit :=
  match fuel with
  | 0 => failWith "out of fuel"
  | fuel + 1 =>
    let t := cx.force t0
    match e, t with
    -- an abstraction is typed: its domain is a type, the domain of the
    -- product it is checked against
    | .lam x d b, .pi a y bb r => do
      checkDomain fuel cx x d a
      let (cx', v) := cx.extVar x a
      check fuel cx' b (capp fuel y bb r v)
    | .llam x b, .lpi y bb r =>
      let (cx', l) := cx.extLvl x
      check fuel cx' b (lcapp fuel y bb r l)
    | .pi x a b, .U _ => do
      check fuel cx a t
      check fuel (cx.extVar x (cx.ev a)).1 b t
    | .sig x a b, .U _ => do
      check fuel cx a t
      check fuel (cx.extVar x (cx.ev a)).1 b t
    | .pair a b, .sig ta y bb r => do
      check fuel cx a ta
      check fuel cx b (capp fuel y bb r (cx.ev a))
    | .refl a, .idT ta x y => do
      check fuel cx a ta
      let va := cx.ev a
      let c1 := conv fuel cx.cc va x
      let c2 := conv fuel cx.cc va y
      if c1 && c2 then pure ()
      else failWith ("refl " ++ pretty a ++ " does not prove " ++ cx.showV t0 ++
        String.join ((if c1 then [] else [(va, x)]) ++ (if c2 then [] else [(va, y)]) |>.map fun (l, r) =>
          "\n  not convertible (no constant unfolded):  " ++ cx.showV l ++ "   /=   " ++ cx.showV r))
    | .sum _ ix cs, .U _ =>
      cs.forM fun (.mk c tel es) => do
        checkTelIn fuel cx tel t
        checkTargets fuel cx c tel ix es
    | .con c as, .sum _ _ ix cs r =>
      match conOf c cs with
      | none => failWith ("constructor " ++ c ++ " is not in " ++ cx.showV t)
      | some (tel, es) => do
        checkArgs fuel cx as tel r
        checkConIndices fuel cx c as tel es ix r t0
    | .split si k bs _, .pi dom y bb r =>
      let d := cx.force dom
      match splitIndices fuel cx k (bs.map Branch.c) t d with
      | .error msg => failWith msg
      | .ok n =>
        if n > 0 then
          if k != n then failWith ("split: not annotated with its " ++ toString n ++ " indices (internal)")
          else checkSplitI fuel cx si n bs t
        else if k > 0 then failWith "split: annotated with indices, but not on an indexed family (internal)"
        else
          match d with
          | .sum st _ [] cs rs => checkSplit fuel cx st bs (cs.map fun l => (l.c, l.tel)) rs (.lam dom y bb r)
          | .sum .. => failWith ("split: " ++ " ".intercalate (bs.map Branch.c)
              ++ " are not the constructors of the indexed family " ++ cx.showV dom)
          | d =>
            match bs with
            | [.mk _ _ (_ :: _) _] => failWith "split on a record: a record has no recursive results"
            | [.mk _ xs _ b] =>
              match recordBranch fuel cx d xs with
              | some (cx', el) => check fuel cx' b (capp fuel y bb r el)
              | none =>
                match d with
                | .segT md _ =>
                  match md.kind with
                  | .record _ => failWith ("the pattern binds " ++ toString xs.length ++ " variables; the fields of "
                      ++ cx.showV d ++ " are " ++ " ".intercalate md.recordFieldNames
                      ++ " (its parameters are given by the type)")
                  | _ => failWith ("split on a non-sum type " ++ cx.showV d)
                | _ => failWith ("split on a non-sum type " ++ cx.showV d)
            | _ => failWith ("split on a non-sum type " ++ cx.showV d)
    | .letE g b, _ => do
      let cx' ← checkLocal fuel cx g
      check fuel cx' b t
    | _, _ => checkInfer fuel cx e t0

/-- infer the type and compare it with the expected one -/
def checkInfer (fuel : Nat) (cx : Cx) (e : Exp) (t0 : Val) : Res Unit :=
  match fuel with
  | 0 => failWith "out of fuel"
  | fuel + 1 => do
    let t' ← inferD fuel cx e
    let t := cx.force t0
    -- the typing of an element against R[F]: a field fixed in the expected
    -- type but not in the inferred one is compared with the element's value
    let fixedByValue := fun (_ : Unit) =>
      match cx.force t', t with
      | .segT m1 f1, .segT m2 f2 =>
        m1.id == m2.id && convs fuel cx.cc m1.dyn m2.dyn
          && f1.all (fun (x, _) => f2.any (·.1 == x))
          && f2.all fun (x, v) => match f1.lookup x with
            | some v' => conv fuel cx.cc v' v
            | none => conv fuel cx.cc (vproj fuel (cx.ev e) x) v
      | _, _ => false
    if sub fuel cx t' t0 || fixedByValue () then pure ()
    else failWith ("type mismatch for  " ++ pretty e ++
      "\n  expected : " ++ cx.showV t0 ++
      "\n  inferred : " ++ cx.showV t' ++
      "\n  (no constant unfolded; they are not convertible)")

/-- discharge constraint products: t : [psi]A  is  t : A  once psi is valid -/
def inferD (fuel : Nat) (cx : Cx) (e : Exp) : Res Val :=
  match fuel with
  | 0 => failWith "out of fuel"
  | fuel + 1 => do
    let t ← infer fuel cx e
    let rec discharge (fuel : Nat) (t : Val) : Res Val :=
      match fuel with
      | 0 => failWith "out of fuel"
      | fuel + 1 =>
        match whnfFolded fuel t with
        | .cpi cs a =>
          if cs.all (cx.th.validCstr) then discharge fuel a
          else failWith ("constraint not valid here: " ++ cx.showV (.cpi cs a) ++ "\n  for " ++ pretty e)
        | _ => pure t
    discharge fuel t

/-- infer the type of a term -/
def infer (fuel : Nat) (cx : Cx) (e : Exp) : Res Val :=
  match fuel with
  | 0 => failWith "out of fuel"
  | fuel + 1 =>
    match e with
    | .U l => do
      checkLv cx l
      pure (.U (evalLv cx.env l).suc)
    | .var x => match cx.tys.find? x with
      | some t => pure t
      | none => failWith ("no type for " ++ x)
    | .app f a => do
      let tf ← inferD fuel cx f
      match cx.force tf with
      | .pi ta x b r => do
        check fuel cx a ta
        pure (capp fuel x b r (cx.ev a))
      | t' => failWith ("not a function: " ++ pretty f ++ "\n  it has type " ++ cx.showV t')
    | .lapp f l => do
      checkLv cx l
      let tf ← inferD fuel cx f
      match cx.force tf with
      | .lpi x b r => pure (lcapp fuel x b r (evalLv cx.env l))
      | t' => failWith ("not level-polymorphic: " ++ pretty f ++ "\n  it has type " ++ cx.showV t')
    | .pi x a b => do
      let la ← inferSort fuel cx a
      let lb ← inferSort fuel (cx.extVar x (cx.ev a)).1 b
      pure (.U (Lvl.max la lb))
    | .sig x a b => do
      let la ← inferSort fuel cx a
      let lb ← inferSort fuel (cx.extVar x (cx.ev a)).1 b
      pure (.U (Lvl.max la lb))
    | .idT a x y => do
      let l ← inferSort fuel cx a
      let va := cx.ev a
      check fuel cx x va
      check fuel cx y va
      pure (.U l)
    | .refl a => do
      let ta ← inferD fuel cx a
      let va := cx.ev a
      pure (.idT ta va va)
    | .idJ a x c d y p => do
      let _ ← inferSort fuel cx a
      let va := cx.ev a
      let vx := cx.ev x
      check fuel cx x va
      checkMotive fuel cx c va vx
      let vc := cx.ev c
      check fuel cx d (vapp fuel (vapp fuel vc vx) (.refl vx))
      check fuel cx y va
      check fuel cx p (.idT va vx (cx.ev y))
      pure (vapp fuel (vapp fuel vc (cx.ev y)) (cx.ev p))
    | .fst a => do
      let t ← inferD fuel cx a
      match cx.force t with
      | .sig ta .. => pure ta
      | t' => failWith ("not a pair: " ++ pretty a ++ " : " ++ cx.showV t')
    | .snd a => do
      let t ← inferD fuel cx a
      match cx.force t with
      | .sig _ x b r => pure (capp fuel x b r (vfst (cx.ev a)))
      | t' => failWith ("not a pair: " ++ pretty a ++ " : " ++ cx.showV t')
    | .proj a l => do
      let t ← inferD fuel cx a
      match cx.force t with
      | .segT md fs =>
        match md.isDerived l, memberUnit md.units l with
        | true, some (.defn _ _ ty _) => pure (eval fuel (selfEnvFixed fuel md fs fs (cx.ev a)) ty)
        | _, _ =>
          let v := cx.ev a
          let r := match v with
            | .inst _ r' => r'
            | _ => instUnits fuel md.env md.items.toList
                ((paramNames md.units).map fun p => (fs.lookup p).getD (vproj fuel v p))
          match memberUnit md.units l with
          | some (.defn _ _ ty _) => pure (eval fuel r ty)
          | some (.par _ _ ty) => pure (eval fuel r ty)
          | _ => failWith ("no member " ++ l ++ " in " ++ cx.showV t)
      | t' => failWith ("not a record: " ++ pretty a ++ " : " ++ cx.showV t')
    | .mem m as l a => do
      let t ← inferD fuel cx a
      let bad := fun (t' : Val) =>
        failWith ("the member " ++ l ++ " of " ++ pretty a ++ " is not one of its record: " ++ cx.showV t')
      match cx.force t with
      | t'@(.segT md fs) =>
        match evalMod fuel cx.env m with
        | .ok md' =>
          let hs := paramNames md'.headUnits
          if md'.id == md.id && convs fuel cx.cc md'.dyn md.dyn && hs.length == as.length
              && (hs.zip as).all (fun (p, e) => match fs.lookup p with
                  | some v => conv fuel cx.cc (evalArg fuel cx.env e) v
                  | none => false) then
            infer fuel cx (.proj a l)
          else bad t'
        | .error _ => bad t'
      | t' => bad t'
    | .letE g b => do
      let cx' ← checkLocal fuel cx g
      infer fuel cx' b
    | .segT m fs => do
      let (md, vs) ← checkSegT fuel cx m fs
      match cx.segSort.find? md.id with
      | none => failWith ("no sort known for the segment " ++ showM m)
      | some ps =>
        let rs := ps.filter (fun (x, _) => !(vs.map (·.1)).contains x)
        match rs.mapM (fun (_, r) => r.get) with
        | .ok ls => pure (.U (Lvl.subst (segLvl md vs) (ls.foldr Lvl.max Lvl.zero)))
        | .error _ => failWith ("the segment " ++ showM m ++ " has a large free parameter: it is not in a universe")
    | .new m => do
      let md ← checkMod fuel cx m
      match md.kind with
      | .module => failWith ("new " ++ showM m ++ ": a module; declare it with `record`")
      | .record _ => pure ()
      let r ← instOf md
      pure (.segT md ((paramNames md.headUnits).map fun p => (p, lookupDyn r p)))
    | .acc m x => do
      let md ← checkMod fuel cx m
      let ri ← instOf md
      match memberUnit md.units x with
      | some (.defn _ _ a _) => pure (eval fuel ri a)
      | some (.par _ _ a) => pure (eval fuel ri a)
      | _ => failWith ("no member " ++ x ++ " in the module")
    | _ => failWith ("cannot infer a type for  " ++ pretty e)

/-- a segment type  M[x := e, ..] -/
def checkSegT (fuel : Nat) (cx : Cx) (m : MExp) (fs : List (String × Arg)) : Res (Mod × List (String × Val)) :=
  match fuel with
  | 0 => failWith "out of fuel"
  | fuel + 1 => do
    let md ← checkModHead fuel cx m
    let ps := paramNames md.units
    match fs.find? (fun (x, _) => !ps.contains x) with
    | some (x, _) => failWith ("the segment " ++ showM m ++ " has no parameter " ++ x)
    | none => pure ()
    match md.kind with
    | .module => failWith (showM m ++ " is a module; declare it with `record` to use it as a type")
    | .record hs =>
      match hs.filter (fun h => !(fs.map (·.1)).contains h) with
      | [] => pure ()
      | missing => failWith ("the record " ++ showM m ++ " needs its parameters " ++ " ".intercalate missing)
    let rec go (fuel : Nat) (r : Env) (us : List Item) : Res (List (String × Val)) :=
      match fuel with
      | 0 => failWith "out of fuel"
      | fuel + 1 =>
        match us with
        | [] => pure []
        | .grp g :: us => go fuel (mkGroup fuel r g) us
        | .one u :: us =>
          match u with
          | .par i x a =>
            match fs.lookup x with
            | some (.tm e) => do
              match (freeNamesE a).find? (fun y => match lookupDyn r y with
                  | .const c [] => c.startsWith "?"
                  | _ => false) with
              | some y => failWith ("the field " ++ x ++ " of " ++ showM m ++ " can be fixed only if "
                  ++ y ++ " is fixed too: its type mentions " ++ y)
              | none => pure ()
              inCtx ("in the field " ++ x) (check fuel cx e (eval fuel r a))
              let v := cx.ev e
              let vs ← go fuel (.var r x v) us
              pure ((x, v) :: vs)
            | some (.lv _) => failWith ("the field " ++ x ++ " is not a level")
            | none => go fuel (.var r x (.const ("?" ++ i) [])) us
          | .lvl x =>
            match fs.lookup x with
            | some (.lv l) => do
              checkLv cx l
              let v := evalLv cx.env l
              let vs ← go fuel (.lvl r x v) us
              pure ((x, .lvl v) :: vs)
            | _ => failWith ("the level parameter " ++ x ++ " of " ++ showM m ++ " must be given")
          | .cstr cs =>
            let vs := cs.map (evalCs r)
            if vs.all cx.th.validCstr then go fuel r us
            else failWith ("the levels do not satisfy the constraint "
              ++ commaSep (vs.map fun c => prettyCs c.toCs))
          | _ => go fuel r us
    let vs ← go fuel md.env (itemUnits md)
    pure (md, vs)

/-- the domain `d` written in an abstraction  `\ (x : d) -> ..`  is a type, and
it is the domain `a` of the product the abstraction is checked against -/
def checkDomain (fuel : Nat) (cx : Cx) (x : String) (d : Exp) (a : Val) : Res Unit :=
  match fuel with
  | 0 => failWith "out of fuel"
  | fuel + 1 => do
    inCtx ("in the domain of the abstraction over " ++ binderName x) (checkType fuel cx d)
    -- with the locks, then without them: a domain written back as the body
    -- of a definition locked here is still that definition (a lock is a
    -- strategy)
    if conv fuel cx.cc (cx.ev d) a || conv fuel { cx.cc with s := {} } (cx.ev d) a then pure ()
    else failWith ("the abstraction over " ++ binderName x ++ " has the domain  " ++ pretty d
      ++ "\n  but the product it is checked against has the domain  " ++ cx.showV a
      ++ "\n  (no constant unfolded; they are not convertible)")

/-- the motive of J:  (z : A) -> Id A a z -> type -/
def checkMotive (fuel : Nat) (cx : Cx) (c : Exp) (va vx : Val) : Res Unit :=
  match fuel with
  | 0 => failWith "out of fuel"
  | fuel + 1 =>
    match c with
    | .lam z dz (.lam q dq body) => do
      checkDomain fuel cx z dz va
      let (cx1, vz) := cx.extVar z va
      checkDomain fuel cx1 q dq (.idT va vx vz)
      let (cx2, _) := cx1.extVar q (.idT va vx vz)
      checkType fuel cx2 body
    | .lam z dz body => do
      -- a motive with one binder,  \ z -> body  with body a family over the
      -- paths (eta-equal to  \ z q -> body q ): bind z, then the type of body
      -- must be  (q : Id A x z) -> U _
      checkDomain fuel cx z dz va
      let (cx1, vz) := cx.extVar z va
      let t ← inferD fuel cx1 body
      match cx1.force t with
      | .pi a2 x2 b2 r2 => do
        if conv fuel cx1.cc a2 (.idT va vx vz) then pure ()
        else failWith "J: the motive has the wrong second domain"
        let (cx2, vq) := cx1.extVar "$q" a2
        match cx2.force (capp fuel x2 b2 r2 vq) with
        | .U _ => pure ()
        | _ => failWith "J: the motive does not land in a universe"
      | _ => failWith "J: the motive takes two arguments"
    | _ => do
      let t ← inferD fuel cx c
      match cx.force t with
      | .pi a1 x b r => do
        if conv fuel cx.cc a1 va then pure () else failWith "J: the motive has the wrong domain"
        let (cx1, vz) := cx.extVar "$z" va
        match cx1.force (capp fuel x b r vz) with
        | .pi a2 x2 b2 r2 => do
          if conv fuel cx1.cc a2 (.idT va vx vz) then pure ()
          else failWith "J: the motive has the wrong second domain"
          let (cx2, vq) := cx1.extVar "$q" a2
          match cx2.force (capp fuel x2 b2 r2 vq) with
          | .U _ => pure ()
          | _ => failWith "J: the motive does not land in a universe"
        | _ => failWith "J: the motive takes two arguments"
      | _ => failWith "J: the motive is not a function"

/-- check a telescope whose types lie in the universe `t` -/
def checkTelIn (fuel : Nat) (cx : Cx) (tel : List (String × Exp)) (t : Val) : Res Unit :=
  match fuel with
  | 0 => failWith "out of fuel"
  | fuel + 1 =>
    match tel with
    | [] => pure ()
    | (x, a) :: tel => do
      check fuel cx a t
      checkTelIn fuel (cx.extVar x (cx.ev a)).1 tel t

/-- check the arguments of a constructor against its telescope of fields -/
def checkArgs (fuel : Nat) (cx : Cx) (as : List Exp) (tel : List (String × Exp)) (r : Env) : Res Unit :=
  match fuel with
  | 0 => failWith "out of fuel"
  | fuel + 1 =>
    match as, tel with
    | [], [] => pure ()
    | a :: as, (x, ta) :: tel => do
      check fuel cx a (eval fuel r ta)
      checkArgs fuel cx as tel (.var r x (cx.ev a))
    | _, _ => failWith "constructor applied to the wrong number of arguments"

/-- formation: the target of a constructor has the index types -/
def checkTargets (fuel : Nat) (cx0 : Cx) (c : String) (tel ix : List (String × Exp)) (es : List Exp) :
    Res Unit :=
  match fuel with
  | 0 => failWith "out of fuel"
  | fuel + 1 =>
    if ix.isEmpty && es.isEmpty then pure () else
    if es.length != ix.length then
      failWith ("constructor " ++ c ++ ": its target has " ++ toString es.length
        ++ " indices, the family has " ++ toString ix.length)
    else
      let cxF := tel.foldl (fun cx (x, a) => (cx.extVar x (cx.ev a)).1) cx0
      let rec go (fuel : Nat) (r : Env) (ix : List (String × Exp)) (es : List Exp) : Res Unit :=
        match fuel with
        | 0 => failWith "out of fuel"
        | fuel + 1 =>
          match ix, es with
          | (i, ia) :: ix', e :: es' => do
            inCtx ("in the target of the constructor " ++ c) (check fuel cxF e (eval fuel r ia))
            go fuel (.var r i (cxF.ev e)) ix' es'
          | _, _ => pure ()
      go fuel cxF.env ix es

/-- every branch is for a constructor of the data type, and every
constructor has its branch -/
def checkSplit (fuel : Nat) (cx : Cx) (t : String) (bs : List Branch) (cs : List (String × List (String × Exp)))
    (r : Env) (f : Val) : Res Unit :=
  -- (f: the motive, a function on the data type)
  match fuel with
  | 0 => failWith "out of fuel"
  | fuel + 1 =>
    match bs.find? (fun b => !(cs.map (·.1)).contains b.c) with
    | some b => failWith ("split: " ++ b.c ++ " is not a constructor of this data type")
    | none =>
      cs.forM fun (c, tel) =>
        match findBranch c bs with
        | none => failWith ("split: missing the branch for " ++ c)
        | some (xs, rs, body) => do
          let (cx', vs) ← openTel cx xs tel r
          let cx'' ← recCx fuel cx' t c tel r f vs rs
          match check fuel cx'' body (vapp fuel f (.con c vs)) with
          | .error msg => failWith ("in the branch  " ++ c ++ "  of the split:\n" ++ msg)
          | .ok () => pure ()

/-- a split on a family with k indices -/
def checkSplitI (fuel : Nat) (cx : Cx) (si : String) (k : Nat) (bs : List Branch) (t : Val) : Res Unit :=
  match fuel with
  | 0 => failWith "out of fuel"
  | fuel + 1 =>
    let (cxI, _, rest) := peelGens cx k t
    match cxI.force rest with
    | .pi dom .. =>
      match cxI.force dom with
      | .sum st _ _ cs r =>
        match bs.find? (fun b => !(conNames cs).contains b.c) with
        | some b => failWith ("split: " ++ b.c ++ " is not a constructor of this data type")
        | none =>
          cs.forM fun (.mk c tel es) =>
            match findBranch c bs with
            | none => failWith ("split: missing the branch for " ++ c)
            | some (xs, rs, body) => do
              let (cx', vs) ← openTel cxI xs tel r
              let ivs := es.map (eval fuel (telEnv r tel vs))
              let cx'' := { cx' with env := recIdxBind si ivs cx'.env }
              let cx3 ← recCxI fuel cx'' si st c k tel r t vs rs
              match check fuel cx3 body (motiveAt cxI t (ivs ++ [.con c vs])) with
              | .error msg => failWith ("in the branch  " ++ c ++ "  of the split:\n" ++ msg)
              | .ok () => pure ()
      | _ => failWith "split: not on an indexed family (internal)"
    | _ => failWith "split: not on an indexed family (internal)"

/-- a let: a group of definitions, checked, then in scope -/
def checkLocal (fuel : Nat) (cx : Cx) (g : Grp) : Res Cx :=
  match fuel with
  | 0 => failWith "out of fuel"
  | fuel + 1 => do
    let cx' := enterGroup fuel cx g
    g.units.toList.forM fun u =>
      match u with
      | .defn _ x a b => do
        inCtx ("in the type of " ++ x) (checkType fuel cx' a)
        inCtx ("in the definition of " ++ x) (check fuel cx' b (cx'.ev a))
      | _ => failWith "only definitions may appear in a let"
    pure cx'

/-- check a module expression that must be fully applied (instantiated) -/
def checkMod (fuel : Nat) (cx : Cx) (m : MExp) : Res Mod :=
  match fuel with
  | 0 => failWith "out of fuel"
  | fuel + 1 => do
    let md ← checkModHead fuel cx m
    match md.inst with
    | some _ => pure md
    | none => failWith ("the module " ++ showM m ++ " needs arguments")

/-- check a module expression, possibly without its arguments -/
def checkModHead (fuel : Nat) (cx : Cx) (m : MExp) : Res Mod :=
  match fuel with
  | 0 => failWith "out of fuel"
  | fuel + 1 =>
    match m with
    | .var x => do assumed cx m (← lookupModCx x cx.env)
    | .sub n x => do
      let md ← checkMod fuel cx n
      let ri ← instOf md
      assumed cx m (← lookupModCx x ri)
    | .app n as => do
      let md ← checkModHead fuel cx n
      match md.inst with
      | some _ =>
        if !hasParams md.units then failWith ("the module " ++ showM n ++ " takes no arguments")
        else do
          let r ← checkInst fuel cx md.env (itemUnits md) as
          pure (md.withInst (some r))
      | none => do
        let r ← checkInst fuel cx md.env (itemUnits md) as
        pure (md.withInst (some r))

/-- the arguments, against the parameters of the body, which is walked in
order and instantiated as it goes -/
def checkInst (fuel : Nat) (cx : Cx) (r0 : Env) (us0 : List Item) (as0 : List Arg) : Res Env :=
  match fuel with
  | 0 => failWith "out of fuel"
  | fuel + 1 =>
    let rec go (fuel : Nat) (r : Env) (us : List Item) (as : List Arg) : Res Env :=
      match fuel with
      | 0 => failWith "out of fuel"
      | fuel + 1 =>
        match us, as with
        | [], [] => pure r
        | [], _ => failWith "too many arguments for the module"
        | .grp g :: us, as => go fuel (mkGroup fuel r g) us as
        | .one u :: us, as =>
          match u, as with
          | .par _ x a, .tm e :: as' => do
            inCtx ("in the argument for " ++ x) (check fuel cx e (eval fuel r a))
            go fuel (.var r x (cx.ev e)) us as'
          | .par _ x _, _ => failWith ("the module expects a term argument for " ++ x)
          | .lvl x, .lv l :: as' => do
            checkLv cx l
            go fuel (.lvl r x (evalLv cx.env l)) us as'
          | .lvl x, _ => failWith ("the module expects a level argument for " ++ x)
          | .cstr cs, _ =>
            let vs := cs.map (evalCs r)
            if vs.all cx.th.validCstr then go fuel r us as
            else failWith ("the arguments do not satisfy the constraint "
              ++ commaSep (vs.map fun c => prettyCs c.toCs))
          | _, _ => go fuel r us as
    go fuel r0 us0 as0

end

end Unit
