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

public section

namespace Unit

/-- the names occurring free in an expression -/
partial def freeNamesE (e0 : Exp) : List String :=
  let rec lv (bs : List String) : Lv → List String
    | .var x => if bs.contains x then [] else [x]
    | .suc m => lv bs m
    | .max a b => lv bs a ++ lv bs b
    | .zero => []
  let rec go (bs : List String) (e : Exp) : List String :=
    let arg := fun (bs : List String) (a : Arg) => match a with
      | .tm a => go bs a
      | .lv l => lv bs l
    let rec me (bs : List String) : MExp → List String
      | .var x => if bs.contains x then [] else [x]
      | .sub n _ => me bs n
      | .app n as => me bs n ++ as.flatMap (arg bs)
    let rec tel (bs : List String) : List (String × Exp) → List String
      | [] => []
      | (x, a) :: t => go bs a ++ tel (x :: bs) t
    match e with
    | .var x => if bs.contains x then [] else [x]
    | .U l => lv bs l
    | .app a b => go bs a ++ go bs b
    | .lam x b => go (x :: bs) b
    | .pi x a b => go bs a ++ go (x :: bs) b
    | .sig x a b => go bs a ++ go (x :: bs) b
    | .letE g b =>
      let us := g.units.toList
      let bs' := us.map Decl.name ++ bs
      us.flatMap (fun u => match u with
        | .defn _ _ a t => go bs' a ++ go bs' t
        | _ => []) ++ go bs' b
    | .sum _ ix cs => tel bs ix ++ cs.flatMap fun (.mk _ t es) =>
        tel bs t ++ es.flatMap (go (t.map (·.1) ++ bs))
    | .con _ as => as.flatMap (go bs)
    | .split _ _ br _ => br.flatMap fun (.mk _ xs rs b) => go (xs ++ recNames rs ++ bs) b
    | .pair a b => go bs a ++ go bs b
    | .fst a => go bs a
    | .snd a => go bs a
    | .proj a _ => go bs a
    | .projU a _ => go bs a
    | .mem m as _ a => me bs m ++ as.flatMap (arg bs) ++ go bs a
    | .idT a x y => go bs a ++ go bs x ++ go bs y
    | .refl a => go bs a
    | .idJ a x c d y p => [a, x, c, d, y, p].flatMap (go bs)
    | .lpi x a => go (x :: bs) a
    | .llam x a => go (x :: bs) a
    | .lapp a l => go bs a ++ lv bs l
    | .cpi cs a => cs.flatMap (fun c => lv bs c.l ++ lv bs c.m) ++ go bs a
    | .acc m _ => me bs m
    | .segT m fs => me bs m ++ fs.flatMap (fun (_, a) => arg bs a)
    | .new m => me bs m
    | .hole => []
    | .unfilled => []
  go [] e0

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
def sumIndices (ix : List (String × Exp)) (r : Env) : List Val := ix.map fun (x, _) => lookupVal r x

/-- a fresh variable of type a, not bound to a name -/
def freshIdx (cx : Cx) (a : Val) : Cx × Val :=
  ({ cx with k := cx.k + 1 }, etaV a (.gen cx.k))

/-- open the first `n` binders of a function type at fresh variables: the extended context, the variables and the remaining type -/
partial def peelGens (cx : Cx) (n : Nat) (t : Val) : Cx × List Val × Val :=
  if n == 0 then (cx, [], t) else
  match cx.force t with
  | .pi a x b r =>
    let (cx', g) := freshIdx cx a
    let (cx'', gs, rest) := peelGens cx' (n - 1) (capp x b r g)
    (cx'', g :: gs, rest)
  | w => (cx, [], w)

/-- the type of a split applied to values -/
partial def motiveAt (cx : Cx) (t : Val) : List Val → Val
  | [] => t
  | v :: vs => match cx.force t with
    | .pi _ x b r => motiveAt cx (capp x b r v) vs
    | w => w

/-- the motive as a function of the k indices and the element -/
def motiveLam (cx : Cx) (k : Nat) (t : Val) : Option Val :=
  let rec lams : Nat → Exp → Option Exp
    | 0, e => some e
    | m + 1, e => match e with
      | .pi x _ e' => (lams m e').map (.lam x)
      | _ => none
  match cx.force t with
  | .pi _ z b r => (lams k b).map fun b' => .lam z b' r
  | _ => none

/-- the first binder of t whose type is an indexed family whose labels
include ls -/
partial def peelIndexed (cx0 : Cx) (ls : List String) (t0 : Val) : Option (Res Nat) :=
  let rec go (cx : Cx) (gs : List Val) (t : Val) : Option (Res Nat) :=
    match cx.force t with
    | .pi a x b r =>
      let other := fun (_ : Unit) =>
        let (cx', g) := freshIdx cx a
        go cx' (gs ++ [g]) (capp x b r g)
      match cx.force a with
      | .sum _ _ ix@(_ :: _) cs ra =>
        if ls.all (conNames cs).contains then
          if ix.length != gs.length || !((sumIndices ix ra).zip gs).all (fun (p, q) => eqVal p q) then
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
                | .sum _ _ _ _ r2 => convs cx2.cc ((dynVals ra).drop k) ((dynVals r2).drop k)
                | _ => false
              | _ => false
            if !uniform ix.length then
              some (failWith ("split on " ++ cx.showV a ++ ": the parameters of the family depend on its indices"))
            else some (pure gs.length)
        else other ()
      | _ => other ()
    | _ => none
  go cx0 [] t0

/-- the number of indices a split absorbs, from its type t and the domain d -/
def splitIndices (cx : Cx) (k : Int) (ls : List String) (t d : Val) : Res Nat :=
  let sameSet := fun (a b : List String) => a.all b.contains && b.all a.contains
  if k == 0 then
    match d with
    | .sum _ _ (_ :: _) _ _ => (peelIndexed cx ls t).getD (pure 0)
    | _ => pure 0
  else
    match d with
    | .sum _ _ [] cs _ => if sameSet ls (conNames cs) then pure 0 else (peelIndexed cx ls t).getD (pure 0)
    | _ => (peelIndexed cx ls t).getD (pure 0)

/-- bind the variables of a branch to the fields of a constructor, as fresh variables of their types -/
def openTel (cx : Cx) : List String → List (String × Exp) → Env → Res (Cx × List Val)
  | [], [], _ => pure (cx, [])
  | x :: xs, (y, ta) :: tel, r => do
    let (cx', v) := cx.extVar x (eval r ta)
    let (cx'', vs) ← openTel cx' xs tel (.var r y v)
    pure (cx'', v :: vs)
  | _, _, _ => failWith "split: a branch binds the wrong number of variables"

/-- the indices of a field (ys : Psi) -> d ps es, under its binders bound to
fresh variables named recArg -/
partial def fieldIdx (cx0 : Cx) (si c : String) (j : Int) (k : Nat) (fe0 : Env) (ft0 : Exp) :
    Cx × List Val :=
  let rec go (cx : Cx) (fe : Env) (ft : Exp) (i : Nat) : Cx × List Val :=
    match ft with
    | .pi z a b =>
      let (cx', g) := cx.extVar (recArg si c j i) (eval fe a)
      go cx' (.var fe z g) b (i + 1)
    | _ => (cx, (lastArgs k ft).map (eval fe))
  go cx0 fe0 ft0 1

/-- whether the annotated indices `es` of a recursive result agree with the indices of the field's type -/
def recIdxAgree (cx : Cx) (si c : String) (j : Int) (k : Nat) (fe : Env) (ft : Exp)
    (es : List Exp) : Bool :=
  let (cx', want) := fieldIdx cx si c j k fe ft
  es.length == k && ((es.map cx'.ev).zip want).all fun (a, b) => conv cx'.cc a b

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
  match lookupMod r0 x with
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

mutual

/-- check that a term is a type (possibly large) -/
partial def checkType (cx : Cx) (e : Exp) : Res Unit :=
  match e with
  | .pi x a b => do
    checkType cx a
    checkType (cx.extVar x (cx.ev a)).1 b
  | .sig x a b => do
    checkType cx a
    checkType (cx.extVar x (cx.ev a)).1 b
  | .lpi a b => checkType (cx.extLvl a).1 b
  | .cpi cs b => do
    let vs ← cs.mapM (checkCs cx)
    checkType (cx.addCs vs) b
  | .segT m fs => do let _ ← checkSegT cx m fs; pure ()
  | .letE g b => do
    let cx' ← checkLocal cx g
    checkType cx' b
  | _ => do
    let t ← inferD cx e
    match cx.force t with
    | .U _ => pure ()
    | t' => failWith ("not a type: " ++ pretty e ++ "\n  it has type " ++ cx.showV t')

/-- the level of a small type -/
partial def inferSort (cx : Cx) (e : Exp) : Res Lvl := do
  let t ← inferD cx e
  match cx.force t with
  | .U l => pure l
  | t' => failWith ("not a small type: " ++ pretty e ++ "\n  it has type " ++ cx.showV t')

/-- cumulativity, at the top only -/
partial def sub (cx : Cx) (t' t : Val) : Bool :=
  let outer := fun (a b : Val) => match a, b with
    | .U l, .U m => cx.th.leq l m
    | _, _ => conv' cx.cc a b
  convNames cx.cc t' t || compareBy cx.cc outer t' t

/-- check a term against a type: discharge constraint products, then infer or check by the form of the term -/
partial def check (cx : Cx) (e : Exp) (t0 : Val) : Res Unit :=
  match whnfFolded t0 with
  | .cpi cs a => check (cx.addCs cs) e a
  | _ => if inferable e then checkInfer cx e t0 else checkW cx e t0

/-- check a term against a type by the forms of both (introductions, data types, splits, let) -/
partial def checkW (cx : Cx) (e : Exp) (t0 : Val) : Res Unit :=
  let t := cx.force t0
  match e, t with
  | .lam x b, .pi a y bb r =>
    let (cx', v) := cx.extVar x a
    check cx' b (capp y bb r v)
  | .llam x b, .lpi y bb r =>
    let (cx', l) := cx.extLvl x
    check cx' b (lcapp y bb r l)
  | .pi x a b, .U _ => do
    check cx a t
    check (cx.extVar x (cx.ev a)).1 b t
  | .sig x a b, .U _ => do
    check cx a t
    check (cx.extVar x (cx.ev a)).1 b t
  | .pair a b, .sig ta y bb r => do
    check cx a ta
    check cx b (capp y bb r (cx.ev a))
  | .refl a, .idT ta x y => do
    check cx a ta
    let va := cx.ev a
    let c1 := conv cx.cc va x
    let c2 := conv cx.cc va y
    if c1 && c2 then pure ()
    else failWith ("refl " ++ pretty a ++ " does not prove " ++ cx.showV t0 ++
      String.join ((if c1 then [] else [(va, x)]) ++ (if c2 then [] else [(va, y)]) |>.map fun (l, r) =>
        "\n  not convertible (no constant unfolded):  " ++ cx.showV l ++ "   /=   " ++ cx.showV r))
  | .sum _ ix cs, .U _ =>
    cs.forM fun (.mk c tel es) => do
      checkTelIn cx tel t
      checkTargets cx c tel ix es
  | .con c as, .sum _ _ ix cs r =>
    match conOf c cs with
    | none => failWith ("constructor " ++ c ++ " is not in " ++ cx.showV t)
    | some (tel, es) => do
      checkArgs cx as tel r
      checkConIndices cx c as tel es ix r t0
  | .split si k bs _, .pi dom y bb r =>
    let d := cx.force dom
    match splitIndices cx k (bs.map Branch.c) t d with
    | .error msg => failWith msg
    | .ok n =>
      if n > 0 then
        if k != n then failWith ("split: not annotated with its " ++ toString n ++ " indices (internal)")
        else checkSplitI cx si n bs t
      else if k > 0 then failWith "split: annotated with indices, but not on an indexed family (internal)"
      else
        match d with
        | .sum st _ [] cs rs => checkSplit cx st bs (cs.map fun l => (l.c, l.tel)) rs (y, bb, r)
        | .sum .. => failWith ("split: " ++ " ".intercalate (bs.map Branch.c)
            ++ " are not the constructors of the indexed family " ++ cx.showV dom)
        | d =>
          match bs with
          | [.mk _ _ (_ :: _) _] => failWith "split on a record: a record has no recursive results"
          | [.mk _ xs _ b] =>
            match recordBranch cx d xs with
            | some (cx', el) => check cx' b (capp y bb r el)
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
    let cx' ← checkLocal cx g
    check cx' b t
  | _, _ => checkInfer cx e t0

/-- infer the type and compare it with the expected one -/
partial def checkInfer (cx : Cx) (e : Exp) (t0 : Val) : Res Unit := do
  let t' ← inferD cx e
  let t := cx.force t0
  -- the typing of an element against R[F]: a field fixed in the expected
  -- type but not in the inferred one is compared with the element's value
  let fixedByValue := fun (_ : Unit) =>
    match cx.force t', t with
    | .segT m1 f1, .segT m2 f2 =>
      m1.id == m2.id && convs cx.cc m1.dyn m2.dyn
        && f1.all (fun (x, _) => f2.any (·.1 == x))
        && f2.all fun (x, v) => match f1.lookup x with
          | some v' => conv cx.cc v' v
          | none => conv cx.cc (vproj (cx.ev e) x) v
    | _, _ => false
  if sub cx t' t0 || fixedByValue () then pure ()
  else failWith ("type mismatch for  " ++ pretty e ++
    "\n  expected : " ++ cx.showV t0 ++
    "\n  inferred : " ++ cx.showV t' ++
    "\n  (no constant unfolded; they are not convertible)")

/-- discharge constraint products: t : [psi]A  is  t : A  once psi is valid -/
partial def inferD (cx : Cx) (e : Exp) : Res Val := do
  let t ← infer cx e
  let rec discharge (t : Val) : Res Val :=
    match whnfFolded t with
    | .cpi cs a =>
      if cs.all (cx.th.validCstr) then discharge a
      else failWith ("constraint not valid here: " ++ cx.showV (.cpi cs a) ++ "\n  for " ++ pretty e)
    | _ => pure t
  discharge t

/-- infer the type of a term -/
partial def infer (cx : Cx) (e : Exp) : Res Val :=
  match e with
  | .U l => do
    checkLv cx l
    pure (.U (evalLv cx.env l).suc)
  | .var x => match cx.tys.find? x with
    | some t => pure t
    | none => failWith ("no type for " ++ x)
  | .app f a => do
    let tf ← inferD cx f
    match cx.force tf with
    | .pi ta x b r => do
      check cx a ta
      pure (capp x b r (cx.ev a))
    | t' => failWith ("not a function: " ++ pretty f ++ "\n  it has type " ++ cx.showV t')
  | .lapp f l => do
    checkLv cx l
    let tf ← inferD cx f
    match cx.force tf with
    | .lpi x b r => pure (lcapp x b r (evalLv cx.env l))
    | t' => failWith ("not level-polymorphic: " ++ pretty f ++ "\n  it has type " ++ cx.showV t')
  | .pi x a b => do
    let la ← inferSort cx a
    let lb ← inferSort (cx.extVar x (cx.ev a)).1 b
    pure (.U (Lvl.max la lb))
  | .sig x a b => do
    let la ← inferSort cx a
    let lb ← inferSort (cx.extVar x (cx.ev a)).1 b
    pure (.U (Lvl.max la lb))
  | .idT a x y => do
    let l ← inferSort cx a
    let va := cx.ev a
    check cx x va
    check cx y va
    pure (.U l)
  | .refl a => do
    let ta ← inferD cx a
    let va := cx.ev a
    pure (.idT ta va va)
  | .idJ a x c d y p => do
    let _ ← inferSort cx a
    let va := cx.ev a
    let vx := cx.ev x
    check cx x va
    checkMotive cx c va vx
    let vc := cx.ev c
    check cx d (vapp (vapp vc vx) (.refl vx))
    check cx y va
    check cx p (.idT va vx (cx.ev y))
    pure (vapp (vapp vc (cx.ev y)) (cx.ev p))
  | .fst a => do
    let t ← inferD cx a
    match cx.force t with
    | .sig ta .. => pure ta
    | t' => failWith ("not a pair: " ++ pretty a ++ " : " ++ cx.showV t')
  | .snd a => do
    let t ← inferD cx a
    match cx.force t with
    | .sig _ x b r => pure (capp x b r (vfst (cx.ev a)))
    | t' => failWith ("not a pair: " ++ pretty a ++ " : " ++ cx.showV t')
  | .proj a l => do
    let t ← inferD cx a
    match cx.force t with
    | .segT md fs =>
      match md.isDerived l, memberUnit md.units l with
      | true, some (.defn _ _ ty _) => pure (eval (selfEnvFixed md fs fs (cx.ev a)) ty)
      | _, _ =>
        let v := cx.ev a
        let r := match v with
          | .inst _ r' => r'
          | _ => instUnits md.env md.items.toList
              ((paramNames md.units).map fun p => (fs.lookup p).getD (vproj v p))
        match memberUnit md.units l with
        | some (.defn _ _ ty _) => pure (eval r ty)
        | some (.par _ _ ty) => pure (eval r ty)
        | _ => failWith ("no member " ++ l ++ " in " ++ cx.showV t)
    | t' => failWith ("not a record: " ++ pretty a ++ " : " ++ cx.showV t')
  | .mem m as l a => do
    let t ← inferD cx a
    let bad := fun (t' : Val) =>
      failWith ("the member " ++ l ++ " of " ++ pretty a ++ " is not one of its record: " ++ cx.showV t')
    match cx.force t with
    | t'@(.segT md fs) =>
      match evalMod cx.env m with
      | .ok md' =>
        let hs := paramNames md'.headUnits
        if md'.id == md.id && convs cx.cc md'.dyn md.dyn && hs.length == as.length
            && (hs.zip as).all (fun (p, e) => match fs.lookup p with
                | some v => conv cx.cc (evalArg cx.env e) v
                | none => false) then
          infer cx (.proj a l)
        else bad t'
      | .error _ => bad t'
    | t' => bad t'
  | .letE g b => do
    let cx' ← checkLocal cx g
    infer cx' b
  | .segT m fs => do
    let (md, vs) ← checkSegT cx m fs
    match cx.segSort.find? md.id with
    | none => failWith ("no sort known for the segment " ++ showM m)
    | some ps =>
      let rs := ps.filter (fun (x, _) => !(vs.map (·.1)).contains x)
      match rs.mapM (fun (_, r) => r.get) with
      | .ok ls => pure (.U (Lvl.subst (segLvl md vs) (ls.foldr Lvl.max Lvl.zero)))
      | .error _ => failWith ("the segment " ++ showM m ++ " has a large free parameter: it is not in a universe")
  | .new m => do
    let md ← checkMod cx m
    match md.kind with
    | .module => failWith ("new " ++ showM m ++ ": a module; declare it with `record`")
    | .record _ => pure ()
    let r ← instOf md
    pure (.segT md ((paramNames md.headUnits).map fun p => (p, lookupDyn r p)))
  | .acc m x => do
    let md ← checkMod cx m
    let ri ← instOf md
    match memberUnit md.units x with
    | some (.defn _ _ a _) => pure (eval ri a)
    | some (.par _ _ a) => pure (eval ri a)
    | _ => failWith ("no member " ++ x ++ " in the module")
  | _ => failWith ("cannot infer a type for  " ++ pretty e)

/-- a segment type  M[x := e, ..] -/
partial def checkSegT (cx : Cx) (m : MExp) (fs : List (String × Arg)) : Res (Mod × List (String × Val)) := do
  let md ← checkModHead cx m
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
  let rec go (r : Env) : List Item → Res (List (String × Val))
    | [] => pure []
    | .grp g :: us => go (mkGroup r g) us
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
          inCtx ("in the field " ++ x) (check cx e (eval r a))
          let v := cx.ev e
          let vs ← go (.var r x v) us
          pure ((x, v) :: vs)
        | some (.lv _) => failWith ("the field " ++ x ++ " is not a level")
        | none => go (.var r x (.const ("?" ++ i) [])) us
      | .lvl x =>
        match fs.lookup x with
        | some (.lv l) => do
          checkLv cx l
          let v := evalLv cx.env l
          let vs ← go (.lvl r x v) us
          pure ((x, .lvl v) :: vs)
        | _ => failWith ("the level parameter " ++ x ++ " of " ++ showM m ++ " must be given")
      | .cstr cs =>
        let vs := cs.map (evalCs r)
        if vs.all cx.th.validCstr then go r us
        else failWith ("the levels do not satisfy the constraint "
          ++ commaSep (vs.map fun c => prettyCs c.toCs))
      | _ => go r us
  let vs ← go md.env (itemUnits md)
  pure (md, vs)

/-- the motive of J:  (z : A) -> Id A a z -> type -/
partial def checkMotive (cx : Cx) (c : Exp) (va vx : Val) : Res Unit :=
  match c with
  | .lam z (.lam q body) =>
    let (cx1, vz) := cx.extVar z va
    let (cx2, _) := cx1.extVar q (.idT va vx vz)
    checkType cx2 body
  | _ => do
    let t ← inferD cx c
    match cx.force t with
    | .pi a1 x b r => do
      if conv cx.cc a1 va then pure () else failWith "J: the motive has the wrong domain"
      let (cx1, vz) := cx.extVar "$z" va
      match cx1.force (capp x b r vz) with
      | .pi a2 x2 b2 r2 => do
        if conv cx1.cc a2 (.idT va vx vz) then pure ()
        else failWith "J: the motive has the wrong second domain"
        let (cx2, vq) := cx1.extVar "$q" a2
        match cx2.force (capp x2 b2 r2 vq) with
        | .U _ => pure ()
        | _ => failWith "J: the motive does not land in a universe"
      | _ => failWith "J: the motive takes two arguments"
    | _ => failWith "J: the motive is not a function"

/-- check a telescope whose types lie in the universe `t` -/
partial def checkTelIn (cx : Cx) (tel : List (String × Exp)) (t : Val) : Res Unit :=
  match tel with
  | [] => pure ()
  | (x, a) :: tel => do
    check cx a t
    checkTelIn (cx.extVar x (cx.ev a)).1 tel t

/-- check the arguments of a constructor against its telescope of fields -/
partial def checkArgs (cx : Cx) (as : List Exp) (tel : List (String × Exp)) (r : Env) : Res Unit :=
  match as, tel with
  | [], [] => pure ()
  | a :: as, (x, ta) :: tel => do
    check cx a (eval r ta)
    checkArgs cx as tel (.var r x (cx.ev a))
  | _, _ => failWith "constructor applied to the wrong number of arguments"

/-- formation: the target of a constructor has the index types -/
partial def checkTargets (cx0 : Cx) (c : String) (tel ix : List (String × Exp)) (es : List Exp) :
    Res Unit :=
  if ix.isEmpty && es.isEmpty then pure () else
  if es.length != ix.length then
    failWith ("constructor " ++ c ++ ": its target has " ++ toString es.length
      ++ " indices, the family has " ++ toString ix.length)
  else
    let cxF := tel.foldl (fun cx (x, a) => (cx.extVar x (cx.ev a)).1) cx0
    let rec go (r : Env) : List (String × Exp) → List Exp → Res Unit
      | (i, ia) :: ix', e :: es' => do
        inCtx ("in the target of the constructor " ++ c) (check cxF e (eval r ia))
        go (.var r i (cxF.ev e)) ix' es'
      | _, _ => pure ()
    go cxF.env ix es

/-- a constructor's target indices must be convertible with the indices of
the expected type -/
partial def checkConIndices (cx : Cx) (c : String) (as : List Exp) (tel : List (String × Exp))
    (es : List Exp) (ix : List (String × Exp)) (r : Env) (t : Val) : Res Unit :=
  if ix.isEmpty then pure () else
  let got := es.map (eval (telEnv r tel (as.map cx.ev)))
  let want := sumIndices ix r
  let pairs := got.zip want
  if pairs.all (fun (g, w) => conv cx.cc g w) then pure ()
  else failWith ("constructor " ++ c ++ " builds an element at the indices  "
    ++ " ".intercalate (got.map cx.showV) ++ "  , not at the indices of " ++ cx.showV t
    ++ String.join (pairs.filter (fun (g, w) => !conv cx.cc g w) |>.map fun (g, w) =>
        "\n  not convertible:  " ++ cx.showV g ++ "   /=   " ++ cx.showV w))

/-- the branch of the eliminator of a record type -/
partial def recordBranch (cx : Cx) (d : Val) (xs : List String) : Option (Cx × Val) :=
  match d with
  | .segT md fs =>
    match md.kind with
    | .record hs =>
      if xs.length != md.recordFieldNames.length then none else
      let rec go (c : Cx) (r : Env) : List Item → List String → Option (Cx × Val)
        | [], [] => some (c, .inst md r)
        | .grp g :: us, ys => go c (mkGroup r g) us ys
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
                | some v => go { c with env := .var c.env y v, tys := c.tys.insert y (eval r a) }
                    (.var r p v) us ys'
                | none =>
                  let (c', g) := c.extVar y (eval r a)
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

/-- every branch is for a constructor of the data type, and every
constructor has its branch -/
partial def checkSplit (cx : Cx) (t : String) (bs : List Branch) (cs : List (String × List (String × Exp)))
    (r : Env) (f : String × Exp × Env) : Res Unit :=
  match bs.find? (fun b => !(cs.map (·.1)).contains b.c) with
  | some b => failWith ("split: " ++ b.c ++ " is not a constructor of this data type")
  | none =>
    cs.forM fun (c, tel) =>
      match findBranch c bs with
      | none => failWith ("split: missing the branch for " ++ c)
      | some (xs, rs, body) => do
        let (cx', vs) ← openTel cx xs tel r
        let cx'' ← recCx cx' t c tel r f vs rs
        match check cx'' body (capp f.1 f.2.1 f.2.2 (.con c vs)) with
        | .error msg => failWith ("in the branch  " ++ c ++ "  of the split:\n" ++ msg)
        | .ok () => pure ()

/-- the recursive results of a branch, as variables of their types -/
partial def recCx (cx0 : Cx) (t c : String) (tel : List (String × Exp)) (r : Env)
    (f : String × Exp × Env) (vs : List Val) (rs : List RecR) : Res Cx :=
  let fieldEnv := fun (j : Nat) => (((tel.zip vs).take j)).foldl (fun e ((z, _), v) => .var e z v) r
  rs.foldlM (fun cx (rr : RecR) =>
    match rr with
    | .mk j n _ y =>
      if j < 0 then failWith ("split: the recursive results of " ++ c ++ " are not annotated (internal)")
      else
        let jn := j.toNat
        let vj := vs.getD jn default
        let ty := if n == 0 then capp f.1 f.2.1 f.2.2 vj
          else eval (.var (.var (fieldEnv jn) (recFld t c j) vj) (recMot t c j) (.lam f.1 f.2.1 f.2.2))
                 (recTyExp t c j 0 (tel.getD jn ("", .hole)).2)
        pure (cx.extVar y ty).1) cx0

/-- a split on a family with k indices -/
partial def checkSplitI (cx : Cx) (si : String) (k : Nat) (bs : List Branch) (t : Val) : Res Unit :=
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
            let ivs := es.map (eval (telEnv r tel vs))
            let cx'' := { cx' with env := recIdxBind si ivs cx'.env }
            let cx3 ← recCxI cx'' si st c k tel r t vs rs
            match check cx3 body (motiveAt cxI t (ivs ++ [.con c vs])) with
            | .error msg => failWith ("in the branch  " ++ c ++ "  of the split:\n" ++ msg)
            | .ok () => pure ()
    | _ => failWith "split: not on an indexed family (internal)"
  | _ => failWith "split: not on an indexed family (internal)"

/-- the recursive results of a branch of a split on an indexed family, as variables of their types -/
partial def recCxI (cx0 : Cx) (si t c : String) (k : Nat) (tel : List (String × Exp)) (r : Env)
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
        let rty ← if n == 0 then pure (motiveAt cx ty ((lastArgs k ft).map (eval fe) ++ [vs.getD jn default]))
          else match motiveLam cx k ty with
            | some mot => pure (eval (.var (.var fe (recFld t c j) (vs.getD jn default)) (recMot t c j) mot)
                (recTyExp t c j k ft))
            | none => failWith ("split: the recursive function field " ++ toString (jn + 1) ++ " of " ++ c
                ++ " needs the type of the split written as products"
                ++ "  (i1 : I1) .. (ik : Ik) -> (x : D ps i1 .. ik) -> P")
        pure (cx.extVar y rty).1) cx0

/-- a let: a group of definitions, checked, then in scope -/
partial def checkLocal (cx : Cx) (g : Grp) : Res Cx := do
  let cx' := enterGroup cx g
  g.units.toList.forM fun u =>
    match u with
    | .defn _ x a b => do
      inCtx ("in the type of " ++ x) (checkType cx' a)
      inCtx ("in the definition of " ++ x) (check cx' b (cx'.ev a))
    | _ => failWith "only definitions may appear in a let"
  pure cx'

/-- enter a mutual group: the members are in the environment and their
types in the context -/
partial def enterGroup (cx : Cx) (g : Grp) : Cx :=
  let r := mkGroup cx.env g
  let tys := g.units.foldl (fun m u => match u with
    | .defn i _ a _ => m.insert i (eval r a)
    | _ => m) cx.tys
  { cx with env := r, tys := tys }

/-- check a module expression that must be fully applied (instantiated) -/
partial def checkMod (cx : Cx) (m : MExp) : Res Mod := do
  let md ← checkModHead cx m
  match md.inst with
  | some _ => pure md
  | none => failWith ("the module " ++ showM m ++ " needs arguments")

/-- check a module expression, possibly without its arguments -/
partial def checkModHead (cx : Cx) (m : MExp) : Res Mod :=
  match m with
  | .var x => do assumed cx m (← lookupModCx x cx.env)
  | .sub n x => do
    let md ← checkMod cx n
    let ri ← instOf md
    assumed cx m (← lookupModCx x ri)
  | .app n as => do
    let md ← checkModHead cx n
    match md.inst with
    | some _ =>
      if !hasParams md.units then failWith ("the module " ++ showM n ++ " takes no arguments")
      else do
        let r ← checkInst cx md.env (itemUnits md) as
        pure (md.withInst (some r))
    | none => do
      let r ← checkInst cx md.env (itemUnits md) as
      pure (md.withInst (some r))

/-- a module without parameters is used bare: its constraints are checked
at every use, in the theory of the use -/
partial def assumed (cx : Cx) (m : MExp) (md : Mod) : Res Mod :=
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

/-- the arguments, against the parameters of the body, which is walked in
order and instantiated as it goes -/
partial def checkInst (cx : Cx) (r0 : Env) (us0 : List Item) (as0 : List Arg) : Res Env :=
  let rec go (r : Env) : List Item → List Arg → Res Env
    | [], [] => pure r
    | [], _ => failWith "too many arguments for the module"
    | .grp g :: us, as => go (mkGroup r g) us as
    | .one u :: us, as =>
      match u, as with
      | .par _ x a, .tm e :: as' => do
        inCtx ("in the argument for " ++ x) (check cx e (eval r a))
        go (.var r x (cx.ev e)) us as'
      | .par _ x _, _ => failWith ("the module expects a term argument for " ++ x)
      | .lvl x, .lv l :: as' => do
        checkLv cx l
        go (.lvl r x (evalLv cx.env l)) us as'
      | .lvl x, _ => failWith ("the module expects a level argument for " ++ x)
      | .cstr cs, _ =>
        let vs := cs.map (evalCs r)
        if vs.all cx.th.validCstr then go r us as
        else failWith ("the arguments do not satisfy the constraint "
          ++ commaSep (vs.map fun c => prettyCs c.toCs))
      | _, _ => go r us as
  go r0 us0 as0

end

end Unit
