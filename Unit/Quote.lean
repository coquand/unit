module

public import Unit.Check

/-!
# Quoting

Unit/Quote.lean -- quoting: a value back to a term of the current scope
(port of the quoting part of section 12 of Seg.hs).  Variables are named
by their binders; a definition, a segment or an element is written by its
name (directly, or as a member M[args].f of the segments it belongs to,
read off its id); quoting fails rather than guess.

## Main definitions

* `QScope`, `scopeOf`: the scope quoted into, read off a context.
* `segChain`, `lookupModM`: the segments a declaration belongs to, and
  segments in scope by id.
* `quoteWith`, `quote`: a value as a term of the scope, if it can be named.
* `quoteBlame`: the first subvalue that cannot be named, for error messages.
-/

@[expose] public section

namespace Unit

/-- the name the filling pass (and quoting) gives the element of a
projection, annotated with its record type -/
def guardId : String := "#el"

/-- the scope a value is quoted into -/
structure QScope where
  /-- the names of the generic variables in scope, by index -/
  gens : List (Int × String)
  /-- the names of the level variables in scope, by level variable -/
  lvls : List (String × String)
  /-- a definition with no name: write its body instead -/
  unfold : Bool
  /-- the conversion context (with definitions not opened) -/
  cc : CC
  /-- the next fresh generic variable index -/
  k : Int
  /-- the environment of the current scope -/
  env : Env
  /-- variables bound to elements built by new -/
  etas : List (Val × String)
  /-- the declared variables in scope -/
  decls : Lean.PersistentHashMap String Val
  /-- the instances in scope: aliases and segments without parameters -/
  insts : Thunk (List (String × Mod))

instance : Inhabited QScope :=
  ⟨⟨[], [], false, ⟨0, Theory.empty, {}, {}, false⟩, 0, .nil, [], {}, Thunk.pure []⟩⟩

/-- the instances in scope, by their ids (recursion on the environment;
the fuel is for the module entries) -/
def instancesInScope (fuel : Nat) (r : Env) : List (String × Mod) :=
  match r with
  | .nil => []
  | .var r' .. => instancesInScope fuel r'
  | .decl r' .. => instancesInScope fuel r'
  | .lvl r' .. => instancesInScope fuel r'
  | .defs r' g _ _ =>
    (g.units.toList.filterMap fun u => match u with
      | .inst i .. | .mod i .. =>
        match modEntry fuel r u with
        | .ok m => if m.inst.isSome then some (i, m) else none
        | .error _ => none
      | _ => none) ++ instancesInScope fuel r'

/-- the quoting scope of a context: its variables, levels, declared variables and instances -/
def scopeOf (cx : Cx) : QScope :=
  let addVar' := fun (x : String) (v : Val) (sc : QScope) =>
    match v with
    | .gen i => { sc with gens := sc.gens ++ [(i, x)] }
    | .vvar n .. =>
      if n.startsWith "%v" then
        match (n.drop 2).toString.toInt? with
        | some i => { sc with gens := sc.gens ++ [(i, x)] }
        | none => sc
      else sc
    | .inst m r =>
      let sc1 := { sc with etas := sc.etas ++ [(v, x)] }
      let bs := (termParams m.units).filterMap fun p => match lookupDyn r p with
        | .proj b q => if q == p then some b else none
        | _ => none
      match bs with
      | .gen i :: _ => { sc1 with gens := sc1.gens ++ [(i, x)] }
      | _ => sc1
    | _ => sc
  let rec go (r : Env) (sc : QScope) : QScope :=
    match r with
    | .nil => sc
    | .var r' x v => if x.startsWith "%ix" then go r' sc else go r' (addVar' x v sc)
    | .decl r' .. => go r' sc
    | .lvl r' x l =>
      go r' (match l.atoms with
        | [(n, 0)] => { sc with lvls := sc.lvls ++ [(n, x)] }
        | _ => sc)
    | .defs r' .. => go r' sc
  let env := cx.env
  go env ⟨[], [], true, { cx.cc with opn := false }, cx.k, env, [], cx.tys,
    Thunk.mk fun _ => instancesInScope defaultFuel env⟩

/-- the segments a declaration belongs to, outermost first, read off its id:
A.B.f  ->  [A, A.B] -/
def segChain (i : String) : List String :=
  if i.any (fun c => c == '/' || c == '#' || c == '\x00') then []
  else
    let xs := splitOnDot i
    (List.range (xs.length - 1)).map fun n => ".".intercalate (xs.take (n + 1))

/-- a segment by its id, if it is in scope (recursion on the environment;
the fuel is for the module entries) -/
def lookupModM (fuel : Nat) (r0 : Env) (x : String) : Option Mod :=
  match r0 with
  | .nil => none
  | .var r .. => lookupModM fuel r x
  | .decl r .. => lookupModM fuel r x
  | .lvl r .. => lookupModM fuel r x
  | .defs r g _ _ =>
    match g.find? x with
    | some u@(.mod ..) | some u@(.inst ..) =>
      match modEntry fuel r0 u with
      | .ok m => some m
      | .error _ => lookupModM fuel r x
    | _ => lookupModM fuel r x

/-- the id and name of a segment or instance declaration -/
def modUnitName : Decl → Option (String × String)
  | .inst i x _ => some (i, x)
  | .mod i x .. => some (i, x)
  | _ => none

/-- path items of a sum or split id (written by the resolver) -/
def pathSep : Char := '\x02'
/-- separator of the parts of a path item -/
def itemSep : Char := '\x03'

/-- decode the path items of a sum or split id -/
def decodePath (ps : String) : List (List String) :=
  if ps.isEmpty then [] else
  (ps.splitOn (String.singleton pathSep)).map fun it => it.splitOn (String.singleton itemSep)

/-- encode path items as they appear in a sum or split id -/
def encodePath (p : List (List String)) : String :=
  (String.singleton pathSep).intercalate (p.map fun it => (String.singleton itemSep).intercalate it)

/-- quote a level, naming its variables as in the scope -/
def qLvlWith (sc : QScope) (l : Lvl) : Lv :=
  let atom := fun (p : String × Int) =>
    let b := if p.1 == "0" then Lv.zero else .var ((sc.lvls.lookup p.1).getD p.1)
    (List.range p.2.toNat).foldl (fun acc _ => Lv.suc acc) b
  match (l.atoms.map atom).reverse with
  | [] => .zero
  | a :: as => as.foldl (fun acc b => .max b acc) a

/-- quote a value to a term of the scope, or `none` when some part cannot be named -/
def quoteWith (fuel : Nat) (sc : QScope) (v0 : Val) : Option Exp :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    let q := quoteWith fuel sc
    let k := sc.k
    let qLvl := fun l => some (qLvlWith sc l)
    let qArg := fun (v : Val) => match v with
      | .lvl l => some (Arg.lv (qLvlWith sc l))
      | _ => (q v).map .tm
    let binder := fun (mk : String → Option Exp → Option Exp) (x : String) (b : Exp) (r : Env) =>
      let y := "h%" ++ toString k
      let sc' := { sc with gens := (k, y) :: sc.gens, k := k + 1 }
      mk y (quoteWith fuel sc' (capp fuel x b r (.gen k)))
    let paramVal := fun (r : Env) (p : String) => ((allBound r).lookup p).getD (.const p [])
    -- the segments of the chain, written from the innermost one in scope;
    -- each is applied to the values of its parameters in r
    let segPathIn := fun (applyLast : Bool) (chain : List String) (r : Env) => Id.run do
      let aliasFor := fun (m : Mod) =>
        let isMatch := fun (a : Mod) =>
          a.id == m.id && convs fuel sc.cc a.dyn m.dyn &&
            match a.inst with
            | some ra => (paramNames m.units).all fun p =>
                match (allBound r).lookup p with
                | some v => conv fuel sc.cc (paramVal ra p) v
                | none => true
            | none => false
        let inside := fun (me : MExp) (a : Mod) =>
          match a.inst with
          | some ra => a.units.filterMap fun u => match modUnitName u with
            | some (_, x) => match lookupModM fuel ra x with
              | some c => if c.inst.isSome then some (MExp.sub me x, c) else none
              | none => none
            | none => none
          | none => []
        let rec search (fuel : Nat) (queue : List (MExp × Mod)) (seen : Std.HashSet String) : Option MExp :=
          match fuel, queue with
          | 0, _ => none
          | _, [] => none
          | fuel + 1, (me, a) :: rest =>
            if isMatch a then some me
            else if seen.contains a.id then search fuel rest seen
            else search fuel (rest ++ inside me a) (seen.insert a.id)
        search 100000 (sc.insts.get.map fun (i, a) => (MExp.var i, a)) {}
      let applied := fun (me : MExp) (m : Mod) =>
        if hasParams m.units then
          match aliasFor m with
          | some a => some a
          | none => ((paramNames m.units).mapM (fun p => qArg (paramVal r p))).map (MExp.app me)
        else some me
      let lastOf := fun (sid : String) => ((splitOnDot sid).getLast?).getD sid
      let indexed := (chain.zipIdx).reverse
      let found := indexed.findSome? fun (sid, kk) =>
        match lookupModM fuel sc.env sid, lookupModM fuel r sid with
        | some m, some m' => if m.id == m'.id && convs fuel sc.cc m.dyn m'.dyn then some (kk, m) else none
        | _, _ => none
      match found with
      | none => return none
      | some (kk, m0) =>
        let mut acc : Option (MExp × Mod) := some (.var m0.id, m0)
        for sid in chain.drop (kk + 1) do
          acc := match acc with
            | none => none
            | some (me, m) => match applied me m, lookupModM fuel r sid with
              | some me', some sub => some (.sub me' (lastOf sid), sub)
              | _, _ => none
        return match acc with
          | none => none
          | some (me, m) => if applyLast then applied me m else some me
    let memberOf := fun (i x : String) (r : Env) =>
      (segPathIn true (segChain i) r).map fun me => Exp.acc me x
    let segPath := fun (sid : String) (r : Env) => segPathIn false (segChain sid ++ [sid]) r
    let unf := whnf fuel {}
    let byPath := fun (t : String) (r : Env) => Id.run do
      match t.splitOn "\x00" with
      | [fid, ps] =>
        let items := decodePath ps
        -- the definition applied along the path is this value only when the
        -- recursive results bound on the path are the canonical ones
        let rec walk (v : Val) : List (List String) → Bool
          | [] => true
          | it :: rest =>
            match it with
            | ["v", x] => walk (unf (vapp fuel v (lookupDyn r x))) rest
            | ["l", x] => walk (unf (vlapp fuel v (lookupLvl r x))) rest
            | "c" :: c :: ys =>
              match v with
              | .split st _ kk _ bs rho _ =>
                match findBranch c bs with
                | some (_, rs, _) =>
                  let vs := ys.map (lookupDyn r)
                  let is := (List.range kk.toNat).map fun i => lookupDyn r (recIdx st (i + 1))
                  let v' := is.foldl (vapp fuel) (splitBase v)
                  match bindAll rho ys vs with
                  | some rb =>
                    let r0 := recIdxBind st is rb
                    rs.all (fun rr => conv fuel sc.cc (lookupDyn r rr.y) (recVal fuel st c (splitBase v) r0 ys vs rr))
                      && walk (unf (vapp fuel v' (.con c vs))) rest
                  | none => false
                | none => false
              | _ => false
            | _ => false
        let rec branchIdx (v : Val) : List (List String) → List (List Val)
          | [] => []
          | it :: rest =>
            match it with
            | ["v", x] => [] :: branchIdx (unf (vapp fuel v (lookupDyn r x))) rest
            | ["l", x] => [] :: branchIdx (unf (vlapp fuel v (lookupLvl r x))) rest
            | "c" :: c :: ys =>
              match v with
              | .split st _ kk _ _ _ _ =>
                if kk > 0 then
                  let is := (List.range kk.toNat).map fun i => lookupDyn r (recIdx st (i + 1))
                  let v' := is.foldl (vapp fuel) (splitBase v)
                  is :: branchIdx (unf (vapp fuel v' (.con c (ys.map (lookupDyn r))))) rest
                else [] :: branchIdx (unf (vapp fuel v (.con c (ys.map (lookupDyn r))))) rest
              | _ => []
            | _ => []
        let fv := lookupVal fuel r fid
        if !walk (unf fv) items then return none
        let some h := quoteWith fuel { sc with unfold := false } fv | return none
        let idxs := branchIdx (unf fv) items
        let item := fun (e : Exp) (p : List String × List Val) =>
          match p.1 with
          | ["v", x] => (q (lookupDyn r x)).map (.app e)
          | ["l", x] => some (.lapp e (qLvlWith sc (lookupLvl r x)))
          | "c" :: c :: ys => do
            let is' ← p.2.mapM q
            let as ← ys.mapM (fun y => q (lookupDyn r y))
            some (.app (is'.foldl .app e) (.con c as))
          | _ => none
        let pairs := items.zip (idxs ++ List.replicate items.length [])
        return pairs.foldl (fun acc p => acc.bind fun e => item e p) (some h)
      | _ => return none
    match v0 with
    | .gen i => (sc.gens.lookup i).map .var
    | .vvar x .. =>
      if x.startsWith "%v" then
        match (x.drop 2).toString.toInt? with
        | some i => (sc.gens.lookup i).map .var
        | none => none
      else some (.var x)
    | .const i [] => if sc.decls.contains i then some (.var i) else none
    | .U l => (qLvl l).map .U
    | .lvl _ => none
    | .ref u r =>
      let selfCase : Option (Option Exp) :=
        match (allBound r).lookup "%self" with
        | some t =>
          match (segChain (defId u)).reverse with
          | rid :: _ =>
            match lookupModM fuel r rid with
            | some md => some do
              let me ← segPath rid md.env
              let as ← (paramNames md.headUnits).mapM (fun p => qArg (paramVal r p))
              let t' ← q t
              pure (.mem me as u.name t')
            | none => none
          | [] => none
        | none => none
      match selfCase with
      | some res => res
      | none =>
        let i := defId u
        let byName := match lookupVal fuel sc.env i with
          | .ref u' r' => defId u' == i && convs fuel sc.cc (dynVals r) (dynVals r')
          | _ => false
        if byName then some (.var i)
        else match memberOf i u.name r with
          | some h => some h
          | none => if sc.unfold then quoteWith fuel sc (unfoldRef fuel u r) else none
    | .app f a =>
      let (hd, as) := appSpine v0 []
      match hd with
      | .ref .. =>
        match quoteWith fuel { sc with unfold := false } hd with
        | some h => (as.mapM q).map fun as' => as'.foldl .app h
        | none => if sc.unfold then quoteWith fuel sc (whnf fuel {} v0) else none
      | _ => do pure (.app (← q f) (← q a))
    | .pi a x b r => binder (fun y bo => do pure (.pi y (← q a) (← bo))) x b r
    | .sig a x b r => binder (fun y bo => do pure (.sig y (← q a) (← bo))) x b r
    | .lam x b r => binder (fun y bo => bo.map (.lam y)) x b r
    | .idT a x y => do pure (.idT (← q a) (← q x) (← q y))
    | .refl a => (q a).map .refl
    | .con c as => (as.mapM q).map (.con c)
    | .pair a b => do pure (.pair (← q a) (← q b))
    | .fst a => (q a).map .fst
    | .snd a => (q a).map .snd
    | .proj a l => do
      let a' ← q a
      -- a field of a variable of a record type, annotated with that type (as
      -- the filling pass does): the translation to the kernel finds the
      -- field by its name in the record the annotation names
      match a with
      | .vvar _ m fs =>
        match q (.segT m fs) with
        | some T => pure (.letE (mkGrp [.defn guardId guardId T a']) (.proj (.var guardId) l))
        | none => pure (.proj a' l)
      | _ => pure (.proj a' l)
    | .inst m r =>
      match sc.etas.find? (fun (w, _) => eqVal fuel w v0) with
      | some (_, x) => some (.var x)
      | none => do
        let me ← segPath m.id m.env
        let as ← (paramNames m.units).mapM (fun x => qArg (lookupDyn r x))
        -- a record without parameters is  new R , not  new R[]  (which is rejected)
        pure (.new (if as.isEmpty then me else .app me as))
    | .segT m fs => do
      let me ← segPath m.id m.env
      let fs' ← fs.mapM (fun (x, a) => (qArg a).map (x, ·))
      pure (.segT me fs')
    | .lapp a l => do pure (.lapp (← q a) (← qLvl l))
    | .sum t _ _ _ r => byPath t r
    | .split t _ _ is _ r _ => do
      let h ← byPath t r
      let is' ← is.mapM q
      pure (is'.foldl .app h)
    | .err m => sig m none
    | _ => none
where
  appSpine (v : Val) (as : List Val) : Val × List Val :=
    match v with
    | .app f a => appSpine f (a :: as)
    | _ => (v, as)

/-- quote a value to a term of the current scope of a context -/
def quote (cx : Cx) (v : Val) : Option Exp := quoteWith defaultFuel (scopeOf cx) v

/-- the first subvalue that cannot be named (for the error message) -/
def quoteBlame (cx : Cx) (v0 : Val) : String :=
  let sc := scopeOf cx
  let kids := fun (v : Val) => match v with
    | .app f a => [f, a]
    | .inst m r => (termParams m.units).map (lookupDyn r)
    | .pi a .. => [a]
    | .sig a .. => [a]
    | .idT a x y => [a, x, y]
    | .pair a b => [a, b]
    | .fst a => [a]
    | .snd a => [a]
    | .proj a _ => [a]
    | .con _ as => as
    | _ => []
  let rec go (fuel : Nat) (v : Val) : String :=
    match fuel with
    | 0 => ""
    | fuel + 1 =>
      match quoteWith fuel sc v with
      | some _ => ""
      | none =>
        match (kids v).map (go fuel) |>.find? (· != "") with
        | some b => b
        | none => cx.showV v
  go defaultFuel v0

end Unit
