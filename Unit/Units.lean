/-
Unit/Units.lean -- checking a list of units (port of section 11 of Seg.hs).

Checking produces the extended context and, LAZILY, one result per
declaration: the context after a unit does not depend on whether its body
checked, so a driver can put a time budget on each result and say which one
failed or overran.
-/
import Unit.Fill

namespace Unit

structure Event where
  label : String
  result : Thunk (Res (List String))

def isGroupUnit : Decl → Bool
  | .defn .. => true
  | _ => false

def unitName : Decl → String
  | .defn _ x .. => x
  | .par _ x _ => x
  | .mod _ x .. => x
  | .inst _ x _ => x
  | _ => "?"

def ignoreR {α : Type} (r : Res α) : Res (List String) := r.map fun _ => []

def fillDir (cx : Cx) (d : Directive) : Res Directive :=
  match d with
  | .normal e => (fillI cx e).map (.normal ·.1)
  | .type e => (fillI cx e).map (.type ·.1)
  | .conv a b => do
    let (a', ta) ← fillI cx a
    let b' ← fillC cx b ta
    pure (.conv a' b')
  | .fails _ => pure d

def dropLead (s : String) : String := (s.dropWhile (· == ' ')).toString

/-- Haskell's  lines -/
def hsLines (s : String) : List String :=
  let ls := s.splitOn "\n"
  if s.endsWith "\n" then ls.dropLast else ls

mutual

partial def checkUnitsF (cx : Cx) (us : List Decl) : Cx × List Event × List Decl :=
  match us with
  | [] => (cx, [], [])
  | u :: us =>
    let keep := fun (v : Decl) (res : Cx × List Event × List Decl) => (res.1, res.2.1, v :: res.2.2)
    match u with
    | .lvl x =>
      keep u (checkUnitsF { cx with th := cx.th.addVar x, lvls := x :: cx.lvls } us)
    | .cstr cs =>
      match cs.mapM (checkCs cx) with
      | .error msg =>
        let (cx', evs, us') := checkUnitsF cx us
        (cx', ⟨"constraint", Thunk.pure (.error msg)⟩ :: evs, u :: us')
      | .ok vs =>
        let cx' := cx.addCs vs
        let note := if cx'.th.loop && !cx.th.loop
          then ["warning: the context now has a loop (everything collapses)"] else []
        let (cx'', evs, us') := checkUnitsF cx' us
        (cx'', ⟨"constraint", Thunk.pure (.ok note)⟩ :: evs, u :: us')
    | .par i x a0 =>
      let fa := inCtx ("in the type of " ++ x) (fillT cx a0)
      let a := match fa with | .ok a => a | .error _ => unfilledHoles a0
      let va := cx.ev a
      let env' := match whnfC false (fun _ => true) va with
        | .segT md fs => Env.decl cx.env x (.vvar x md fs)
        | _ => cx.env
      let cx' := { cx with env := env', tys := cx.tys.insert x va,
                           psorts := (x, Thunk.mk fun _ => inferSort cx a) :: cx.psorts }
      let (cx'', evs, us') := checkUnitsF cx' us
      let ev : Event := ⟨x, Thunk.mk fun _ => ignoreR (do
        let _ ← fa
        inCtx ("in the type of " ++ x) (checkType cx a))⟩
      (cx'', ev :: evs, .par i x a :: us')
    | .lock s => keep u (checkUnitsF { cx with locks := Std.HashSet.ofList s } us)
    | .dir d =>
      let (cx', evs, us') := checkUnitsF cx us
      (cx', ⟨"#", Thunk.mk fun _ => do let d' ← fillDir cx d; runDirective cx d'⟩ :: evs, u :: us')
    | .mod i x k mus0 _ =>
      let (cxIn, evsIn, mus) := checkUnitsF { cx with psorts := [] } mus0
      let u' := Decl.mkMod i x k mus
      let cx1 := { cx with env := mkGroup cx.env (mkGrp [u']) }
      let cx2 := { cx1 with locks := cxIn.locks, segSort := cxIn.segSort.insert i cxIn.psorts }
      let (cx3, evs, us') := checkUnitsF cx2 us
      (cx3, evsIn.map (fun e => { e with label := x ++ "." ++ e.label }) ++ evs, u' :: us')
    | .inst i x m0 =>
      let fm := fillM cx m0
      let m := match fm with | .ok m => m | .error _ => unfilledM m0
      let u' := Decl.inst i x m
      let cx1 := { cx with env := mkGroup cx.env (mkGrp [u']) }
      let (cx2, evs, us') := checkUnitsF cx1 us
      (cx2, ⟨x, Thunk.mk fun _ => ignoreR (do let _ ← fm; checkMod cx m)⟩ :: evs, u' :: us')
    | .defn .. =>
      let g0 := (u :: us).takeWhile isGroupUnit
      let rest := (u :: us).dropWhile isGroupUnit
      let (g, cx1, ferrss) := fillGroupE cx g0
      let evs1 := ((g0.zip g).zip ferrss).map fun ((u0, gu), ferrs) =>
        Event.mk (unitName u0) (Thunk.mk fun _ => ignoreR (do
          match ferrs with
          | m :: _ => (Except.error m : Res Unit)
          | [] => pure ()
          match gu with
          | .defn _ x a b => do
            inCtx ("in the type of " ++ x) (checkType cx1 a)
            inCtx ("in the definition of " ++ x) (check cx1 b (cx1.ev a))
          | _ => pure ()))
      let (cx2, evs2, us') := checkUnitsF cx1 rest
      (cx2, evs1 ++ evs2, g ++ us')

partial def runDirective (cx : Cx) (d : Directive) : Res (List String) :=
  match d with
  | .normal e => do
    let _ ← inferD cx e
    pure ["#normal " ++ pretty e ++ "\n  = " ++ prettyAt 40 (rb true cx.locks cx.k (cx.ev e))]
  | .type e => do
    let t ← inferD cx e
    pure ["#type " ++ pretty e ++ "\n  : " ++ prettyAt 40 (rb true cx.locks cx.k t)]
  | .conv a b => do
    let ta ← inferD cx a
    check cx b ta
    if conv cx.cc (cx.ev a) (cx.ev b) then pure ["#conv " ++ pretty a ++ " == " ++ pretty b ++ "  ok"]
    else failWith ("#conv: not convertible:\n  " ++ pretty a ++ "\n  " ++ pretty b)
  | .fails us =>
    let (_, evs, _) := checkUnitsF cx us
    match evs.findSome? (fun e => match e.result.get with | .error m => some m | .ok _ => none) with
    | some m => pure ["#fails ok: " ++ " ".intercalate ((hsLines m).map dropLead)]
    | none => failWith "#fails: the block was accepted"

end

def checkUnits (cx : Cx) (us : List Decl) : Cx × List Event :=
  let (cx', evs, _) := checkUnitsF cx us
  (cx', evs)

end Unit
