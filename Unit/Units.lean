module

public import Unit.Fill

/-!
# Checking units

Unit/Units.lean -- checking a list of units (port of section 11 of Seg.hs).

Checking produces the extended context and, LAZILY, one result per
declaration: the context after a unit does not depend on whether its body
checked, so a driver can put a time budget on each result and say which one
failed or overran.

## Main definitions

* `Event`: a labelled, lazily computed result.
* `checkUnitsF`: check units, giving the context, the events and the filled units.
* `checkProgram`: check a whole program; a loop among the top-level constraints fails.
* `runDirective`: run `#normal`, `#type`, `#conv` and `#fails`.
* `checkUnits`: the entry point, giving the context and the events.
-/

@[expose] public section

namespace Unit

/-- the lazily computed result of checking one declaration or directive. -/
structure Event where
  /-- the name of the declaration (qualified by enclosing modules); `constraint` or `#`
  for constraints and directives. -/
  label : String
  /-- the result, computed on demand: the messages to print, or an error. -/
  result : Thunk (Res (List String))

/-- whether a declaration is a definition: consecutive definitions form a mutual group. -/
def isGroupUnit : Decl → Bool
  | .defn .. => true
  | _ => false

/-- the name of a declaration, for its event label. -/
def unitName : Decl → String
  | .defn _ x .. => x
  | .par _ x _ => x
  | .mod _ x .. => x
  | .inst _ x _ => x
  | _ => "?"

/-- forget the value of a result, keeping success or failure. -/
def ignoreR {α : Type} (r : Res α) : Res (List String) := r.map fun _ => []

/-- fill the holes of the expressions of a directive. -/
def fillDir (fuel : Nat) (cx : Cx) (d : Directive) : Res Directive :=
  match d with
  | .normal e => (fillI fuel cx e).map (.normal ·.1)
  | .type e => (fillI fuel cx e).map (.type ·.1)
  | .conv a b => do
    let (a', ta) ← fillI fuel cx a
    let b' ← fillC fuel cx b ta
    pure (.conv a' b')
  | .fails _ => pure d

/-- drop the leading spaces of a string. -/
def dropLead (s : String) : String := (s.dropWhile (· == ' ')).toString

/-- Haskell's  lines -/
def hsLines (s : String) : List String :=
  let ls := s.splitOn "\n"
  if s.endsWith "\n" then ls.dropLast else ls

mutual

/-- check a list of units: the extended context, one event per declaration, and the
units with their holes filled. -/
def checkUnitsF (fuel : Nat) (cx : Cx) (us : List Decl) : Cx × List Event × List Decl :=
  match fuel with
  | 0 => (cx, [⟨"?", Thunk.pure (.error "out of fuel")⟩], us)
  | fuel + 1 =>
    match us with
    | [] => (cx, [], [])
    | u :: us =>
      let keep := fun (v : Decl) (res : Cx × List Event × List Decl) => (res.1, res.2.1, v :: res.2.2)
      match u with
      | .lvl x =>
        keep u (checkUnitsF fuel { cx with th := cx.th.addVar x, lvls := x :: cx.lvls } us)
      | .cstr cs =>
        match cs.mapM (checkCs cx) with
        | .error msg =>
          let (cx', evs, us') := checkUnitsF fuel cx us
          (cx', ⟨"constraint", Thunk.pure (.error msg)⟩ :: evs, u :: us')
        | .ok vs =>
          let cx' := cx.addCs vs
          let note := if cx'.th.loop && !cx.th.loop
            then ["warning: the context now has a loop (everything collapses)"] else []
          let (cx'', evs, us') := checkUnitsF fuel cx' us
          (cx'', ⟨"constraint", Thunk.pure (.ok note)⟩ :: evs, u :: us')
      | .par i x a0 =>
        let fa := inCtx ("in the type of " ++ x) (fillT fuel cx a0)
        let a := match fa with | .ok a => a | .error _ => unfilledHoles a0
        let va := cx.ev a
        let env' := match whnfC fuel false (fun _ => true) va with
          | .segT md fs => Env.decl cx.env x (.vvar x md fs)
          | _ => cx.env
        let cx' := { cx with env := env', tys := cx.tys.insert x va,
                             psorts := (x, Thunk.mk fun _ => inferSort fuel cx a) :: cx.psorts }
        let (cx'', evs, us') := checkUnitsF fuel cx' us
        let ev : Event := ⟨x, Thunk.mk fun _ => ignoreR (do
          let _ ← fa
          inCtx ("in the type of " ++ x) (checkType fuel cx a))⟩
        (cx'', ev :: evs, .par i x a :: us')
      | .lock s => keep u (checkUnitsF fuel { cx with locks := Std.HashSet.ofList s } us)
      | .dir d =>
        let (cx', evs, us') := checkUnitsF fuel cx us
        (cx', ⟨"#", Thunk.mk fun _ => do let d' ← fillDir fuel cx d; runDirective fuel cx d'⟩ :: evs, u :: us')
      | .mod i x k mus0 _ =>
        let (cxIn, evsIn, mus) := checkUnitsF fuel { cx with psorts := [] } mus0
        let u' := Decl.mkMod i x k mus
        let cx1 := { cx with env := mkGroup fuel cx.env (mkGrp [u']) }
        let cx2 := { cx1 with locks := cxIn.locks, segSort := cxIn.segSort.insert i cxIn.psorts }
        let (cx3, evs, us') := checkUnitsF fuel cx2 us
        (cx3, evsIn.map (fun e => { e with label := x ++ "." ++ e.label }) ++ evs, u' :: us')
      | .inst i x m0 =>
        let fm := fillM fuel cx m0
        let m := match fm with | .ok m => m | .error _ => unfilledM m0
        let u' := Decl.inst i x m
        let cx1 := { cx with env := mkGroup fuel cx.env (mkGrp [u']) }
        let (cx2, evs, us') := checkUnitsF fuel cx1 us
        (cx2, ⟨x, Thunk.mk fun _ => ignoreR (do let _ ← fm; checkMod fuel cx m)⟩ :: evs, u' :: us')
      | .defn .. =>
        let g0 := (u :: us).takeWhile isGroupUnit
        let rest := (u :: us).dropWhile isGroupUnit
        let (g, cx1, ferrss) := fillGroupE fuel cx g0
        let evs1 := ((g0.zip g).zip ferrss).map fun ((u0, gu), ferrs) =>
          Event.mk (unitName u0) (Thunk.mk fun _ => ignoreR (do
            match ferrs with
            | m :: _ => (Except.error m : Res Unit)
            | [] => pure ()
            match gu with
            | .defn _ x a b => do
              inCtx ("in the type of " ++ x) (checkType fuel cx1 a)
              inCtx ("in the definition of " ++ x) (check fuel cx1 b (cx1.ev a))
            | _ => pure ()))
        let (cx2, evs2, us') := checkUnitsF fuel cx1 rest
        (cx2, evs1 ++ evs2, g ++ us')

/-- run a directive (`#normal`, `#type`, `#conv`, `#fails`), giving the lines it prints. -/
def runDirective (fuel : Nat) (cx : Cx) (d : Directive) : Res (List String) :=
  match fuel with
  | 0 => failWith "out of fuel"
  | fuel + 1 =>
    match d with
    | .normal e => do
      let _ ← inferD fuel cx e
      pure ["#normal " ++ pretty e ++ "\n  = " ++ prettyAt 40 (rb fuel true cx.locks cx.k (cx.ev e))]
    | .type e => do
      let t ← inferD fuel cx e
      pure ["#type " ++ pretty e ++ "\n  : " ++ prettyAt 40 (rb fuel true cx.locks cx.k t)]
    | .conv a b => do
      let ta ← inferD fuel cx a
      check fuel cx b ta
      if conv fuel cx.cc (cx.ev a) (cx.ev b) then pure ["#conv " ++ pretty a ++ " == " ++ pretty b ++ "  ok"]
      else failWith ("#conv: not convertible:\n  " ++ pretty a ++ "\n  " ++ pretty b)
    | .fails us =>
      let (_, evs, _) := checkUnitsF fuel cx us
      match evs.findSome? (fun e => match e.result.get with | .error m => some m | .ok _ => none) with
      | some m => pure ["#fails ok: " ++ " ".intercalate ((hsLines m).map dropLead)]
      | none => failWith "#fails: the block was accepted"

end

/-- check a list of units: the extended context and one lazy event per declaration. -/
def checkUnits (cx : Cx) (us : List Decl) : Cx × List Event :=
  let (cx', evs, _) := checkUnitsF defaultFuel cx us
  (cx', evs)

/-- the label of the event for a loop among the top-level constraints -/
def loopLabel : String := "top-level constraints"

/-- A whole program. Inside a segment a loop among the constraints is
harmless: the segment can only be used where its constraints hold. At top
level nothing discharges them, and with a loop every declaration after it
would check (`Id N zero (suc zero)` by `refl zero`). So a loop in the
top-level constraints is a failure of the program, reported by one more
event, which no selection (`--only`) leaves out. -/
def checkProgram (us : List Decl) : Cx × List Event :=
  let (cx', evs) := checkUnits (programCx us) us
  let loopMsg := "the top-level constraints have a loop: every declaration would check\n" ++
    "  (a loop is allowed only among the constraints of a segment)"
  (cx', if cx'.th.loop then evs ++ [⟨loopLabel, Thunk.pure (.error loopMsg)⟩] else evs)

end Unit
