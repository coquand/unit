module

public import Unit.Parse
public import Unit.Resolve
public import Unit.Units
public import Unit.Props

/-!
# The segprop executable: property-based and metamorphic tests

segprop FILE.seg [--max N] [--budget s] [--prop-budget ms] [--no-meta] [--seed n]

Checks the file as `seg` does (each declaration with a time budget), then tests
general metatheoretic properties over the accepted declarations:

* `readback`, `readback-nf`, `readback-type`: an accepted definition `x : A = b`;
  the value of `b` (as is, or normalised outside binders) is quoted back to a term
  `q` of its context; `q` must check against `A` and be convertible with `x`.
  The same for the type `A` (it must be a type, convertible with `A`).
* `conv-refl`, `conv-sym`, `conv-trans`: reflexivity, symmetry and transitivity
  of conversion, on the values of the types and bodies of accepted definitions.
* `alpha`: renaming every internal binder consistently leaves the failures as they are.
* `weakening`: inserting unused parameters and an unused definition leaves the
  failures as they are.
* `subst`: for `f : (x : D) -> B` with `D` a data type with a constructor `c` without
  fields, `f c` infers a type convertible with `B[c/x]`, and its value is the
  application of the value of `f`.
* `eval-det`, `whnf-idem`: evaluating twice gives convertible values; weak head
  normal form is idempotent.

Each check runs under a time budget; an overrun (or an internal error, or fuel
exhaustion) is counted as a skip, not a violation.  The declarations tested are a
deterministic sample of at most N (`--max`, default 200) accepted definitions.
Exit code 1 when a property is violated.
-/

public section

open Lean Unit

/-- the command line options of `segprop`. -/
structure POpt where
  /-- at most this many declarations (and pairs, triples) per property -/
  max : Nat := 200
  /-- the time budget of each declaration when checking, in milliseconds -/
  budgetMs : Nat := 10000
  /-- the time budget of each property check, in milliseconds -/
  propMs : Nat := 3000
  /-- whether to run the metamorphic tests (alpha, weakening), which check the file again -/
  meta_ : Bool := true
  /-- the seed of the sampling -/
  seed : Nat := 20261204

/-- parse the options after the file name. -/
def parsePOpts (o : POpt) : List String → POpt
  | [] => o
  | "--max" :: n :: rest => parsePOpts { o with max := n.toNat?.getD o.max } rest
  | "--budget" :: s :: rest => parsePOpts { o with budgetMs := (s.toNat?.getD 10) * 1000 } rest
  | "--prop-budget" :: s :: rest => parsePOpts { o with propMs := s.toNat?.getD o.propMs } rest
  | "--seed" :: s :: rest => parsePOpts { o with seed := s.toNat?.getD o.seed } rest
  | "--no-meta" :: rest => parsePOpts { o with meta_ := false } rest
  | _ :: rest => parsePOpts o rest

------------------------------------------------------------------------
-- Loading (as in Main.lean)

/-- the implementation of `enableInits`. -/
unsafe def enableInitsImpl : IO Unit := enableInitializersExecution

/-- allow the initializers of imported modules (the grammar's parser tables) to run. -/
@[implemented_by enableInitsImpl] opaque enableInits : IO Unit

/-- load the environment holding the grammar, searching the library next to the executable. -/
def loadGrammarEnv : IO Environment := do
  let app ← IO.appPath
  initSearchPath (← findSysroot)
  match app.parent.bind (·.parent) with
  | some d => searchPathRef.modify ((d / "lib" / "lean") :: ·)
  | none => pure ()
  enableInits
  importModules #[{ module := `Unit.Grammar }] {} (loadExts := true)

/-- the directory of a file, `.` if it has none. -/
def dirOf (p : System.FilePath) : System.FilePath := p.parent.getD "."

/-- expand imports, depth first, each file once (as `seg` does). -/
def expand (fuel : Nat) (env : Environment) (seen : IO.Ref (List String)) (dir : System.FilePath)
    (us : List RUnit) : ExceptT String IO (List RUnit) :=
  match fuel with
  | 0 => throw "imports and modules nested too deeply"
  | fuel + 1 => do
    let out ← us.mapM fun u => do
      match u with
      | .importU x =>
        let s ← seen.get
        if s.contains x then return []
        seen.modify (x :: ·)
        let path := dir / (x ++ ".seg")
        let src ← match ← (IO.FS.readFile path).toBaseIO with
          | .ok s => pure s
          | .error e => throw ("import " ++ x ++ ": cannot read " ++ path.toString ++ " (" ++ toString e ++ ")")
        match parseUnits env src with
        | .error msg => throw ("in " ++ x ++ ".seg: " ++ msg)
        | .ok us' =>
          let us'' ← expand fuel env seen dir us'
          return [RUnit.module false x [] us'']
      | .module k x tel vs =>
        let vs' ← expand fuel env seen dir vs
        return [RUnit.module k x tel vs']
      | _ => return [u]
    return out.flatten

/-- read, parse, expand and resolve a file. -/
def loadProgram (env : Environment) (f : System.FilePath) : IO (Except String (List Decl)) := do
  let src ← match ← (IO.FS.readFile f).toBaseIO with
    | .ok s => pure s
    | .error e => return .error ("cannot read " ++ f.toString ++ " (" ++ toString e ++ ")")
  let seen ← IO.mkRef [f.fileStem.getD f.toString]
  match parseUnits env src with
  | .error msg => return .error ("PARSE ERROR\n" ++ msg)
  | .ok us0 =>
    match ← (expand defaultFuel env seen (dirOf f) us0).run with
    | .error msg => return .error ("PARSE ERROR\n" ++ msg)
    | .ok rus =>
      match resolveProgram rus with
      | .error msg => return .error ("SCOPE ERROR\n" ++ msg)
      | .ok us => return .ok us

------------------------------------------------------------------------
-- Running under a budget

/-- the outcome of a computation run under a time budget. -/
inductive Outcome (α : Type) where
  /-- it finished -/
  | done (a : α)
  /-- the budget ran out -/
  | overrun
  /-- an internal error was raised (an error value was inspected) -/
  | internal (msg : String)

/-- run a pure computation under a time budget of `ms` milliseconds. -/
def timed {α : Type} (ms : Nat) (f : Unit → α) : IO (Outcome α) := do
  internalErr.set none
  budgetOver.set false
  budgetTick.set 0
  let t1 ← IO.monoMsNow
  budgetDeadline.set (t1 + ms)
  let r ← IO.lazyPure f
  budgetDeadline.set 0
  let over ← budgetOver.get
  let ierr ← internalErr.get
  budgetOver.set false
  internalErr.set none
  if over then return .overrun
  match ierr with
  | some m => return .internal m
  | none => return .done r

/-- the status of a checked declaration. -/
inductive Status where
  /-- accepted -/
  | ok
  /-- rejected -/
  | failed
  /-- an internal error -/
  | internal
  /-- over its budget -/
  | overrun
  deriving BEq, Inhabited

/-- the printed form of a status. -/
def Status.str : Status → String
  | .ok => "ok" | .failed => "failed" | .internal => "internal error" | .overrun => "overrun"

/-- evaluate the events of the sites, each under the budget. -/
def runSites (ms : Nat) (sites : List Site) : IO (Array Status) := do
  let mut out := #[]
  for s in sites do
    let st ← match ← timed ms (fun _ => s.ev.result.get) with
      | .overrun => pure Status.overrun
      | .internal _ => pure Status.internal
      | .done (.error _) => pure Status.failed
      | .done (.ok _) => pure Status.ok
    out := out.push st
  return out

------------------------------------------------------------------------
-- Results and statistics

/-- the result of one property check. -/
inductive PR where
  /-- the property holds -/
  | pass
  /-- the check does not apply or could not be run -/
  | skip (why : String)
  /-- the property is violated -/
  | fail (msg : String)
  deriving Inhabited

/-- the counts of one property. -/
structure Stat where
  /-- checks that passed -/
  passed : Nat := 0
  /-- violations -/
  violated : Nat := 0
  /-- skips, by reason -/
  skips : List (String × Nat) := []

/-- the statistics of a run, by property, in the order first seen. -/
structure Stats where
  /-- the properties, in order -/
  order : Array String := #[]
  /-- the counts -/
  m : Std.HashMap String Stat := {}

/-- shorten a long message. -/
def trunc (n : Nat) (s : String) : String :=
  if s.length ≤ n then s else String.ofList (s.toList.take n) ++ " ..."

/-- add one to the count of a reason. -/
def bump (k : String) : List (String × Nat) → List (String × Nat)
  | [] => [(k, 1)]
  | (k', n) :: rest => if k == k' then (k', n + 1) :: rest else (k', n) :: bump k rest

/-- record a result; print a violation. -/
def record (st : IO.Ref Stats) (prop label : String) (r : Outcome PR) : IO Unit := do
  let r' : PR := match r with
    | .done (.fail m) => if (m.splitOn "out of fuel").length > 1 then .skip "out of fuel" else .fail m
    | .done p => p
    | .overrun => .skip "budget"
    | .internal m => .skip ("internal error: " ++ trunc 60 m)
  if let .fail m := r' then
    IO.println s!"VIOLATION [{prop}] {label}\n{String.join ((hsLines (trunc 1500 m)).map fun l => "    " ++ l ++ "\n")}"
    (← IO.getStdout).flush
  st.modify fun s =>
    let s := if s.m.contains prop then s else { s with order := s.order.push prop }
    let c := s.m.getD prop {}
    let c := match r' with
      | .pass => { c with passed := c.passed + 1 }
      | .fail _ => { c with violated := c.violated + 1 }
      | .skip w => { c with skips := bump w c.skips }
    { s with m := s.m.insert prop c }

/-- run a check under the property budget and record it. -/
def runCheck (o : POpt) (st : IO.Ref Stats) (prop label : String) (f : Unit → PR) : IO Unit := do
  record st prop label (← timed o.propMs f)

------------------------------------------------------------------------
-- The properties

/-- the fuel of the checks -/
def fuel : Nat := defaultFuel

/-- the context with nothing locked -/
def unlocked (cx : Cx) : Cx := { cx with locks := {} }

/-- print a value in a context, briefly. -/
def showV (cx : Cx) (v : Val) : String := trunc 300 (cx.showV v)

/-- read-back: the (normalised) value of the body of `x : A = b` quoted back must
check against `A` and be convertible with `x`. -/
def propReadback (nf : Bool) (cx : Cx) (i : String) (a b : Exp) : PR :=
  let v0 := cx.ev b
  let v := if nf then nfVal fuel cx.locks v0 else v0
  match quote cx v with
  | none => .skip "not quotable"
  | some q =>
    let ta := cx.ev a
    let typed : Option PR := match check fuel cx q ta with
      | .ok _ => none
      | .error m => match check fuel (unlocked cx) q ta with
        | .ok _ => some (.skip "checks only with nothing locked")
        | .error _ => some (.fail ("the read-back does not check against the type\n  read-back: "
            ++ trunc 600 (pretty q) ++ "\n  type: " ++ showV cx ta ++ "\n  error: " ++ trunc 600 m))
    match typed with
    | some r => r
    | none =>
      if conv fuel (unlocked cx).cc (cx.ev q) (lookupVal fuel cx.env i) then .pass
      else .fail ("the read-back is not convertible with the definition\n  read-back: " ++ trunc 600 (pretty q))

/-- read-back of a type: the normalised value of `A` quoted back is a type convertible with `A`. -/
def propReadbackType (cx : Cx) (a : Exp) : PR :=
  let ta := cx.ev a
  match quote cx (nfVal fuel cx.locks ta) with
  | none => .skip "not quotable"
  | some q =>
    match checkType fuel cx q with
    | .error m =>
      match checkType fuel (unlocked cx) q with
      | .ok _ => .skip "checks only with nothing locked"
      | .error _ => .fail ("the read-back of the type is not a type\n  read-back: " ++ trunc 600 (pretty q)
          ++ "\n  error: " ++ trunc 600 m)
    | .ok _ =>
      if conv fuel (unlocked cx).cc (cx.ev q) ta then .pass
      else .fail ("the read-back of the type is not convertible with it\n  read-back: " ++ trunc 600 (pretty q)
          ++ "\n  type: " ++ showV cx ta)

/-- substitution: `f : (x : D) -> B` applied to each constructor `c` of `D` without fields. -/
def propSubst (cx : Cx) (i : String) (a b : Exp) : List PR :=
  match cx.force (cx.ev a) with
  | .pi dom y bb r =>
    match cx.force dom with
    | .sum _ _ [] cs _ =>
      let closed := cs.filter fun l => l.tel.isEmpty && l.es.isEmpty
      if closed.isEmpty then [.skip "no constructor without fields"] else
      closed.map fun l =>
        let c := Exp.con l.c []
        let e := Exp.app (.var i) c
        match inferD fuel cx e with
        | .error m => .fail ("the application to " ++ l.c ++ " is rejected: " ++ trunc 600 m)
        | .ok t =>
          let expected := capp fuel y bb r (.con l.c [])
          if !conv fuel (unlocked cx).cc t expected then
            .fail ("the type inferred for the application to " ++ l.c ++ "\n  " ++ showV cx t
              ++ "\n  is not the instantiated type\n  " ++ showV cx expected)
          else if !conv fuel (unlocked cx).cc (cx.ev e) (vapp fuel (cx.ev b) (.con l.c [])) then
            .fail ("the value of the application to " ++ l.c ++ " is not the body applied to it")
          else .pass
    | .sum .. => [.skip "domain is an indexed family"]
    | _ => [.skip "domain is not a data type"]
  | _ => [.skip "not a function type"]

/-- equal by structure, or at least convertible. -/
def sameOrConv (cc : CC) (u v : Val) : Bool := eqVal fuel u v || conv fuel cc u v

/-- determinism of evaluation and idempotence of weak head normal form, on a term. -/
def propDet (cx : Cx) (e : Exp) : PR × PR :=
  -- two evaluations, with different fuel so that they are not shared
  let v1 := eval fuel cx.env e
  let v2 := eval (fuel - 1) cx.env e
  let det :=
    if conv fuel cx.cc v1 v2 then .pass
    else .fail ("two evaluations of " ++ trunc 300 (pretty e) ++ " are not convertible:\n  "
      ++ showV cx v1 ++ "\n  " ++ showV cx v2)
  let idem := fun (s : Locks) =>
    let w := whnf fuel s v1
    let ww := whnf fuel s w
    let w2 := whnf (fuel - 1) s v2
    if !sameOrConv cx.cc w ww then
      some ("whnf is not idempotent on " ++ trunc 300 (pretty e) ++ ":\n  " ++ showV cx w ++ "\n  " ++ showV cx ww)
    else if !sameOrConv cx.cc w w2 then
      some ("two whnf of " ++ trunc 300 (pretty e) ++ " differ:\n  " ++ showV cx w ++ "\n  " ++ showV cx w2)
    else none
  let idemR := match idem cx.locks with
    | some m => .fail m
    | none => match idem {} with
      | some m => .fail ("(nothing locked) " ++ m)
      | none => .pass
  (det, idemR)

/-- a sampled accepted definition, with the values its conversion tests use. -/
structure Item' where
  /-- the label -/
  label : String
  /-- the context it was checked in -/
  cx : Cx
  /-- its id -/
  i : String
  /-- its type -/
  a : Exp
  /-- its body -/
  b : Exp
  deriving Inhabited

/-- the conversion laws on the sampled definitions. -/
def convLaws (o : POpt) (st : IO.Ref Stats) (items : Array Item') : IO Unit := do
  -- reflexivity, and the transitivity of the chains each definition gives
  for it in items do
    let cx := it.cx
    runCheck o st "conv-refl" it.label fun _ =>
      let ta := cx.ev it.a
      let ta' := (cx.tys.find? it.i).getD (eval (fuel - 1) cx.env it.a)
      let vb := cx.ev it.b
      if !conv fuel cx.cc ta ta' then .fail "the type is not convertible with itself"
      else if !conv fuel cx.cc vb (eval (fuel - 1) cx.env it.b) then .fail "the body is not convertible with itself"
      else if !conv fuel (unlocked cx).cc (lookupVal fuel cx.env it.i) vb then
        .fail "the definition is not convertible with its body (nothing locked)"
      else .pass
    runCheck o st "conv-trans" it.label fun _ =>
      -- x = b, b = whnf b  ⟹  x = whnf b ;  A = nf A, nf A = A'  ⟹  A = A'
      let cc0 := (unlocked cx).cc
      let x := lookupVal fuel cx.env it.i
      let vb := cx.ev it.b
      let wb := whnf fuel {} vb
      let ta := cx.ev it.a
      let na := nfVal fuel cx.locks ta
      let ta' := (cx.tys.find? it.i).getD ta
      let r1 := if conv fuel cc0 x vb && conv fuel cc0 vb wb then
          (if conv fuel cc0 x wb then none else some "x = b and b = whnf b, but not x = whnf b")
        else none
      let r2 := if conv fuel cx.cc ta na && conv fuel cx.cc na ta' then
          (if conv fuel cx.cc ta ta' then none else some "A = nf A and nf A = A', but not A = A'")
        else none
      match r1, r2 with
      | some m, _ => .fail m
      | _, some m => .fail m
      | none, none => .pass
  let n := items.size
  if n < 2 then return
  -- symmetry on pairs of types, and of definitions whose types are convertible
  let mut s : UInt64 := (o.seed.toUInt64) ^^^ 0x5bd1e995
  for _ in [0:o.max] do
    s := lcgNext s
    let j := (s >>> 33).toNat % n
    s := lcgNext s
    let k := (s >>> 33).toNat % n
    let (p, q) := if j ≤ k then (items[j]!, items[k]!) else (items[k]!, items[j]!)
    let cx := q.cx
    runCheck o st "conv-sym" (p.label ++ " / " ++ q.label) fun _ =>
      let laws := fun (cc : CC) (tag : String) =>
        let tp := p.cx.ev p.a
        let tq := q.cx.ev q.a
        let r1 := conv fuel cc tp tq
        let r2 := conv fuel cc tq tp
        if r1 != r2 then some (tag ++ "the types: conv A B = " ++ toString r1 ++ ", conv B A = " ++ toString r2
          ++ "\n  A = " ++ showV cx tp ++ "\n  B = " ++ showV cx tq)
        else if r1 then
          let xp := lookupVal fuel p.cx.env p.i
          let xq := lookupVal fuel q.cx.env q.i
          let s1 := conv fuel cc xp xq
          let s2 := conv fuel cc xq xp
          if s1 != s2 then some (tag ++ "the definitions: conv x y = " ++ toString s1 ++ ", conv y x = " ++ toString s2)
          else none
        else none
      match laws cx.cc "" with
      | some m => .fail m
      | none => match laws (unlocked cx).cc "(nothing locked) " with
        | some m => .fail m
        | none => .pass
  -- transitivity on triples of types
  for _ in [0:o.max] do
    s := lcgNext s
    let j := (s >>> 33).toNat % n
    s := lcgNext s
    let k := (s >>> 33).toNat % n
    s := lcgNext s
    let l := (s >>> 33).toNat % n
    let ord := [j, k, l].mergeSort (· ≤ ·)
    let last := items[ord.getLast!]!
    let (a, b, c) := (items[j]!, items[k]!, items[l]!)
    let cx := last.cx
    let ta := a.cx.ev a.a
    let tb := b.cx.ev b.a
    let tc := c.cx.ev c.a
    let r ← timed o.propMs fun _ =>
      if conv fuel cx.cc ta tb && conv fuel cx.cc tb tc then
        if conv fuel cx.cc ta tc then PR.pass
        else .fail ("A = B and B = C but not A = C\n  A = " ++ showV cx ta ++ "\n  B = " ++ showV cx tb
          ++ "\n  C = " ++ showV cx tc)
      else .skip "premises do not hold"
    record st "conv-trans" (a.label ++ " / " ++ b.label ++ " / " ++ c.label) r

------------------------------------------------------------------------
-- Metamorphic tests

/-- the statuses of the declarations of a program, with their labels. -/
def statusesOf (o : POpt) (us : List Decl) : IO (List String × Array Status) := do
  let (_, sites, _) := chunkCheck fuel (programCx us) us
  let sts ← runSites o.budgetMs sites
  return (sites.map (·.label), sts)

/-- compare the statuses of a transformed program with the original ones, one result per
declaration; the declarations inserted by weakening are left out. -/
def compareStatuses (labels : List String) (orig : Array Status)
    (labels' : List String) (sts' : Array Status) : List (String × Outcome PR) :=
  let pairs := (labels'.zip sts'.toList).filter fun (l, _) => !l.startsWith weakPrefix
  if pairs.length != labels.length then
    [("(program)", .done (.fail s!"{labels.length} declarations, but {pairs.length} after the transformation"))]
  else
    ((labels.zip orig.toList).zip pairs).map fun ((l, s0), (l', s1)) =>
      if l != l' then (l, .done (.fail s!"the declaration became {l'}"))
      else if s0 == .overrun || s1 == .overrun then (l, .done (.skip "overrun"))
      else if s0 == s1 then (l, .done .pass)
      else (l, .done (.fail s!"{s0.str} in the original program, {s1.str} after the transformation"))

/-- whether a comparison found no difference. -/
def noDiff (rs : List (String × Outcome PR)) : Bool :=
  rs.all fun (_, r) => match r with
    | .done (.fail _) => false
    | _ => true

------------------------------------------------------------------------
-- The driver

/-- test the properties on one file; gives the number of violations. -/
def runFile (env : Environment) (f : String) (o : POpt) : IO Nat := do
  let t0 ← IO.monoMsNow
  match ← loadProgram env f with
  | .error msg => IO.println (f ++ ": " ++ msg); return 0
  | .ok us =>
    let (_, sites, _) := chunkCheck fuel (programCx us) us
    let sts ← runSites o.budgetMs sites
    let nFail := (sts.toList.filter (· != .ok)).length
    IO.println s!"{f}: {sites.length} declarations, {nFail} failed"
    (← IO.getStdout).flush
    let st ← IO.mkRef ({} : Stats)
    let accepted : Array Item' := ((sites.zip sts.toList).filterMap fun (s, t) =>
      match s.unit, t with
      | .defn i _ a b, .ok => some (Item'.mk s.label s.cx i a b)
      | _, _ => none).toArray
    let idx := sampleIdx o.seed.toUInt64 accepted.size o.max
    let items := idx.toArray.map (accepted[·]!)
    for it in items do
      let cx := it.cx
      runCheck o st "readback" it.label fun _ => propReadback false cx it.i it.a it.b
      runCheck o st "readback-nf" it.label fun _ => propReadback true cx it.i it.a it.b
      runCheck o st "readback-type" it.label fun _ => propReadbackType cx it.a
      let rs ← timed o.propMs fun _ => propSubst cx it.i it.a it.b
      match rs with
      | .done l => for r in l do record st "subst" it.label (.done r)
      | .overrun => record st "subst" it.label .overrun
      | .internal m => record st "subst" it.label (.internal m)
      runCheck o st "eval-det" it.label fun _ =>
        match (propDet cx it.b).1, (propDet cx it.a).1 with
        | .fail m, _ => .fail m
        | _, .fail m => .fail m
        | _, _ => .pass
      runCheck o st "whnf-idem" it.label fun _ =>
        match (propDet cx it.b).2, (propDet cx it.a).2 with
        | .fail m, _ => .fail m
        | _, .fail m => .fail m
        | _, _ => .pass
    convLaws o st items
    if o.meta_ then
      let labels := sites.map (·.label)
      -- both transformations at once; on a difference, each one alone
      let (l1, s1) ← statusesOf o (alphaUnits (weakenProgram us))
      let both := compareStatuses labels sts l1 s1
      if noDiff both then
        for (l, r) in both do
          record st "alpha" l r
          record st "weakening" l r
      else
        let (la, sa) ← statusesOf o (alphaUnits us)
        for (l, r) in compareStatuses labels sts la sa do record st "alpha" l r
        let (lw, sw) ← statusesOf o (weakenProgram us)
        for (l, r) in compareStatuses labels sts lw sw do record st "weakening" l r
    let s ← st.get
    let mut viol := 0
    for p in s.order do
      let c := s.m.getD p {}
      viol := viol + c.violated
      let nskip := c.skips.foldl (fun n (_, k) => n + k) 0
      let why := if c.skips.isEmpty then "" else
        " (" ++ ", ".intercalate (c.skips.map fun (w, k) => s!"{w}: {k}") ++ ")"
      IO.println s!"  {p}: {c.passed} passed, {c.violated} violated, {nskip} skipped{why}"
    let t1 ← IO.monoMsNow
    IO.println s!"{f}: {items.size} of {accepted.size} accepted definitions sampled, {viol} violations, {(t1 - t0) / 1000} s"
    return viol

/-- the entry point:  `segprop file.seg [options]`. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | f :: rest =>
    let env ← loadGrammarEnv
    let v ← runFile env f (parsePOpts {} rest)
    return if v > 0 then 1 else 0
  | [] =>
    IO.println "usage: segprop file.seg [--max N] [--budget s] [--prop-budget ms] [--no-meta] [--seed n]"
    return 2
