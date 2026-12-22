module

public import Unit.Parse
public import Unit.Resolve
public import Unit.Units

/-!
# The seg executable

seg file.seg [+id | -id | --none | -v | --only M | --only-top M]...
seg file.seg --quote-test f

Parses (Lean parser categories, Unit/Grammar.lean), expands imports,
resolves and checks a file.  Each declaration has a budget of ten seconds;
an overrun is reported as a failure, with the name of the declaration.  The
lock strategy is a property of the run: +id locks id and -id unlocks it on
top of what the file declares, --none ignores the file's locks.

import F ;  splices the file F.seg (same directory) as  module F { .. }.
A file is imported once; later imports of it are dropped.

## Main definitions

* `Opt`, `parseOpts`: the command line options.
* `expand`, `loadProgram`: reading, parsing, import expansion and resolution.
* `adjust`: the lock options applied to a program.
* `runEvents`, `runFile`: checking under a time budget, and the report.
* `quoteTest`, `quoteTestFile`: the `--quote-test` mode.
* `main`: the entry point.
-/

public section

open Lean Unit

/-- the command line options. -/
structure Opt where
  /-- the ids to lock (`+id`). -/
  on : List String := []
  /-- the ids to unlock (`-id`). -/
  off : List String := []
  /-- whether to ignore the locks the file declares (`--none`). -/
  none_ : Bool := false
  /-- whether to print the time of every declaration (`-v`). -/
  verbose : Bool := false
  /-- check only the declarations inside these modules (`--only M`). -/
  only : List String := []
  /-- check only the declarations directly inside these modules (`--only-top M`). -/
  onlyTop : List String := []
  /-- the time budget of each declaration, in milliseconds (`--budget s`, in seconds). -/
  budgetMs : Nat := 10000

/-- parse the command line options after the file name; unknown arguments are ignored. -/
def parseOpts (o : Opt) : List String → Opt
  | [] => o
  | "--only" :: m :: rest => parseOpts { o with only := m :: o.only } rest
  | "--only-top" :: m :: rest => parseOpts { o with onlyTop := m :: o.onlyTop } rest
  | "--budget" :: s :: rest => parseOpts { o with budgetMs := (s.toNat?.getD 10) * 1000 } rest
  | "--none" :: rest => parseOpts { o with none_ := true } rest
  | "-v" :: rest => parseOpts { o with verbose := true } rest
  | a :: rest =>
    if a.startsWith "+" then parseOpts { o with on := (a.drop 1).toString :: o.on } rest
    else if a.startsWith "-" && !a.startsWith "--" then
      parseOpts { o with off := (a.drop 1).toString :: o.off } rest
    else parseOpts o rest

/-- the implementation of `enableInits`: allow the initializers of imported modules to run. -/
unsafe def enableInitsImpl : IO Unit := enableInitializersExecution

/-- allow the initializers of imported modules (the grammar's parser tables) to run; an
opaque runtime action, so that the code using it needs no `unsafe`. -/
@[implemented_by enableInitsImpl] opaque enableInits : IO Unit

/-- load the environment holding the grammar (the module `Unit.Grammar`), searching the
library next to the executable. -/
def loadGrammarEnv : IO Environment := do
  let app ← IO.appPath
  initSearchPath (← findSysroot)
  match app.parent.bind (·.parent) with
  | some d => searchPathRef.modify ((d / "lib" / "lean") :: ·)
  | none => pure ()
  enableInits
  importModules #[{ module := `Unit.Grammar }] {} (loadExts := true)

/-- the directory of a file, `.` if it has none. -/
def dirOf (p : System.FilePath) : System.FilePath :=
  match p.parent with
  | some d => d
  | none => "."

/-- the base name of a file, without directory and extension. -/
def baseName (p : System.FilePath) : String := (p.fileStem.getD p.toString)

/-- expand imports, depth first, each file once; `fuel` bounds the nesting of modules
and imports (`defaultFuel` at the top: ample) -/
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

mutual
/-- apply `fix` to the ids of the lock commands of a unit, inside modules too. -/
def adjustUnit (fix : List String → List String) (u : Decl) : Decl :=
  match u with
  | .lock s => .lock (fix s)
  | .mod i x k mus _ => Decl.mkMod i x k (adjustUnits fix mus)
  | _ => u

/-- `adjustUnit` on each unit of a list. -/
def adjustUnits (fix : List String → List String) : List Decl → List Decl
  | [] => []
  | u :: us => adjustUnit fix u :: adjustUnits fix us
end

/-- apply the lock options to the lock commands of a program, and lock the options' ids
from the start. -/
def adjust (o : Opt) (us : List Decl) : List Decl :=
  let fix := fun (s : List String) =>
    (o.on ++ (if o.none_ then [] else s).filter (fun x => !o.off.contains x)).eraseDups
  .lock (fix []) :: adjustUnits fix us

/-- read, parse, expand the imports of and resolve a file, then apply the lock options. -/
def loadProgram (env : Environment) (f : System.FilePath) (o : Opt) : IO (Except String (List Decl)) := do
  let src ← match ← (IO.FS.readFile f).toBaseIO with
    | .ok s => pure s
    | .error e => return .error ("cannot read " ++ f.toString ++ " (" ++ toString e ++ ")")
  let seen ← IO.mkRef [baseName f]
  match parseUnits env src with
  | .error msg => return .error ("PARSE ERROR\n" ++ msg)
  | .ok us0 =>
    match ← (expand defaultFuel env seen (dirOf f) us0).run with
    | .error msg => return .error ("PARSE ERROR\n" ++ msg)
    | .ok rus =>
      match resolveProgram rus with
      | .error msg => return .error ("SCOPE ERROR\n" ++ msg)
      | .ok us => return .ok (adjust o us)

/-- the components of a dotted name. -/
def splitDots (s : String) : List String := s.splitOn "."

/-- whether an event belongs to a declaration inside the module `m`, at any depth. -/
def inModule (m : String) (e : Event) : Bool := (splitDots e.label).contains m

/-- whether an event belongs to a declaration directly inside the module `m`. -/
def inModuleTop (m : String) (e : Event) : Bool :=
  match (splitDots e.label).reverse with
  | _ :: p :: _ => p == m
  | _ => false

/-- indent every line of a message by two spaces. -/
def indent (s : String) : String :=
  String.join ((hsLines s).map fun l => "  " ++ l ++ "\n")

/-- format milliseconds as seconds with two decimals. -/
def fmtSecs (ms : Nat) : String :=
  let s := ms / 1000
  let r := (ms % 1000) / 10
  s!"{s}.{if r < 10 then "0" else ""}{r}"

/-- check the events (each with the budget); prints the failures and the
outputs; returns (declarations, failures) -/
def runEvents (o : Opt) (evs : List Event) : IO (Nat × Nat) := do
  let mut count := 0
  let mut failures := 0
  for e in evs do
    internalErr.set none
    budgetOver.set false
    budgetTick.set 0
    let t1 ← IO.monoMsNow
    budgetDeadline.set (t1 + o.budgetMs)
    let r ← IO.lazyPure fun _ => e.result.get
    let t2 ← IO.monoMsNow
    budgetDeadline.set 0
    count := count + 1
    let over ← budgetOver.get
    let ierr ← internalErr.get
    if over then
      failures := failures + 1
      IO.println s!"OVERRUN ({o.budgetMs / 1000} s): {e.label}"
    else match ierr with
      | some m =>
        failures := failures + 1
        IO.println s!"INTERNAL ERROR in {e.label}: {m}"
      | none =>
        match r with
        | .error msg =>
          failures := failures + 1
          IO.print s!"FAILED: {e.label}\n{indent msg}"
        | .ok out =>
          for l in out do IO.println l
          if o.verbose || t2 - t1 > 1000 then
            IO.println s!"  {e.label}  {fmtSecs (t2 - t1)} s"
    (← IO.getStdout).flush
  return (count, failures)

/-- PRIMREC.md 5.4: the read-back of a nested split under canonical and
under abstract recursive results -/
def quoteTest (cx : Cx) (i : String) : List String :=
  match whnf defaultFuel {} (lookupVal defaultFuel cx.env i) with
  | f@(.split t _ ki _ bs rho _) =>
    bs.flatMap fun (Branch.mk c xs rs b) =>
      if rs.isEmpty then [] else
      let k0 := cx.k
      let kiN := ki.toNat
      let is := (List.range kiN).map fun (j : Nat) => Val.gen (k0 + (j : Int))
      let k := k0 + kiN
      let n := xs.length
      let gens := (List.range n).map fun (j : Nat) => Val.gen (k + (j : Int))
      let rgens := (List.range rs.length).map fun (j : Nat) => Val.gen (k + n + (j : Int))
      let rho' := recIdxBind t is ((bindAll rho xs gens).getD rho)
      let canonical := eval defaultFuel (recBind defaultFuel t c (is.foldl (vapp defaultFuel) f) rho' xs gens rs) b
      let abstract_ := eval defaultFuel ((bindAll rho' (recNames rs) rgens).getD rho') b
      let sc0 := scopeOf cx
      let sc := { sc0 with
        gens := ((List.range kiN).map fun (j : Nat) => (k0 + (j : Int), "i" ++ toString (j + 1)))
          ++ ((xs ++ recNames rs).zipIdx.map fun (x, (j : Nat)) => (k + (j : Int), x)) ++ sc0.gens
        k := k + n + rs.length }
      let shw := fun (v : Val) => match whnf defaultFuel {} v with
        | w@(.split ..) => match quoteWith defaultFuel sc w with
          | some q => pretty q
          | none => "REFUSED (not written back)"
        | _ => "the branch body is not a split"
      ["branch " ++ c ++ ", canonical recursive results:  " ++ shw canonical,
       "branch " ++ c ++ ", abstract recursive results:   " ++ shw abstract_]
  | _ => ["not a split"]

/-- the `--quote-test` mode: check a file and run `quoteTest` on the definition `x`. -/
def quoteTestFile (env : Environment) (f : String) (x : String) : IO UInt32 := do
  let src ← IO.FS.readFile f
  match parseUnits env src with
  | .error msg => IO.println ("PARSE ERROR\n" ++ msg); return 1
  | .ok us0 =>
    match resolveProgram us0 with
    | .error msg => IO.println ("SCOPE ERROR\n" ++ msg); return 1
    | .ok us =>
      let (_, _, us') := checkUnitsF defaultFuel (programCx us) us
      let (cx, _) := checkUnits (programCx us') us'
      match us'.findSome? (fun u => match u with
          | .defn i y _ _ => if y == x then some i else none
          | _ => none) with
      | some i => for l in quoteTest cx i do IO.println l
      | none => IO.println ("no definition " ++ x)
      return 0

/-- check a file and print the failures, the outputs, a summary and the assumed
parameters; exit code 1 on failure. -/
def runFile (env : Environment) (f : String) (o : Opt) : IO UInt32 := do
  let t0 ← IO.monoMsNow
  match ← loadProgram env f o with
  | .error msg => IO.println msg; return 1
  | .ok us =>
    let (_, evs0) := checkProgram us
    let noSel := o.only.isEmpty && o.onlyTop.isEmpty
    let selected := fun (e : Event) =>
      noSel || e.label == loopLabel || o.only.any (inModule · e) || o.onlyTop.any (inModuleTop · e)
    let (c, n) ← runEvents o (evs0.filter selected)
    let tt ← IO.monoMsNow
    let sel := if noSel then "" else
      " (" ++ " ".intercalate (o.only ++ o.onlyTop) ++ "; the rest trusted)"
    IO.println s!"{f}: {c} declarations{sel}, {n} failed, {fmtSecs (tt - t0)} s"
    let pns := us.filterMap fun u => match u with
      | .par _ x _ => some x
      | _ => none
    if !pns.isEmpty then IO.println ("assuming: " ++ " ".intercalate pns)
    if n > 0 then return 1
    IO.println "OK"
    return 0

/-- the entry point:  `seg file.seg [options]`  or  `seg file.seg --quote-test f`. -/
def main (args : List String) : IO UInt32 := do
  let env ← loadGrammarEnv
  match args with
  | [f, "--quote-test", x] => quoteTestFile env f x
  | f :: rest => runFile env f (parseOpts {} rest)
  | [] => IO.println "usage: seg file.seg [+id] [-id] [--none] [-v]"; return 2
