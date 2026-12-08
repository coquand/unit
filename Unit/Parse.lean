module

public import Unit.Grammar
public import Unit.Raw
public import Unit.Lexer

/-!
# Parsing seg

Unit/Parse.lean -- from the Lean syntax trees of Unit/Grammar.lean to the raw
syntax of Unit/Raw.lean, and the parser entry point.

## Main definitions

* `convE`, `convUnit`, `convUnits` (with `convCs`, `convTel`, `convArg`, `convBody`,
  `convBranch`): the conversion of syntax trees to raw expressions and units.
* `calcChain`: the desugaring of equational `calc` chains to `idJ`.
* `parseUnits`: lex, parse with the `seg_prog` category and convert a source file;
  parser errors are reported at source positions (`cleanMsg`).
-/

@[expose] public section

namespace Unit

open Lean

/-- the conversion monad: reads the emitted text (for occurrence numbers) and may fail
with a message. -/
abbrev CM := ReaderT Emitted (Except String)

/-- the string of an identifier node (its last name component). -/
def identStr (stx : Syntax) : String :=
  match stx.getId with
  | .str _ s => s
  | n => n.toString

/-- the occurrence number of a syntax node (as in SegParse: the number of tokens from
here to the end). -/
def occOf (stx : Syntax) : CM Nat := do
  let em ← read
  match stx.getPos? with
  | some p => pure (em.occ p.byteIdx)
  | none => pure 0

/-- whether a syntax node has the given kind. -/
def kindIs (stx : Syntax) (n : Name) : Bool := stx.getKind == n

/-- An equational chain  calc A { a0 =< p1 > a1 .. }, desugared to idJ
right nested (as SegParse.calcChain). -/
def calcChain (a x : R) (steps : List (R × R)) : R :=
  -- the motive of J at the base point b:  \ (w : A) (r : Id A b w) -> Id A x0 w
  let motive (b x0 : R) := R.lam [("%w", some a), ("%r", some (.idT a b (.var "%w")))]
    (.idT a x0 (.var "%w"))
  let rec go (x0 : R) : List (R × R) → R
    | [] => .hole
    | [(p, _)] => p
    | (p, y) :: rest =>
      let lastPt := (rest.getLast?.map (·.2)).getD .hole
      .idJ a y (motive y x0) p lastPt (go y rest)
  match steps with
  | [(p, y)] => .idJ a x (motive x x) (.refl x) y p
  | _ => go x steps

/-- the depth of a syntax tree: a leaf has depth 0, a node one more than its deepest
child. -/
def syntaxDepth : Syntax → Nat
  | .node _ _ args => args.attach.foldl (fun m ⟨c, _⟩ => max m (syntaxDepth c)) 0 + 1
  | _ => 0

/-- the error when the fuel of the conversion runs out; this does not happen when the
fuel is greater than the depth of the syntax tree (see `convUnits`). -/
def outOfFuel : String := "internal: syntax tree deeper than the conversion fuel"

/-! The conversion functions take a fuel `n + 1`, and call each other on children (or
deeper descendants) of their syntax argument with fuel `n`. `stx[i]`, `getArgs` and
`getSepArgs` give children (or `Syntax.missing`, of depth 0), whose depth is less than
that of the parent node, so with initial fuel `syntaxDepth stx + 1` the fuel stays
greater than the depth of the current tree and never runs out. -/

mutual

/-- convert a constraint  `l < m`,  `l <= m`  or  `l = m`. -/
def convCs : Nat → Syntax → CM RCs
  | 0, _ => throw outOfFuel
  | n + 1, stx => do
    let l ← convE n stx[0]
    let m ← convE n stx[2]
    let rel := if kindIs stx ``Grammar.csLt then Rel.lt
      else if kindIs stx ``Grammar.csLe then Rel.le else Rel.eq
    pure (.mk l rel m)

/-- convert a telescope group; a group of type `Level` declares level variables. -/
def convTel : Nat → Syntax → CM TItem
  | 0, _ => throw outOfFuel
  | n + 1, stx => do
    let k := stx.getKind
    if k == ``Grammar.telVars then
      let xs := stx[1].getArgs.toList.map identStr
      let a ← convE n stx[3]
      match a with
      | .var "Level" => pure (.lvls xs)
      | _ => pure (.vars xs a)
    else if k == ``Grammar.telHid then
      let xs := stx[1].getArgs.toList.map identStr
      let a ← convE n stx[3]
      pure (.varsH xs a)
    else if k == ``Grammar.telCs then
      let cs ← stx[1].getSepArgs.toList.mapM (convCs n)
      pure (.cs cs)
    else throw s!"internal: telescope {k}"

/-- convert a sequence of telescope groups. -/
def convTels : Nat → Syntax → CM (List TItem)
  | 0, _ => throw outOfFuel
  | n + 1, stx => stx.getArgs.toList.mapM (convTel n)

/-- convert an instance argument, named or positional. -/
def convArg : Nat → Syntax → CM (Option String × R)
  | 0, _ => throw outOfFuel
  | n + 1, stx => do
    if kindIs stx ``Grammar.argNamed then
      pure (some (identStr stx[0]), ← convE n stx[2])
    else pure (none, ← convE n stx[0])

/-- convert a body: an expression with its optional where block. -/
def convBody : Nat → Syntax → CM RBody
  | 0, _ => throw outOfFuel
  | n + 1, stx => do
    let e ← convE n stx[0]
    let us ← if stx[1].getNumArgs == 0 then pure [] else convUnits n stx[1][2]
    pure (.mk e us)

/-- convert a split branch to its label, pattern variables, recursive results and body. -/
def convBranch : Nat → Syntax → CM (String × List String × List String × RBody)
  | 0, _ => throw outOfFuel
  | n + 1, stx => do
    let c := identStr stx[0]
    let xs := stx[1].getArgs.toList.map identStr
    let rs := if stx[2].getNumArgs == 0 then [] else stx[2][1].getArgs.toList.map identStr
    let b ← convBody n stx[4]
    pure (c, xs, rs, b)

/-- convert an expression; a `_` becomes a hole, and `calc` chains are desugared. -/
def convE : Nat → Syntax → CM R
  | 0, _ => throw outOfFuel
  | n + 1, stx => do
    let k := stx.getKind
    let a (i : Nat) := convE n stx[i]
    let ids (i : Nat) := stx[i].getArgs.toList.map identStr
    if k == ``Grammar.eVar then
      let x := identStr stx[0]
      pure (if x == "_" then .hole else .var x)
    else if k == ``Grammar.eApp then pure (.app (← a 0) (← a 1))
    else if k == ``Grammar.eLApp then pure (.lapp (← a 0) (← a 2))
    else if k == ``Grammar.eHid then pure (.app (← a 0) (.hid (← a 2)))
    else if k == ``Grammar.eFst then pure (.fst (← a 0))
    else if k == ``Grammar.eSnd then pure (.snd (← a 0))
    else if k == ``Grammar.eDot then pure (.dot (← a 0) (identStr stx[2]))
    else if k == ``Grammar.eSuc then pure (.suc (← a 0))
    else if k == ``Grammar.eInst then
      pure (.inst (← a 0) (← stx[2].getSepArgs.toList.mapM (convArg n)))
    else if k == ``Grammar.eParen then
      let es ← stx[1].getSepArgs.toList.mapM (convE n)
      match es with
      | [e] => pure e
      | _ => pure (.tuple es)
    else if k == ``Grammar.eLam then
      let bs ← stx[1].getArgs.toList.mapM fun b => do
        if kindIs b ``Grammar.lbTyped then
          let t ← convE n b[3]
          pure (b[1].getArgs.toList.map fun x => (identStr x, some t))
        else pure [(identStr b[0], none)]
      pure (.lam bs.flatten (← a 3))
    else if k == ``Grammar.eLLam then pure (.llam (ids 1) (← a 3))
    else if k == ``Grammar.eLPi then pure (.lpi (ids 1) (← a 3))
    else if k == ``Grammar.eCPi then pure (.cpi (← stx[1].getSepArgs.toList.mapM (convCs n)) (← a 3))
    else if k == ``Grammar.ePi then pure (.pi (← convTels n stx[0]) (← a 2))
    else if k == ``Grammar.eSig then pure (.sig (← convTels n stx[0]) (← a 2))
    else if k == ``Grammar.eArr then pure (.arr (← a 0) (← a 2))
    else if k == ``Grammar.eTimes then pure (.times (← a 0) (← a 2))
    else if k == ``Grammar.eMax then pure (.max (← a 0) (← a 2))
    else if k == ``Grammar.eU then pure (.U (← a 1))
    else if k == ``Grammar.eId then pure (.idT (← a 1) (← a 2) (← a 3))
    else if k == ``Grammar.eRefl then pure (.refl (← a 1))
    else if k == ``Grammar.eNew then pure (.new (← a 1))
    else if k == ``Grammar.eIdJ then
      pure (.idJ (← a 1) (← a 2) (← a 3) (← a 4) (← a 5) (← a 6))
    else if k == ``Grammar.eCalc then
      let ty ← a 1
      let x0 ← a 3
      let steps ← stx[4].getArgs.toList.mapM fun st => do
        pure ((← convE n st[2]), (← convE n st[4]))
      pure (calcChain ty x0 steps)
    else if k == ``Grammar.eLet then
      pure (.letE (← convUnits n stx[2]) (← a 5))
    else if k == ``Grammar.eSplit then
      let o ← occOf stx
      pure (.split o (← stx[2].getSepArgs.toList.mapM (convBranch n)))
    else throw s!"internal: expression {k}"

/-- convert a semicolon-separated sequence of units. -/
def convUnits : Nat → Syntax → CM (List RUnit)
  | 0, _ => throw outOfFuel
  | n + 1, stx => do
    let us ← stx.getSepArgs.toList.mapM (convUnit n)
    pure us.flatten

/-- convert a unit; a module head may give several -/
def convUnit : Nat → Syntax → CM (List RUnit)
  | 0, _ => throw outOfFuel
  | n + 1, stx => do
    let k := stx.getKind
    let a (i : Nat) := convE n stx[i]
    let one (u : RUnit) : CM (List RUnit) := pure [u]
    if k == ``Grammar.uDef then
      let o ← occOf stx
      let tel ← convTels n stx[1]
      let ty ← a 3
      let b ← if stx[4].getNumArgs == 0 then pure none else some <$> convBody n stx[4][1]
      one (.defn o (identStr stx[0]) tel ty b)
    else if k == ``Grammar.uData then
      let o ← occOf stx
      let tel ← convTels n stx[2]
      let ty ← if stx[3].getNumArgs == 0 then pure none else some <$> convE n stx[3][1]
      let ls ← stx[5].getSepArgs.toList.mapM fun l => do
        let tg ← if l[2].getNumArgs == 0 then pure none else some <$> convE n l[2][1]
        pure (identStr l[0], ← convTels n l[1], tg)
      one (.data o (identStr stx[1]) tel ty ls)
    else if k == ``Grammar.uNormal then one (.normal (← a 2))
    else if k == ``Grammar.uType then one (.type (← a 2))
    else if k == ``Grammar.uConv then one (.conv (← a 2) (← a 4))
    else if k == ``Grammar.uFails then one (.fails (← convUnits n stx[3]))
    else if k == ``Grammar.uLevel then one (.level (stx[1].getArgs.toList.map identStr))
    else if k == ``Grammar.uCstr then one (.cstr (← stx[1].getSepArgs.toList.mapM (convCs n)))
    else if k == ``Grammar.uOpaque then one (.opaque (← a 1))
    else if k == ``Grammar.uTransparent then one (.transparent (← a 1))
    else if k == ``Grammar.uTransAll then one .transAll
    else if k == ``Grammar.uOpen then
      let o ← occOf stx
      one (.openU o (← a 1))
    else if k == ``Grammar.uImport then one (.importU (identStr stx[1]))
    else if k == ``Grammar.uRecord then
      one (.module true (identStr stx[1]) (← convTels n stx[2]) (← convUnits n stx[4]))
    else if k == ``Grammar.uModInst then one (.modInst (identStr stx[1]) (← a 3))
    else if k == ``Grammar.uModule then
      let x := identStr stx[1]
      let tel ← convTels n stx[2]
      if tel.any (fun t => match t with | .varsH .. => true | _ => false) then
        throw ("module " ++ x ++ ": a module has no hidden parameters; write ( .. ) instead of { .. }")
      let pre ← stx[3].getArgs.toList.mapM fun h => do
        let o ← occOf h
        if kindIs h ``Grammar.headDef then
          pure [RUnit.defn o (identStr h[1]) [] (← convE n h[3]) (some (.mk (← convE n h[5]) []))]
        else
          let xs := h[1].getArgs.toList.map identStr
          let ty ← convE n h[3]
          match ty with
          | .var "Level" => pure [RUnit.level xs]
          | _ => pure (xs.zipIdx.map fun (y, j) => RUnit.defn (o - j) y [] ty none)
      let us ← convUnits n stx[5]
      one (.module false x tel (pre.flatten ++ us))
    else throw s!"internal: unit {k}"

end

/-- the readable form of a parser message: the source spellings -/
def cleanMsg (s : String) : String :=
  let names := [("seg_expr", "an expression"), ("seg_cs", "a constraint"),
    ("seg_tel", "a telescope ( .. )"), ("seg_arg", "an argument"), ("seg_branch", "a branch"),
    ("seg_body", "a body"), ("seg_step", "a step  =< p > a"), ("seg_label", "a label"),
    ("seg_headitem", "a parameter ( .. )"), ("seg_unit", "a unit"), ("seg_prog", "a program")]
  let s := names.foldl (fun s (a, b) => s.replace a b) s
  let s := s.replace "⟪λ⟫" "\\"
  let s := s.replace "⟪.⟫" "."
  let s := s.replace "⟪" ""
  let s := s.replace "⟫" ""
  let s := s.replace "«" ""
  s.replace "»" ""

/-- parse a source file into raw units (the environment holds the grammar) -/
def parseUnits (env : Environment) (src : String) : Except String (List RUnit) := do
  let toks ← lexer src
  for t in toks do
    match t.tok with
    | .id "sig" => throw "sig { .. } is not part of the language: declare a record (record R { .. })"
    | .id "struct" => throw "struct { .. } is not part of the language: build an element with new R[..]"
    | _ => pure ()
  let em := emit toks
  match Parser.runParserCategory env `seg_prog em.text "<seg>" with
  | .ok stx => (convUnits (syntaxDepth stx + 1) stx[0]).run em
  | .error msg =>
    -- "<seg>:line:col: message": the position in the source
    let rest := (msg.drop 6).toString
    match rest.splitOn ":" with
    | l :: c :: more =>
      let line := l.toNat?.getD 1
      let col := (c.trimAscii.toString).toNat?.getD 0
      let fm := FileMap.ofString em.text
      let pos := fm.ofPosition ⟨line, col⟩
      let msg' := cleanMsg (":".intercalate more).trimAscii.toString
      if em.toks.isEmpty then throw msg' else
      let i := em.tokenIndex pos.byteIdx
      -- the error is at the token after the last one consumed
      let isAfter := match em.tokAt.find? (fun p => p.2 == i) with
        | some (b, _) => pos.byteIdx > b + 1
        | none => false
      let j := if isAfter && i + 1 < em.toks.size then i + 1 else i
      let t := em.toks[j]!
      let found := " ".intercalate ((em.toks.extract j (j + 8)).toList.map (·.tok.render))
      throw s!"line {t.line}, column {t.col}: {msg'}\n  at: {if found.isEmpty then "<end of input>" else found}"
    | _ => throw (cleanMsg msg)

end Unit
