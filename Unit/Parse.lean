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

public section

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
  let motive (x0 : R) := R.lam ["%w", "%r"] (.idT a x0 (.var "%w"))
  let rec go (x0 : R) : List (R × R) → R
    | [] => .hole
    | [(p, _)] => p
    | (p, y) :: rest =>
      let lastPt := (rest.getLast?.map (·.2)).getD .hole
      .idJ a y (motive x0) p lastPt (go y rest)
  match steps with
  | [(p, y)] => .idJ a x (motive x) (.refl x) y p
  | _ => go x steps

mutual

/-- convert a constraint  `l < m`,  `l <= m`  or  `l = m`. -/
partial def convCs (stx : Syntax) : CM RCs := do
  let l ← convE stx[0]
  let m ← convE stx[2]
  let rel := if kindIs stx ``Grammar.csLt then Rel.lt
    else if kindIs stx ``Grammar.csLe then Rel.le else Rel.eq
  pure (.mk l rel m)

/-- convert a telescope group; a group of type `Level` declares level variables. -/
partial def convTel (stx : Syntax) : CM TItem := do
  let k := stx.getKind
  if k == ``Grammar.telVars then
    let xs := stx[1].getArgs.toList.map identStr
    let a ← convE stx[3]
    match a with
    | .var "Level" => pure (.lvls xs)
    | _ => pure (.vars xs a)
  else if k == ``Grammar.telHid then
    let xs := stx[1].getArgs.toList.map identStr
    let a ← convE stx[3]
    pure (.varsH xs a)
  else if k == ``Grammar.telCs then
    let cs ← stx[1].getSepArgs.toList.mapM convCs
    pure (.cs cs)
  else throw s!"internal: telescope {k}"

/-- convert a sequence of telescope groups. -/
partial def convTels (stx : Syntax) : CM (List TItem) :=
  stx.getArgs.toList.mapM convTel

/-- convert an instance argument, named or positional. -/
partial def convArg (stx : Syntax) : CM (Option String × R) := do
  if kindIs stx ``Grammar.argNamed then
    pure (some (identStr stx[0]), ← convE stx[2])
  else pure (none, ← convE stx[0])

/-- convert a body: an expression with its optional where block. -/
partial def convBody (stx : Syntax) : CM RBody := do
  let e ← convE stx[0]
  let us ← if stx[1].getNumArgs == 0 then pure [] else convUnits stx[1][2]
  pure (.mk e us)

/-- convert a split branch to its label, pattern variables, recursive results and body. -/
partial def convBranch (stx : Syntax) : CM (String × List String × List String × RBody) := do
  let c := identStr stx[0]
  let xs := stx[1].getArgs.toList.map identStr
  let rs := if stx[2].getNumArgs == 0 then [] else stx[2][1].getArgs.toList.map identStr
  let b ← convBody stx[4]
  pure (c, xs, rs, b)

/-- convert an expression; a `_` becomes a hole, and `calc` chains are desugared. -/
partial def convE (stx : Syntax) : CM R := do
  let k := stx.getKind
  let a (i : Nat) := convE stx[i]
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
    pure (.inst (← a 0) (← stx[2].getSepArgs.toList.mapM convArg))
  else if k == ``Grammar.eParen then
    let es ← stx[1].getSepArgs.toList.mapM convE
    match es with
    | [e] => pure e
    | _ => pure (.tuple es)
  else if k == ``Grammar.eLam then pure (.lam (ids 1) (← a 3))
  else if k == ``Grammar.eLLam then pure (.llam (ids 1) (← a 3))
  else if k == ``Grammar.eLPi then pure (.lpi (ids 1) (← a 3))
  else if k == ``Grammar.eCPi then pure (.cpi (← stx[1].getSepArgs.toList.mapM convCs) (← a 3))
  else if k == ``Grammar.ePi then pure (.pi (← convTels stx[0]) (← a 2))
  else if k == ``Grammar.eSig then pure (.sig (← convTels stx[0]) (← a 2))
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
      pure ((← convE st[2]), (← convE st[4]))
    pure (calcChain ty x0 steps)
  else if k == ``Grammar.eLet then
    pure (.letE (← convUnits stx[2]) (← a 5))
  else if k == ``Grammar.eSplit then
    let o ← occOf stx
    pure (.split o (← stx[2].getSepArgs.toList.mapM convBranch))
  else throw s!"internal: expression {k}"

/-- convert a semicolon-separated sequence of units. -/
partial def convUnits (stx : Syntax) : CM (List RUnit) := do
  let us ← stx.getSepArgs.toList.mapM convUnit
  pure us.flatten

/-- convert a unit; a module head may give several -/
partial def convUnit (stx : Syntax) : CM (List RUnit) := do
  let k := stx.getKind
  let a (i : Nat) := convE stx[i]
  let one (u : RUnit) : CM (List RUnit) := pure [u]
  if k == ``Grammar.uDef then
    let o ← occOf stx
    let tel ← convTels stx[1]
    let ty ← a 3
    let b ← if stx[4].getNumArgs == 0 then pure none else some <$> convBody stx[4][1]
    one (.defn o (identStr stx[0]) tel ty b)
  else if k == ``Grammar.uData then
    let o ← occOf stx
    let tel ← convTels stx[2]
    let ty ← if stx[3].getNumArgs == 0 then pure none else some <$> convE stx[3][1]
    let ls ← stx[5].getSepArgs.toList.mapM fun l => do
      let tg ← if l[2].getNumArgs == 0 then pure none else some <$> convE l[2][1]
      pure (identStr l[0], ← convTels l[1], tg)
    one (.data o (identStr stx[1]) tel ty ls)
  else if k == ``Grammar.uNormal then one (.normal (← a 2))
  else if k == ``Grammar.uType then one (.type (← a 2))
  else if k == ``Grammar.uConv then one (.conv (← a 2) (← a 4))
  else if k == ``Grammar.uFails then one (.fails (← convUnits stx[3]))
  else if k == ``Grammar.uLevel then one (.level (stx[1].getArgs.toList.map identStr))
  else if k == ``Grammar.uCstr then one (.cstr (← stx[1].getSepArgs.toList.mapM convCs))
  else if k == ``Grammar.uOpaque then one (.opaque (← a 1))
  else if k == ``Grammar.uTransparent then one (.transparent (← a 1))
  else if k == ``Grammar.uTransAll then one .transAll
  else if k == ``Grammar.uOpen then
    let o ← occOf stx
    one (.openU o (← a 1))
  else if k == ``Grammar.uImport then one (.importU (identStr stx[1]))
  else if k == ``Grammar.uRecord then
    one (.module true (identStr stx[1]) (← convTels stx[2]) (← convUnits stx[4]))
  else if k == ``Grammar.uModInst then one (.modInst (identStr stx[1]) (← a 3))
  else if k == ``Grammar.uModule then
    let x := identStr stx[1]
    let tel ← convTels stx[2]
    if tel.any (fun t => match t with | .varsH .. => true | _ => false) then
      throw ("module " ++ x ++ ": a module has no hidden parameters; write ( .. ) instead of { .. }")
    let pre ← stx[3].getArgs.toList.mapM fun h => do
      let o ← occOf h
      if kindIs h ``Grammar.headDef then
        pure [RUnit.defn o (identStr h[1]) [] (← convE h[3]) (some (.mk (← convE h[5]) []))]
      else
        let xs := h[1].getArgs.toList.map identStr
        let ty ← convE h[3]
        match ty with
        | .var "Level" => pure [RUnit.level xs]
        | _ => pure (xs.zipIdx.map fun (y, j) => RUnit.defn (o - j) y [] ty none)
    let us ← convUnits stx[5]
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
  | .ok stx => (convUnits stx[0]).run em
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
