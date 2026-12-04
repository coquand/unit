module

/-!
# The lexer

Unit/Lexer.lean -- the lexer of SegParse.hs, and its rendering as input for
the Lean parser categories of Unit/Grammar.lean.

The tokens are exactly those of the Haskell lexer.  They are re-emitted so
that the Lean tokenizer sees each one as a single token that cannot clash
with Lean's own: identifiers as «x», keywords and the symbols Lean does not
have as ⟪kw⟫.  Line structure is preserved; each emitted token remembers
the token it came from, for occurrence numbers and error positions.

## Main definitions

* `Tok`, `LTok`: the tokens of the Haskell lexer, with their positions.
* `lexer`: the source text to tokens; nested `{- -}` and `--` comments are skipped.
* `emitTok`, `emit`: the rendering of the tokens as text for the Lean parser,
  recorded in an `Emitted` with the byte position of each emitted token.
* `Emitted.tokenIndex`, `Emitted.occ`: from an emitted position back to the
  source token and to SegParse's occurrence number.
-/

@[expose] public section

namespace Unit

/-- a token of the Haskell lexer -/
inductive Tok where
  /-- an identifier or a keyword -/
  | id (x : String)
  /-- a symbol, one of `symbols` -/
  | sym (x : String)
  /-- a projection `.x` by a name -/
  | proj (x : String)
  deriving BEq, Inhabited, Repr

/-- the source text of a token -/
def Tok.render : Tok → String
  | .id x => x
  | .sym x => x
  | .proj x => "." ++ x

/-- the symbols, longest first where one is a prefix of another (the lexer takes the first that matches) -/
def symbols : List String :=
  ["->", "\\/", "<=", ":=", ".1", ".2", "(", ")", "{", "}", "[", "]", ";", ",",
   ":", "=", "\\", "|", "*", "#", "@", "<", ">", "+"]

/-- the keywords, emitted as ⟪kw⟫ so that they cannot be read as identifiers -/
def keywords : List String :=
  ["data", "split", "where", "let", "in", "U", "Id", "refl", "idJ",
   "opaque", "transparent", "transparent_all", "module", "record", "open", "import",
   "level", "constraint", "sig", "struct", "normal", "type", "fails", "conv", "new", "calc"]

/-- Haskell's isAlpha, for the characters that occur -/
def isAlphaU (c : Char) : Bool :=
  c.isAlpha || (c.val ≥ 0xC0 && c != '×' && c != '÷' && !(c.val ≥ 0x2000 && c.val < 0x2C00)
    && !(c.val ≥ 0x3000 && c.val < 0x3040))

/-- the characters of an identifier: letters, digits, `_` and `'` -/
def isIdentC (c : Char) : Bool := isAlphaU c || c.isDigit || c == '_' || c == '\''

/-- a token with its source position -/
structure LTok where
  /-- the token -/
  tok : Tok
  /-- its line, from 1 -/
  line : Nat
  /-- its column, from 1 -/
  col : Nat
  deriving Inhabited

/-- the end of the line from position i: the first newline at or after i, or the end -/
def lineEnd (cs : Array Char) (i : Nat) : Nat :=
  if h : i < cs.size then
    if cs[i] != '\n' then lineEnd cs (i + 1) else i
  else i
termination_by cs.size - i

/-- the end of an identifier from position j: a span of identifier characters,
continued over a `-` followed by one -/
def identEnd (cs : Array Char) (j : Nat) : Nat :=
  if h : j < cs.size then
    if isIdentC cs[j] then identEnd cs (j + 1)
    else if h' : j + 1 < cs.size then
      if cs[j] == '-' && isIdentC cs[j + 1] then identEnd cs (j + 1) else j
    else j
  else j
termination_by cs.size - j

/-- skip the rest of a `{- -}` comment from position i, at nesting `depth` below the
outermost one, tracking the line and column: the position, line and column after its
closing `-}`, or `none` when it is unterminated -/
def skipBlock (cs : Array Char) (i depth line col : Nat) : Option (Nat × Nat × Nat) :=
  if h : i < cs.size then
    let next := if i + 1 < cs.size then cs[i + 1]! else '\x00'
    if cs[i] == '-' && next == '}' then
      if depth == 0 then some (i + 2, line, col + 2)
      else skipBlock cs (i + 2) (depth - 1) line (col + 2)
    else if cs[i] == '{' && next == '-' then
      skipBlock cs (i + 2) (depth + 1) line (col + 2)
    else if cs[i] == '\n' then skipBlock cs (i + 1) depth (line + 1) 1
    else skipBlock cs (i + 1) depth line (col + 1)
  else none
termination_by cs.size - i

/-- the lexer: tokens with their positions (line, column from 1) -/
def lexer (src : String) : Except String (Array LTok) := Id.run do
  let cs := src.toList.toArray
  let n := cs.size
  let mut i := 0
  let mut line := 1
  let mut col := 1
  let mut out : Array LTok := #[]
  let at_ := fun (j : Nat) => if j < n then cs[j]! else '\x00'
  -- every step consumes at least one character, so n steps suffice
  for _ in [0:n] do
    if n ≤ i then break
    let c := cs[i]!
    if c == '\n' then
      i := i + 1; line := line + 1; col := 1
    else if c.isWhitespace then
      i := i + 1; col := col + 1
    else if c == '-' && at_ (i + 1) == '-' then
      i := lineEnd cs i
    else if c == '{' && at_ (i + 1) == '-' then
      match skipBlock cs (i + 2) 0 line (col + 2) with
      | some (i', line', col') => i := i'; line := line'; col := col'
      | none => return .error "unterminated {- comment"
    else
      if c == '.' && (isAlphaU (at_ (i + 1)) || at_ (i + 1) == '_') then
        let j := identEnd cs (i + 1)
        let w := String.ofList (cs.extract (i + 1) j).toList
        out := out.push ⟨.proj w, line, col⟩
        col := col + (j - i); i := j
      else if isAlphaU c || c == '_' then
        let j := identEnd cs i
        let w := String.ofList (cs.extract i j).toList
        out := out.push ⟨.id w, line, col⟩
        col := col + (j - i); i := j
      else
        let rest := fun (k : Nat) => String.ofList (cs.extract i (i + k)).toList
        match symbols.find? (fun sy => rest sy.length == sy) with
        | some sy =>
          out := out.push ⟨.sym sy, line, col⟩
          col := col + sy.length; i := i + sy.length
        | none => return .error ("unexpected character " ++ toString (repr c)
            ++ s!" at line {line}, column {col}")
  return .ok out

/-- the rendering of one token for the Lean parser -/
def emitTok : Tok → List String
  | .id x => if keywords.contains x then ["⟪" ++ x ++ "⟫"] else ["«" ++ x ++ "»"]
  | .proj x => ["⟪.⟫", "«" ++ x ++ "»"]
  | .sym "\\" => ["⟪λ⟫"]
  | .sym ".1" => ["⟪.1⟫"]
  | .sym ".2" => ["⟪.2⟫"]
  | .sym "#" => ["⟪#⟫"]
  | .sym s => [s]

/-- the text for the Lean parser, with the map back to the source tokens -/
structure Emitted where
  /-- the emitted text -/
  text : String
  /-- byte position of each emitted token -> index of its source token -/
  tokAt : Array (Nat × Nat)
  /-- the source tokens -/
  toks : Array LTok

/-- the text for the Lean parser; line structure preserved -/
def emit (toks : Array LTok) : Emitted := Id.run do
  let mut s := ""
  let mut line := 1
  let mut tokAt : Array (Nat × Nat) := #[]
  for h : k in [0:toks.size] do
    let t := toks[k]
    for _ in [line:t.line] do
      s := s ++ "\n"
    line := max line t.line
    for piece in emitTok t.tok do
      s := s ++ " "
      tokAt := tokAt.push (s.utf8ByteSize, k)
      s := s ++ piece
  return ⟨s ++ "\n", tokAt, toks⟩

/-- binary search between lo and hi (lo < hi): the last index from lo whose byte
position is at most pos, assuming the byte positions increase and that of lo is at
most pos (or lo = 0) -/
def lastAtMost (a : Array (Nat × Nat)) (pos lo hi : Nat) : Nat :=
  if lo + 1 < hi then
    let mid := (lo + hi) / 2
    if a[mid]!.1 ≤ pos then lastAtMost a pos mid hi else lastAtMost a pos lo mid
  else lo
termination_by hi - lo

/-- the source token at or before an emitted byte position -/
def Emitted.tokenIndex (em : Emitted) (pos : Nat) : Nat := Id.run do
  -- binary search for the last entry with byte ≤ pos
  let a := em.tokAt
  if a.isEmpty then return 0
  return a[lastAtMost a pos 0 a.size]!.2

/-- tokens remaining from the token at an emitted position: the
occurrence number of SegParse -/
def Emitted.occ (em : Emitted) (pos : Nat) : Nat :=
  em.toks.size - em.tokenIndex pos

end Unit
