/-
Unit/Lexer.lean -- the lexer of SegParse.hs, and its rendering as input for
the Lean parser categories of Unit/Grammar.lean.

The tokens are exactly those of the Haskell lexer.  They are re-emitted so
that the Lean tokenizer sees each one as a single token that cannot clash
with Lean's own: identifiers as «x», keywords and the symbols Lean does not
have as ⟪kw⟫.  Line structure is preserved; each emitted token remembers
the token it came from, for occurrence numbers and error positions.
-/
namespace Unit

inductive Tok where
  | id (x : String)
  | sym (x : String)
  | proj (x : String)
  deriving BEq, Inhabited, Repr

def Tok.render : Tok → String
  | .id x => x
  | .sym x => x
  | .proj x => "." ++ x

def symbols : List String :=
  ["->", "\\/", "<=", ":=", ".1", ".2", "(", ")", "{", "}", "[", "]", ";", ",",
   ":", "=", "\\", "|", "*", "#", "@", "<", ">", "+"]

def keywords : List String :=
  ["data", "split", "where", "let", "in", "U", "Id", "refl", "idJ",
   "opaque", "transparent", "transparent_all", "module", "record", "open", "import",
   "level", "constraint", "sig", "struct", "normal", "type", "fails", "conv", "new", "calc"]

/-- Haskell's isAlpha, for the characters that occur -/
def isAlphaU (c : Char) : Bool :=
  c.isAlpha || (c.val ≥ 0xC0 && c != '×' && c != '÷' && !(c.val ≥ 0x2000 && c.val < 0x2C00)
    && !(c.val ≥ 0x3000 && c.val < 0x3040))

def isIdentC (c : Char) : Bool := isAlphaU c || c.isDigit || c == '_' || c == '\''

structure LTok where
  tok : Tok
  line : Nat
  col : Nat
  deriving Inhabited

/-- the lexer: tokens with their positions (line, column from 1) -/
partial def lexer (src : String) : Except String (Array LTok) := Id.run do
  let cs := src.toList.toArray
  let n := cs.size
  let mut i := 0
  let mut line := 1
  let mut col := 1
  let mut out : Array LTok := #[]
  let at_ := fun (j : Nat) => if j < n then cs[j]! else '\x00'
  while i < n do
    let c := cs[i]!
    if c == '\n' then
      i := i + 1; line := line + 1; col := 1
    else if c.isWhitespace then
      i := i + 1; col := col + 1
    else if c == '-' && at_ (i + 1) == '-' then
      while i < n && cs[i]! != '\n' do
        i := i + 1
    else if c == '{' && at_ (i + 1) == '-' then
      i := i + 2; col := col + 2
      let mut depth := 0
      let mut closed := false
      while i < n && !closed do
        if cs[i]! == '-' && at_ (i + 1) == '}' then
          if depth == 0 then closed := true else depth := depth - 1
          i := i + 2; col := col + 2
        else if cs[i]! == '{' && at_ (i + 1) == '-' then
          depth := depth + 1; i := i + 2; col := col + 2
        else
          if cs[i]! == '\n' then line := line + 1; col := 1 else col := col + 1
          i := i + 1
      if !closed then return .error "unterminated {- comment"
    else
      let identAt := fun (start : Nat) => Id.run do
        -- ident1: a span of identifier characters, continued over '-' followed by one
        let mut j := start
        let mut go := true
        while go do
          while j < n && isIdentC cs[j]! do j := j + 1
          if j + 1 < n && cs[j]! == '-' && isIdentC cs[j + 1]! then j := j + 1 else go := false
        return j
      if c == '.' && (isAlphaU (at_ (i + 1)) || at_ (i + 1) == '_') then
        let j := identAt (i + 1)
        let w := String.ofList (cs.extract (i + 1) j).toList
        out := out.push ⟨.proj w, line, col⟩
        col := col + (j - i); i := j
      else if isAlphaU c || c == '_' then
        let j := identAt i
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

structure Emitted where
  text : String
  /-- byte position of each emitted token -> index of its source token -/
  tokAt : Array (Nat × Nat)
  toks : Array LTok

/-- the text for the Lean parser; line structure preserved -/
def emit (toks : Array LTok) : Emitted := Id.run do
  let mut s := ""
  let mut line := 1
  let mut tokAt : Array (Nat × Nat) := #[]
  for h : k in [0:toks.size] do
    let t := toks[k]
    while line < t.line do
      s := s ++ "\n"; line := line + 1
    for piece in emitTok t.tok do
      s := s ++ " "
      tokAt := tokAt.push (s.utf8ByteSize, k)
      s := s ++ piece
  return ⟨s ++ "\n", tokAt, toks⟩

/-- the source token at or before an emitted byte position -/
def Emitted.tokenIndex (em : Emitted) (pos : Nat) : Nat := Id.run do
  -- binary search for the last entry with byte ≤ pos
  let a := em.tokAt
  if a.isEmpty then return 0
  let mut lo := 0
  let mut hi := a.size
  while lo + 1 < hi do
    let mid := (lo + hi) / 2
    if a[mid]!.1 ≤ pos then lo := mid else hi := mid
  return a[lo]!.2

/-- tokens remaining from the token at an emitted position: the
occurrence number of SegParse -/
def Emitted.occ (em : Emitted) (pos : Nat) : Nat :=
  em.toks.size - em.tokenIndex pos

end Unit
