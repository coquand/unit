/-
Unit/Grammar.lean -- the concrete syntax of seg as Lean parser categories.

The input is the rendering of Unit/Lexer.lean: identifiers are «x», the
keywords ⟪kw⟫.  Precedences follow the recursive descent parser of
SegParse.hs:

  0   expr     \ xs -> e,  <xs> e,  [xs] e,  [cs] e,  (tel) -> B,  (tel) * B,
               A -> B,  A * B
  10  exprJ    a \/ b
  20  expr1    application,  e @l,  e {a}
  30  expr2    postfix  .1 .2 .l + [args]
  max expr3    atoms
-/
import Lean

namespace Unit.Grammar

declare_syntax_cat seg_expr
declare_syntax_cat seg_cs
declare_syntax_cat seg_tel
declare_syntax_cat seg_arg
declare_syntax_cat seg_branch
declare_syntax_cat seg_body
declare_syntax_cat seg_step
declare_syntax_cat seg_label
declare_syntax_cat seg_headitem
declare_syntax_cat seg_unit
declare_syntax_cat seg_prog

-- constraints
syntax (name := csLt) seg_expr:10 " < " seg_expr:10 : seg_cs
syntax (name := csLe) seg_expr:10 " <= " seg_expr:10 : seg_cs
syntax (name := csEq) seg_expr:10 " = " seg_expr:10 : seg_cs

-- telescope groups (backtracking, as in SegParse)
syntax (name := telVars) atomic("(" ident+ " : " seg_expr ")") : seg_tel
syntax (name := telCs) atomic("(" sepBy1(seg_cs, ", ") ")") : seg_tel
syntax (name := telHid) atomic("{" ident+ " : " seg_expr "}") : seg_tel

-- expressions
syntax:0 (name := eLam) "⟪λ⟫" ident+ " -> " seg_expr:0 : seg_expr
syntax:0 (name := eLLam) "<" ident+ ">" seg_expr:0 : seg_expr
syntax:0 (name := eLPi) "[" ident+ "]" seg_expr:0 : seg_expr
syntax:0 (name := eCPi) "[" sepBy1(seg_cs, ", ") "]" seg_expr:0 : seg_expr
syntax:0 (name := ePi) seg_tel+ " -> " seg_expr:0 : seg_expr
syntax:0 (name := eSig) seg_tel+ " * " seg_expr:0 : seg_expr
syntax:0 (name := eArr) seg_expr:10 " -> " seg_expr:0 : seg_expr
syntax:0 (name := eTimes) seg_expr:10 " * " seg_expr:0 : seg_expr
syntax:10 (name := eMax) seg_expr:10 " \\/ " seg_expr:20 : seg_expr
syntax:20 (name := eApp) seg_expr:20 seg_expr:30 : seg_expr
syntax:20 (name := eLApp) seg_expr:20 " @ " seg_expr:30 : seg_expr
syntax:20 (name := eHid) seg_expr:20 " { " seg_expr " } " : seg_expr
syntax:30 (name := eFst) seg_expr:30 "⟪.1⟫" : seg_expr
syntax:30 (name := eSnd) seg_expr:30 "⟪.2⟫" : seg_expr
syntax:30 (name := eDot) seg_expr:30 "⟪.⟫" ident : seg_expr
syntax:30 (name := eSuc) seg_expr:30 " + " : seg_expr
syntax (name := argNamed) ident " := " seg_expr : seg_arg
syntax (name := argPos) seg_expr : seg_arg
syntax:30 (name := eInst) seg_expr:30 " [ " sepBy(seg_arg, ", ") " ] " : seg_expr
syntax:max (name := eU) "⟪U⟫" seg_expr:30 : seg_expr
syntax:max (name := eId) "⟪Id⟫" seg_expr:30 seg_expr:30 seg_expr:30 : seg_expr
syntax:max (name := eRefl) "⟪refl⟫" seg_expr:30 : seg_expr
syntax:max (name := eNew) "⟪new⟫" seg_expr:30 : seg_expr
syntax:max (name := eIdJ) "⟪idJ⟫" seg_expr:30 seg_expr:30 seg_expr:30 seg_expr:30 seg_expr:30
  seg_expr:30 : seg_expr
syntax (name := calcStep) " = " " < " seg_expr " > " seg_expr : seg_step
syntax:max (name := eCalc) "⟪calc⟫" seg_expr:30 " { " seg_expr seg_step+ " } " : seg_expr
syntax:max (name := eLet) "⟪let⟫" " { " sepBy(seg_unit, " ; ", " ; ", allowTrailingSep) " } " "⟪in⟫"
  seg_expr : seg_expr
syntax (name := branch) ident ident* (" | " ident+)? " -> " seg_body : seg_branch
syntax:max (name := eSplit) "⟪split⟫" " { " sepBy(seg_branch, " ; ", " ; ", allowTrailingSep) " } " :
  seg_expr
syntax:max (name := eParen) "(" sepBy1(seg_expr, ", ") ")" : seg_expr
syntax:max (name := eVar) ident : seg_expr

-- a body: an expression and its where block
syntax (name := body) seg_expr ("⟪where⟫" " { " sepBy(seg_unit, " ; ", " ; ", allowTrailingSep) " } ")? :
  seg_body

-- labels of a data type
syntax (name := label) ident seg_tel* (" : " seg_expr)? : seg_label

-- the items after the telescope of a module head:  (y : B = e)  then  (x : A)
syntax (name := headDef) atomic("(" ident " : " seg_expr " = " seg_expr ")") : seg_headitem
syntax (name := headPar) "(" ident+ " : " seg_expr ")" : seg_headitem

-- units
syntax (name := uNormal) "⟪#⟫" "⟪normal⟫" seg_expr : seg_unit
syntax (name := uType) "⟪#⟫" "⟪type⟫" seg_expr : seg_unit
syntax (name := uConv) "⟪#⟫" "⟪conv⟫" seg_expr " = " seg_expr : seg_unit
syntax (name := uFails) "⟪#⟫" "⟪fails⟫" " { " sepBy(seg_unit, " ; ", " ; ", allowTrailingSep) " } " :
  seg_unit
syntax (name := uLevel) "⟪level⟫" ident+ : seg_unit
syntax (name := uCstr) "⟪constraint⟫" sepBy1(seg_cs, ", ") : seg_unit
syntax (name := uOpaque) "⟪opaque⟫" seg_expr:30 : seg_unit
syntax (name := uTransparent) "⟪transparent⟫" seg_expr:30 : seg_unit
syntax (name := uTransAll) "⟪transparent_all⟫" : seg_unit
syntax (name := uOpen) "⟪open⟫" seg_expr:30 : seg_unit
syntax (name := uImport) "⟪import⟫" ident : seg_unit
syntax (name := uRecord) "⟪record⟫" ident seg_tel* " { " sepBy(seg_unit, " ; ", " ; ", allowTrailingSep)
  " } " : seg_unit
syntax (name := uModInst) "⟪module⟫" ident " = " seg_expr:30 : seg_unit
syntax (name := uModule) "⟪module⟫" ident seg_tel* seg_headitem* " { "
  sepBy(seg_unit, " ; ", " ; ", allowTrailingSep) " } " : seg_unit
syntax (name := uData) "⟪data⟫" ident seg_tel* (" : " seg_expr)? " = " sepBy(seg_label, " | ") : seg_unit
syntax (name := uDef) ident seg_tel* " : " seg_expr (" = " seg_body)? : seg_unit

syntax (name := prog) sepBy(seg_unit, " ; ", " ; ", allowTrailingSep) : seg_prog

end Unit.Grammar
