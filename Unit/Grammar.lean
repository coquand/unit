module

public import Lean

/-!
# The grammar of seg

Unit/Grammar.lean -- the concrete syntax of seg as Lean parser categories.

The input is the rendering of Unit/Lexer.lean: identifiers are «x», the
keywords ⟪kw⟫.  Precedences follow the recursive descent parser of
SegParse.hs:

  0   expr     \ bs -> e,  <xs> e,  [xs] e,  [cs] e,  (tel) -> B,  (tel) * B,
               A -> B,  A * B
  10  exprJ    a \/ b
  20  expr1    application,  e @l,  e {a}
  30  expr2    postfix  .1 .2 .l + [args]
  max expr3    atoms

## Main definitions

* `seg_expr`: expressions (terms, types and levels), with the precedences above.
* `seg_cs`, `seg_tel`, `seg_arg`: constraints, telescope groups, instance arguments.
* `seg_branch`, `seg_body`, `seg_step`, `seg_label`, `seg_headitem`: the pieces of
  splits, bodies, `calc` chains, data declarations and module heads.
* `seg_unit`: declarations, commands and directives; `seg_prog`: whole programs.
-/

@[expose] public section

namespace Unit.Grammar

/-- expressions of seg: terms, types and levels. -/
declare_syntax_cat seg_expr
/-- level constraints  `l < m`,  `l <= m`,  `l = m`. -/
declare_syntax_cat seg_cs
/-- telescope groups:  `(x y : A)`,  `{x y : A}`,  `(a < b, b <= c)`. -/
declare_syntax_cat seg_tel
/-- binders of an abstraction:  `x`  or  `(x y : A)`. -/
declare_syntax_cat seg_lbind
/-- arguments of an instance  `M[..]`:  positional or named  `x := e`. -/
declare_syntax_cat seg_arg
/-- branches of a `split`:  `c xs | rs -> body`. -/
declare_syntax_cat seg_branch
/-- bodies of definitions and branches: an expression with an optional where block. -/
declare_syntax_cat seg_body
/-- steps  `=< p > b`  of an equational `calc` chain. -/
declare_syntax_cat seg_step
/-- labels (constructors) of a data declaration. -/
declare_syntax_cat seg_label
/-- items after the telescope of a module head:  `(y : B = e)`  and  `(x : A)`. -/
declare_syntax_cat seg_headitem
/-- units: declarations, commands and directives. -/
declare_syntax_cat seg_unit
/-- whole programs: units separated by semicolons. -/
declare_syntax_cat seg_prog

-- constraints
/-- a strict level constraint  `l < m`. -/
syntax (name := csLt) seg_expr:10 " < " seg_expr:10 : seg_cs
/-- a level constraint  `l <= m`. -/
syntax (name := csLe) seg_expr:10 " <= " seg_expr:10 : seg_cs
/-- a level equation  `l = m`. -/
syntax (name := csEq) seg_expr:10 " = " seg_expr:10 : seg_cs

-- telescope groups (backtracking, as in SegParse)
/-- a telescope group of variables  `(x y : A)`. -/
syntax (name := telVars) atomic("(" ident+ " : " seg_expr ")") : seg_tel
/-- a telescope group of constraints  `(a < b, b <= c)`. -/
syntax (name := telCs) atomic("(" sepBy1(seg_cs, ", ") ")") : seg_tel
/-- a telescope group of hidden variables  `{x y : A}`. -/
syntax (name := telHid) atomic("{" ident+ " : " seg_expr "}") : seg_tel

-- binders of an abstraction
/-- a binder without its type (the filling pass writes it)  `x`. -/
syntax (name := lbVar) ident : seg_lbind
/-- binders with their type  `(x y : A)`. -/
syntax (name := lbTyped) "(" ident+ " : " seg_expr ")" : seg_lbind

-- expressions
/-- an abstraction  `\ x (y z : A) -> e`. -/
syntax:0 (name := eLam) "⟪λ⟫" seg_lbind+ " -> " seg_expr:0 : seg_expr
/-- a level lambda  `<a b> e`. -/
syntax:0 (name := eLLam) "<" ident+ ">" seg_expr:0 : seg_expr
/-- a level product  `[a b] A`. -/
syntax:0 (name := eLPi) "[" ident+ "]" seg_expr:0 : seg_expr
/-- a constrained type  `[a < b, b <= c] A`. -/
syntax:0 (name := eCPi) "[" sepBy1(seg_cs, ", ") "]" seg_expr:0 : seg_expr
/-- a dependent function type  `(x : A) (y : B) -> C`. -/
syntax:0 (name := ePi) seg_tel+ " -> " seg_expr:0 : seg_expr
/-- a dependent pair type  `(x : A) * B`. -/
syntax:0 (name := eSig) seg_tel+ " * " seg_expr:0 : seg_expr
/-- a non-dependent function type  `A -> B`. -/
syntax:0 (name := eArr) seg_expr:10 " -> " seg_expr:0 : seg_expr
/-- a non-dependent pair type  `A * B`. -/
syntax:0 (name := eTimes) seg_expr:10 " * " seg_expr:0 : seg_expr
/-- the maximum of two levels  `l \/ m`. -/
syntax:10 (name := eMax) seg_expr:10 " \\/ " seg_expr:20 : seg_expr
/-- an application  `f a`. -/
syntax:20 (name := eApp) seg_expr:20 seg_expr:30 : seg_expr
/-- a level application  `e @l`. -/
syntax:20 (name := eLApp) seg_expr:20 " @ " seg_expr:30 : seg_expr
/-- an explicitly given hidden argument  `e {a}`. -/
syntax:20 (name := eHid) seg_expr:20 " { " seg_expr " } " : seg_expr
/-- the first projection  `e.1`. -/
syntax:30 (name := eFst) seg_expr:30 "⟪.1⟫" : seg_expr
/-- the second projection  `e.2`. -/
syntax:30 (name := eSnd) seg_expr:30 "⟪.2⟫" : seg_expr
/-- a projection by label, or a member access,  `e.l`. -/
syntax:30 (name := eDot) seg_expr:30 "⟪.⟫" ident : seg_expr
/-- the successor of a level  `l+`. -/
syntax:30 (name := eSuc) seg_expr:30 " + " : seg_expr
/-- a named argument  `x := e`  of an instance. -/
syntax (name := argNamed) ident " := " seg_expr : seg_arg
/-- a positional argument of an instance. -/
syntax (name := argPos) seg_expr : seg_arg
/-- an instance of a module or record  `M[a, x := b]`. -/
syntax:30 (name := eInst) seg_expr:30 " [ " sepBy(seg_arg, ", ") " ] " : seg_expr
/-- a universe  `U l`. -/
syntax:max (name := eU) "⟪U⟫" seg_expr:30 : seg_expr
/-- an identity type  `Id A a b`. -/
syntax:max (name := eId) "⟪Id⟫" seg_expr:30 seg_expr:30 seg_expr:30 : seg_expr
/-- reflexivity  `refl a`. -/
syntax:max (name := eRefl) "⟪refl⟫" seg_expr:30 : seg_expr
/-- an element  `new R[args]`  of a record. -/
syntax:max (name := eNew) "⟪new⟫" seg_expr:30 : seg_expr
/-- the eliminator of identity types  `idJ A a C d b p`. -/
syntax:max (name := eIdJ) "⟪idJ⟫" seg_expr:30 seg_expr:30 seg_expr:30 seg_expr:30 seg_expr:30
  seg_expr:30 : seg_expr
/-- a step  `=< p > b`  of an equational chain: the proof `p` and the next point `b`. -/
syntax (name := calcStep) " = " " < " seg_expr " > " seg_expr : seg_step
/-- an equational chain  `calc A { a0 =< p1 > a1 =< p2 > a2 .. }`. -/
syntax:max (name := eCalc) "⟪calc⟫" seg_expr:30 " { " seg_expr seg_step+ " } " : seg_expr
/-- a local definition block  `let { units } in e`. -/
syntax:max (name := eLet) "⟪let⟫" " { " sepBy(seg_unit, " ; ", " ; ", allowTrailingSep) " } " "⟪in⟫"
  seg_expr : seg_expr
/-- a branch  `c xs | rs -> body`  of a split: the constructor `c`, its pattern variables
`xs` and the names `rs` of the recursive results. -/
syntax (name := branch) ident ident* (" | " ident+)? " -> " seg_body : seg_branch
/-- a definition by cases  `split { branches }`. -/
syntax:max (name := eSplit) "⟪split⟫" " { " sepBy(seg_branch, " ; ", " ; ", allowTrailingSep) " } " :
  seg_expr
/-- a parenthesised expression, or a tuple  `(a, b, ..)`. -/
syntax:max (name := eParen) "(" sepBy1(seg_expr, ", ") ")" : seg_expr
/-- a variable or other name. -/
syntax:max (name := eVar) ident : seg_expr

-- a body: an expression and its where block
/-- a body: an expression and its optional block  `where { units }`. -/
syntax (name := body) seg_expr ("⟪where⟫" " { " sepBy(seg_unit, " ; ", " ; ", allowTrailingSep) " } ")? :
  seg_body

-- labels of a data type
/-- a label  `c (tel) : A`  of a data type, the type optional. -/
syntax (name := label) ident seg_tel* (" : " seg_expr)? : seg_label

-- the items after the telescope of a module head:  (y : B = e)  then  (x : A)
/-- a defined head item  `(y : B = e)`. -/
syntax (name := headDef) atomic("(" ident " : " seg_expr " = " seg_expr ")") : seg_headitem
/-- a parameter head item  `(x y : A)`. -/
syntax (name := headPar) "(" ident+ " : " seg_expr ")" : seg_headitem

-- units
/-- the directive  `#normal e`:  print the normal form of `e`. -/
syntax (name := uNormal) "⟪#⟫" "⟪normal⟫" seg_expr : seg_unit
/-- the directive  `#type e`:  print the type of `e`. -/
syntax (name := uType) "⟪#⟫" "⟪type⟫" seg_expr : seg_unit
/-- the directive  `#conv a = b`:  check that `a` and `b` are convertible. -/
syntax (name := uConv) "⟪#⟫" "⟪conv⟫" seg_expr " = " seg_expr : seg_unit
/-- the directive  `#fails { units }`:  check that the units fail to check. -/
syntax (name := uFails) "⟪#⟫" "⟪fails⟫" " { " sepBy(seg_unit, " ; ", " ; ", allowTrailingSep) " } " :
  seg_unit
/-- a declaration of level variables  `level a b`. -/
syntax (name := uLevel) "⟪level⟫" ident+ : seg_unit
/-- a declaration of level constraints  `constraint a < b, c <= d`. -/
syntax (name := uCstr) "⟪constraint⟫" sepBy1(seg_cs, ", ") : seg_unit
/-- the command  `opaque f`:  stop unfolding `f`. -/
syntax (name := uOpaque) "⟪opaque⟫" seg_expr:30 : seg_unit
/-- the command  `transparent f`:  unfold `f` again. -/
syntax (name := uTransparent) "⟪transparent⟫" seg_expr:30 : seg_unit
/-- the command  `transparent_all`:  unfold every definition again. -/
syntax (name := uTransAll) "⟪transparent_all⟫" : seg_unit
/-- the command  `open M`  (or  `open M[args]`):  short names for the members of `M`. -/
syntax (name := uOpen) "⟪open⟫" seg_expr:30 : seg_unit
/-- the command  `import F`:  the file `F.seg`, as  `module F { .. }`. -/
syntax (name := uImport) "⟪import⟫" ident : seg_unit
/-- a record declaration  `record R (tel) { units }`. -/
syntax (name := uRecord) "⟪record⟫" ident seg_tel* " { " sepBy(seg_unit, " ; ", " ; ", allowTrailingSep)
  " } " : seg_unit
/-- a module instance  `module N = M[args]`. -/
syntax (name := uModInst) "⟪module⟫" ident " = " seg_expr:30 : seg_unit
/-- a module declaration  `module M (tel) head-items { units }`. -/
syntax (name := uModule) "⟪module⟫" ident seg_tel* seg_headitem* " { "
  sepBy(seg_unit, " ; ", " ; ", allowTrailingSep) " } " : seg_unit
/-- a data declaration  `data D (tel) : U l = c1 (tel) | c2`,  the type optional. -/
syntax (name := uData) "⟪data⟫" ident seg_tel* (" : " seg_expr)? " = " sepBy(seg_label, " | ") : seg_unit
/-- a parameter  `x (tel) : A`,  or a definition  `f (tel) : A = body`. -/
syntax (name := uDef) ident seg_tel* " : " seg_expr (" = " seg_body)? : seg_unit

/-- a program: a sequence of units separated by semicolons. -/
syntax (name := prog) sepBy(seg_unit, " ; ", " ; ", allowTrailingSep) : seg_prog

end Unit.Grammar
