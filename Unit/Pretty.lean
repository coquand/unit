module

public import Unit.Syntax

/-!
# Pretty printing

Unit/Pretty.lean -- printing of core terms (port of section 7 of Seg.hs).

## Main definitions

* `plv`, `prettyCs`: levels and constraints.
* `pr`, `pm`, `parg`: expressions, module expressions and instance arguments, with
  precedences and a depth budget beyond which subterms print as `..`.
* `prettyAt`, `pretty`: the entry points; `showM`: module expressions briefly.
-/

@[expose] public section

namespace Unit

/-- print a level, in parentheses if `atomic` and it is a maximum. -/
def plv (atomic : Bool) : Lv → String
  | .var x => x
  | .zero => "0"
  | .suc m => plv true m ++ "+"
  | .max a b =>
    let t := plv false a ++ " \\/ " ++ plv false b
    if atomic then "(" ++ t ++ ")" else t

/-- the concrete syntax of a level relation, with surrounding spaces. -/
def Rel.toStr : Rel → String
  | .eq => " = "
  | .le => " <= "
  | .lt => " < "

/-- print a level constraint. -/
def prettyCs (c : Cs) : String := plv false c.l ++ c.rel.toStr ++ plv false c.m

/-- join strings with commas. -/
def commaSep (xs : List String) : String := ", ".intercalate xs

/-- the termination proofs of the printer: a subterm, an element of a list of subterms
(`List.sizeOf_lt_of_mem`), or the second component of such an element is smaller -/
macro "pretty_decreasing" : tactic => `(tactic| (
  simp_wf
  first
  | (apply Prod.Lex.right; omega)
  | (apply Prod.Lex.left
     first
     | omega
     | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega)
     | (rename_i p h
        have := List.sizeOf_lt_of_mem h
        have : SizeOf.sizeOf p.2 < SizeOf.sizeOf p := by cases p; simp; omega
        omega))))

/-- parenthesise when `b` holds -/
def paren (b : Bool) (t : String) : String := if b then "(" ++ t ++ ")" else t

mutual
/-- print an expression in precedence context `d` with depth budget `n`; when the budget
is exhausted it prints `..`. -/
def pr (d : Nat) (n : Nat) (e : Exp) : String :=
  if n == 0 then ".." else prGo d n e
termination_by (SizeOf.sizeOf e, 1)

/-- print an expression whose depth budget is not exhausted (the cases of `pr`). -/
def prGo (d : Nat) (n : Nat) (e : Exp) : String :=
  match e with
  | .U l => "U " ++ plv true l
  | .var x => shortName x
  | .sum t .. => shortId t
  | .split t .. => shortId t
  | .app a b => paren (d > 10) (pr 10 n a ++ " " ++ pr 11 (n - 1) b)
  | .lapp a l => paren (d > 10) (pr 10 n a ++ " @" ++ plv true l)
  | .lam x _ b => paren (d > 0) ("\\ " ++ binderName x ++ " -> " ++ pr 0 (n - 1) b)
  | .llam x b => paren (d > 0) ("<" ++ binderName x ++ "> " ++ pr 0 (n - 1) b)
  | .lpi x b => paren (d > 1) ("[" ++ binderName x ++ "] " ++ pr 1 (n - 1) b)
  | .cpi cs b => paren (d > 1) ("[" ++ commaSep (cs.map prettyCs) ++ "] " ++ pr 1 (n - 1) b)
  | .pi x a b =>
    if x == "_" then paren (d > 1) (pr 2 (n - 1) a ++ " -> " ++ pr 1 (n - 1) b)
    else paren (d > 1) ("(" ++ binderName x ++ " : " ++ pr 0 (n - 1) a ++ ") -> " ++ pr 1 (n - 1) b)
  | .sig x a b =>
    if x == "_" then paren (d > 2) (pr 3 (n - 1) a ++ " * " ++ pr 2 (n - 1) b)
    else paren (d > 2) ("(" ++ binderName x ++ " : " ++ pr 0 (n - 1) a ++ ") * " ++ pr 2 (n - 1) b)
  | .pair a b => "(" ++ pr 0 (n - 1) a ++ ", " ++ pr 0 (n - 1) b ++ ")"
  | .fst a => paren (d > 11) (pr 11 (n - 1) a ++ ".1")
  | .snd a => paren (d > 11) (pr 11 (n - 1) a ++ ".2")
  | .proj a l => paren (d > 11) (pr 11 (n - 1) a ++ "." ++ l)
  | .con c as =>
    if as.isEmpty then c
    else paren (d > 10) (c ++ String.join (as.map fun a => " " ++ pr 11 (n - 1) a))
  | .idT a x y => paren (d > 10)
      ("Id " ++ " ".intercalate [pr 11 (n - 1) a, pr 11 (n - 1) x, pr 11 (n - 1) y])
  | .refl a => paren (d > 10) ("refl " ++ pr 11 (n - 1) a)
  | .idJ a x c e y q => paren (d > 10) ("idJ " ++ " ".intercalate
      [pr 11 (n - 1) a, pr 11 (n - 1) x, pr 11 (n - 1) c, pr 11 (n - 1) e, pr 11 (n - 1) y,
        pr 11 (n - 1) q])
  | .letE _ b => paren (d > 0) ("let {..} in " ++ pr 0 (n - 1) b)
  | .acc m x => match pm m with
    | "" => x
    | p => p ++ "." ++ x
  | .segT m [] => pm m
  | .segT m fs => pm m ++ "[" ++ commaSep (fs.map fun p => p.1 ++ " := " ++ parg p.2) ++ "]"
  | .new m => paren (d > 10) ("new " ++ pm m)
  | .hole => "_"
  | .unfilled => "_"
  | .projU a l => paren (d > 11) (pr 11 (n - 1) a ++ "." ++ l)
  | .mem _ _ l a => paren (d > 11) (pr 11 (n - 1) a ++ "." ++ l)
termination_by (SizeOf.sizeOf e, 0)
decreasing_by all_goals pretty_decreasing

/-- print a module expression; the names of anonymous opens print as nothing. -/
def pm (m : MExp) : String :=
  match m with
  | .var x =>
    let y := String.ofList ((x.toList.reverse.takeWhile (fun c => c != '.' && c != '/')).reverse)
    if y.startsWith "open#" then "" else shortName x
  | .sub m x => pm m ++ "." ++ x
  | .app m as => pm m ++ "[" ++ commaSep (as.map fun a => parg a) ++ "]"
termination_by (SizeOf.sizeOf m, 0)
decreasing_by all_goals pretty_decreasing

/-- print an instance argument, a term (with a small depth budget) or a level. -/
def parg (a : Arg) : String :=
  match a with
  | .tm e => pr 0 3 e
  | .lv l => plv false l
termination_by (SizeOf.sizeOf a, 0)
end

/-- print an expression with the depth budget `lim`. -/
def prettyAt (lim : Nat) (e : Exp) : String := pr 0 lim e

/-- print an expression briefly (depth budget 8), as in messages. -/
def pretty (e : Exp) : String := prettyAt 8 e

/-- print a module expression with its arguments elided as `[..]`. -/
def showM : MExp → String
  | .var x => shortName x
  | .sub n x => showM n ++ "." ++ x
  | .app n _ => showM n ++ "[..]"

end Unit
