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

public section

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

private def paren (b : Bool) (t : String) : String := if b then "(" ++ t ++ ")" else t

mutual
/-- print an expression in precedence context `d` with depth budget `n`; when the budget
is exhausted it prints `..`. -/
partial def pr (d : Nat) (n : Nat) (e : Exp) : String :=
  if n == 0 then ".." else prGo d n e

/-- print an expression whose depth budget is not exhausted (the cases of `pr`). -/
partial def prGo (d : Nat) (n : Nat) (e : Exp) : String :=
  match e with
  | .U l => "U " ++ plv true l
  | .var x => shortName x
  | .sum t .. => shortId t
  | .split t .. => shortId t
  | .app a b => paren (d > 10) (pr 10 n a ++ " " ++ pr 11 (n - 1) b)
  | .lapp a l => paren (d > 10) (pr 10 n a ++ " @" ++ plv true l)
  | .lam x b => paren (d > 0) ("\\ " ++ binderName x ++ " -> " ++ pr 0 (n - 1) b)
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
  | .idT a x y => paren (d > 10) ("Id " ++ " ".intercalate ([a, x, y].map (pr 11 (n - 1))))
  | .refl a => paren (d > 10) ("refl " ++ pr 11 (n - 1) a)
  | .idJ a x c e y q => paren (d > 10) ("idJ " ++ " ".intercalate ([a, x, c, e, y, q].map (pr 11 (n - 1))))
  | .letE _ b => paren (d > 0) ("let {..} in " ++ pr 0 (n - 1) b)
  | .acc m x => match pm m with
    | "" => x
    | p => p ++ "." ++ x
  | .segT m [] => pm m
  | .segT m fs => pm m ++ "[" ++ commaSep (fs.map fun (x, a) => x ++ " := " ++ parg a) ++ "]"
  | .new m => paren (d > 10) ("new " ++ pm m)
  | .hole => "_"
  | .unfilled => "_"
  | .projU a l => paren (d > 11) (pr 11 (n - 1) a ++ "." ++ l)
  | .mem _ _ l a => paren (d > 11) (pr 11 (n - 1) a ++ "." ++ l)

/-- print a module expression; the names of anonymous opens print as nothing. -/
partial def pm (m : MExp) : String :=
  match m with
  | .var x =>
    let y := String.ofList ((x.toList.reverse.takeWhile (fun c => c != '.' && c != '/')).reverse)
    if y.startsWith "open#" then "" else shortName x
  | .sub m x => pm m ++ "." ++ x
  | .app m as => pm m ++ "[" ++ commaSep (as.map parg) ++ "]"

/-- print an instance argument, a term (with a small depth budget) or a level. -/
partial def parg (a : Arg) : String :=
  match a with
  | .tm e => pr 0 3 e
  | .lv l => plv false l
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
