/-
Unit/Pretty.lean -- printing of core terms (port of section 7 of Seg.hs).
-/
import Unit.Syntax

namespace Unit

def plv (atomic : Bool) : Lv → String
  | .var x => x
  | .zero => "0"
  | .suc m => plv true m ++ "+"
  | .max a b =>
    let t := plv false a ++ " \\/ " ++ plv false b
    if atomic then "(" ++ t ++ ")" else t

def Rel.toStr : Rel → String
  | .eq => " = "
  | .le => " <= "
  | .lt => " < "

def prettyCs (c : Cs) : String := plv false c.l ++ c.rel.toStr ++ plv false c.m

def commaSep (xs : List String) : String := ", ".intercalate xs

private def paren (b : Bool) (t : String) : String := if b then "(" ++ t ++ ")" else t

mutual
partial def pr (d : Nat) (n : Nat) (e : Exp) : String :=
  if n == 0 then ".." else prGo d n e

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

partial def pm (m : MExp) : String :=
  match m with
  | .var x =>
    let y := String.ofList ((x.toList.reverse.takeWhile (fun c => c != '.' && c != '/')).reverse)
    if y.startsWith "open#" then "" else shortName x
  | .sub m x => pm m ++ "." ++ x
  | .app m as => pm m ++ "[" ++ commaSep (as.map parg) ++ "]"

partial def parg (a : Arg) : String :=
  match a with
  | .tm e => pr 0 3 e
  | .lv l => plv false l
end

def prettyAt (lim : Nat) (e : Exp) : String := pr 0 lim e

def pretty (e : Exp) : String := prettyAt 8 e

def showM : MExp → String
  | .var x => shortName x
  | .sub n x => showM n ++ "." ++ x
  | .app n _ => showM n ++ "[..]"

end Unit
