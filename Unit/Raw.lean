/-
Unit/Raw.lean -- the raw syntax produced by the parser, before resolution
(port of the raw syntax of SegParse.hs).
-/
import Unit.Syntax

namespace Unit

mutual
inductive R where
  | var (x : String)
  | U (l : R)
  | app (a b : R)
  | lapp (a l : R)
  | lam (xs : List String) (b : R)
  | pi (tel : List TItem) (b : R)
  | arr (a b : R)
  | sig (tel : List TItem) (b : R)
  | times (a b : R)
  | letE (us : List RUnit) (b : R)
  | tuple (es : List R)
  | fst (a : R)
  | snd (a : R)
  | dot (a : R) (l : String)
  | inst (a : R) (as : List (Option String × R))
  | new (a : R)
  | hid (a : R)
  | hole
  /-- occurrence, branches: label, pattern variables, recursive results, body -/
  | split (o : Nat) (bs : List (String × List String × List String × RBody))
  | idT (a x y : R)
  | refl (a : R)
  | idJ (a x c d y p : R)
  | suc (a : R)
  | max (a b : R)
  | lpi (xs : List String) (b : R)
  | cpi (cs : List RCs) (b : R)
  | llam (xs : List String) (b : R)

inductive RCs where
  | mk (l : R) (rel : Rel) (m : R)

inductive TItem where
  | vars (xs : List String) (a : R)
  | varsH (xs : List String) (a : R)
  | lvls (xs : List String)
  | cs (cs : List RCs)

inductive RBody where
  | mk (e : R) (us : List RUnit)

inductive RUnit where
  /-- occurrence, name, telescope, type, body -/
  | defn (o : Nat) (x : String) (tel : List TItem) (a : R) (b : Option RBody)
  | data (o : Nat) (x : String) (tel : List TItem) (ty : Option R)
      (ls : List (String × List TItem × Option R))
  | level (xs : List String)
  | cstr (cs : List RCs)
  /-- true: a record -/
  | module (isRec : Bool) (x : String) (tel : List TItem) (us : List RUnit)
  | modInst (x : String) (e : R)
  | openU (o : Nat) (e : R)
  | importU (x : String)
  | opaque (e : R)
  | transparent (e : R)
  | transAll
  | normal (e : R)
  | type (e : R)
  | conv (a b : R)
  | fails (us : List RUnit)
end

instance : Inhabited R := ⟨.hole⟩
instance : Inhabited RUnit := ⟨.transAll⟩

partial def R.show : R → String
  | .var x => x
  | .U l => "(U " ++ l.show ++ ")"
  | .app a b => "(" ++ a.show ++ " " ++ b.show ++ ")"
  | .lapp a l => "(" ++ a.show ++ " @" ++ l.show ++ ")"
  | .suc a => a.show ++ "+"
  | .max a b => "(" ++ a.show ++ " \\/ " ++ b.show ++ ")"
  | .fst a => a.show ++ ".1"
  | .snd a => a.show ++ ".2"
  | .dot a l => a.show ++ "." ++ l
  | .hole => "_"
  | _ => "<expression>"

end Unit
