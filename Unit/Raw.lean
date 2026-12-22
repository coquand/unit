module

public import Unit.Syntax

/-!
# Raw syntax

Unit/Raw.lean -- the raw syntax produced by the parser, before resolution
(port of the raw syntax of SegParse.hs).

## Main definitions

* `R`: raw expressions, with names as written.
* `RCs`, `TItem`, `RBody`: raw level constraints, telescope items and definition
  bodies with their where blocks.
* `RUnit`: raw units, including the directives and the lock commands
  (`opaque`, `transparent`, `transparent_all`), `open` and `import`.
* `R.show`: a short rendering of a raw expression for error messages.
-/

@[expose] public section

namespace Unit

mutual
/-- a raw expression, as parsed (names not yet resolved) -/
inductive R where
  /-- a name -/
  | var (x : String)
  /-- the universe `U l` -/
  | U (l : R)
  /-- application -/
  | app (a b : R)
  /-- level application `a @l` -/
  | lapp (a l : R)
  /-- abstraction `\ x (y z : A) -> b`: a binder without its type gets it
  from the filling pass -/
  | lam (xs : List (String × Option R)) (b : R)
  /-- the dependent product `(tel) -> b` -/
  | pi (tel : List TItem) (b : R)
  /-- the non-dependent function type `a -> b` -/
  | arr (a b : R)
  /-- the dependent sum `(tel) * b` -/
  | sig (tel : List TItem) (b : R)
  /-- the non-dependent product `a * b` -/
  | times (a b : R)
  /-- a let `let { units } in b` -/
  | letE (us : List RUnit) (b : R)
  /-- a tuple `(a, b, ..)` -/
  | tuple (es : List R)
  /-- the first projection `a.1` -/
  | fst (a : R)
  /-- the second projection `a.2` -/
  | snd (a : R)
  /-- a dotted access `a.l` -/
  | dot (a : R) (l : String)
  /-- a module instance `M[a, x := b]`: positional and named arguments -/
  | inst (a : R) (as : List (Option String × R))
  /-- an element `new a` of a record -/
  | new (a : R)
  /-- a hidden argument given explicitly `{a}` -/
  | hid (a : R)
  /-- a hole `_`: an argument to be inferred -/
  | hole
  /-- a split: occurrence, branches: label, pattern variables, recursive results, body -/
  | split (o : Nat) (bs : List (String × List String × List String × RBody))
  /-- the identity type `Id A x y` -/
  | idT (a x y : R)
  /-- reflexivity `refl a` -/
  | refl (a : R)
  /-- the eliminator `idJ A a C d b p` -/
  | idJ (a x c d y p : R)
  /-- the successor level `a+` -/
  | suc (a : R)
  /-- the maximum `a \/ b` of two levels -/
  | max (a b : R)
  /-- the level product `[xs] b` -/
  | lpi (xs : List String) (b : R)
  /-- the constraint product `[cs] b` -/
  | cpi (cs : List RCs) (b : R)
  /-- level abstraction `<xs> b` -/
  | llam (xs : List String) (b : R)

/-- a raw level constraint -/
inductive RCs where
  /-- the levels l and m in the relation rel -/
  | mk (l : R) (rel : Rel) (m : R)

/-- an item of a raw telescope -/
inductive TItem where
  /-- explicit variables `(xs : a)` -/
  | vars (xs : List String) (a : R)
  /-- hidden variables `{xs : a}` -/
  | varsH (xs : List String) (a : R)
  /-- level variables `(xs : Level)` -/
  | lvls (xs : List String)
  /-- level constraints `(a < b, ..)` -/
  | cs (cs : List RCs)

/-- a raw definition body: an expression and its where block -/
inductive RBody where
  /-- the expression e with the where block us -/
  | mk (e : R) (us : List RUnit)

/-- a raw unit, as parsed -/
inductive RUnit where
  /-- a definition or parameter: occurrence, name, telescope, type, optional body -/
  | defn (o : Nat) (x : String) (tel : List TItem) (a : R) (b : Option RBody)
  /-- a labelled sum `data x (tel) : ty = labels`: occurrence, name, telescope,
  optional universe, and labels with their fields and optional target -/
  | data (o : Nat) (x : String) (tel : List TItem) (ty : Option R)
      (ls : List (String × List TItem × Option R))
  /-- `level xs`: level variables -/
  | level (xs : List String)
  /-- `constraint cs`: level constraints -/
  | cstr (cs : List RCs)
  /-- `module x (tel) { us }`, or a record when isRec is true -/
  | module (isRec : Bool) (x : String) (tel : List TItem) (us : List RUnit)
  /-- an instance `module x = e` -/
  | modInst (x : String) (e : R)
  /-- `open e`: short names for the members (with its occurrence) -/
  | openU (o : Nat) (e : R)
  /-- `import x`: the file x.seg as a module -/
  | importU (x : String)
  /-- `opaque e`: lock a definition -/
  | opaque (e : R)
  /-- `transparent e`: unlock a definition -/
  | transparent (e : R)
  /-- `transparent_all`: unlock every definition -/
  | transAll
  /-- `#normal e` -/
  | normal (e : R)
  /-- `#type e` -/
  | type (e : R)
  /-- `#conv a = b` -/
  | conv (a b : R)
  /-- `#fails { units }` -/
  | fails (us : List RUnit)
end

/-- the default raw expression is a hole -/
instance : Inhabited R := ⟨.hole⟩
/-- the default raw unit is `transparent_all` -/
instance : Inhabited RUnit := ⟨.transAll⟩

/-- a short rendering of a raw expression, for error messages -/
def R.show : R → String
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
