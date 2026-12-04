module

public import Unit.Units
public import UnitProof.Replay.Program

/-!
# Translating checked programs to the kernel

UnitProof/Bridge/Translate.lean -- the translation of the units of a program
(after the checker has filled their holes) to declarations of the kernel.
Names become de Bruijn indices; each declaration, level variable and
constraint takes one slot.

The translation is partial: it returns `none` on what it does not express.
That only makes the verified pipeline reject more programs; it never makes it
accept one whose translation is not valid in the kernel. This first version
covers parameters, definitions that refer only to earlier declarations,
level variables and constraints, over universes, products, sums, identity
types, level and constraint products, and local definitions. Locks and
directives take no slot and are skipped. Data types, splits, modules,
instances and records are not translated yet.

## Main definitions

* `Unit.Bridge.Scope`: the names of the slots, innermost first.
* `Unit.Bridge.trExp`: the translation of an expression.
* `Unit.Bridge.trUnits`: the translation of a list of units.
-/

@[expose] public section

namespace Unit.Bridge

open Unit.Kernel

/-- The names of the slots of a context, innermost first. A declaration is
found by its name or by its id; a binder by its name; a constraint has no
name. -/
abbrev Scope := List (String × String)

/-- the slot of a name -/
def Scope.find? (sc : Scope) (x : String) : Option Nat :=
  sc.findIdx? fun (a, b) => a == x || b == x

/-- a binder named `x` -/
def Scope.bind (sc : Scope) (x : String) : Scope := (x, x) :: sc

/-- an anonymous slot, for a constraint -/
def Scope.anon (sc : Scope) : Scope := ("", "") :: sc

/-- `n` anonymous slots -/
def Scope.anonN (sc : Scope) : Nat → Scope
  | 0 => sc
  | n + 1 => (sc.anonN n).anon

/-- the translation of a level -/
def trLv (sc : Scope) : Lv → Option Kernel.Lvl
  | .var x => (sc.find? x).map .var
  | .zero => some .zero
  | .suc l => (trLv sc l).map .suc
  | .max a b => do pure (.max (← trLv sc a) (← trLv sc b))

/-- the translation of the relation of a constraint -/
def trRel : Rel → CRel
  | .le => .le
  | .lt => .lt
  | .eq => .eq

/-- the translation of a constraint -/
def trCs (sc : Scope) (c : Cs) : Option Kernel.Cstr := do
  pure ⟨← trLv sc c.l, trRel c.rel, ← trLv sc c.m⟩

/-- the constraint products over the constraints `cs`, one slot each, of the
translated body `A` -/
def wrapCpi (sc : Scope) : List Cs → Tm → Option Tm
  | [], A => some A
  | c :: cs, A => do pure (.cpi (← trCs sc c) (← wrapCpi sc.anon cs A))

/-- The translation of an expression, nested at most `d` deep (a bound
that is never reached in practice; past it the translation fails). It
recurses on `d`, so it is a total function whose results can be reasoned
about. -/
def trExpD : Nat → Scope → Exp → Option Tm
  | 0, _, _ => none
  | d + 1, sc, e =>
  let trExp := trExpD d
  match e with
    | .U l => (trLv sc l).map .U
    | .var x => (sc.find? x).map (.ref · [])
    | .app a b => do pure (.app (← trExp sc a) (← trExp sc b))
    | .lam x b => (trExp (sc.bind x) b).map .lam
    | .pi x a b => do pure (.pi (← trExp sc a) (← trExp (sc.bind x) b))
    | .sig x a b => do pure (.sig (← trExp sc a) (← trExp (sc.bind x) b))
    | .pair a b => do pure (.pair (← trExp sc a) (← trExp sc b))
    | .fst a => (trExp sc a).map .fst
    | .snd a => (trExp sc a).map .snd
    | .idT a x y => do pure (.id (← trExp sc a) (← trExp sc x) (← trExp sc y))
    | .refl a => (trExp sc a).map .refl
    | .idJ a x c d y p => do
      pure (.J (← trExp sc a) (← trExp sc x) (← trExp sc c) (← trExp sc d) (← trExp sc y) (← trExp sc p))
    | .lpi x a => (trExp (sc.bind x) a).map .lpi
    | .llam x a => (trExp (sc.bind x) a).map .llam
    | .lapp a l => do pure (.lapp (← trExp sc a) (← trLv sc l))
    | .cpi cs a => do wrapCpi sc cs (← trExp (sc.anonN cs.length) a)
    | .letE (.mk us _) b =>
      match us.toList with
      | [.defn _ x a t] => do pure (.letE (← trExp sc a) (← trExp sc t) (← trExp (sc.bind x) b))
      | _ => none
    | _ => none

/-- the depth bound of the translation -/
def trDepth : Nat := 100000

/-- the translation of an expression -/
def trExp (sc : Scope) (e : Exp) : Option Tm := trExpD trDepth sc e

/-- The translation of a list of units, after the scope `sc`: the kernel
entries in declaration order, and the scope after them. -/
def trUnits (sc : Scope) : List Decl → Option (Segment × Scope)
  | [] => some ([], sc)
  | .par i x a :: us => do
    let A ← trExp sc a
    let (s, sc') ← trUnits ((i, x) :: sc) us
    pure (.hyp A :: s, sc')
  | .defn i x a b :: us => do
    let A ← trExp sc a
    let t ← trExp sc b
    let (s, sc') ← trUnits ((i, x) :: sc) us
    pure (.defn A t :: s, sc')
  | .lvl x :: us => do
    let (s, sc') ← trUnits (sc.bind x) us
    pure (.lvl :: s, sc')
  | .cstr cs :: us => trCstrs sc cs us
  | .lock _ :: us => trUnits sc us
  | .dir _ :: us => trUnits sc us
  | _ => none
where
  /-- the constraints of one unit, one slot each, then the rest -/
  trCstrs (sc : Scope) : List Cs → List Decl → Option (Segment × Scope)
    | [], us => trUnits sc us
    | c :: cs, us => do
      let k ← trCs sc c
      let (s, sc') ← trCstrs sc.anon cs us
      pure (.cstr k :: s, sc')

/-- the translation of a whole program -/
def trProgram (us : List Decl) : Option Segment := (trUnits [] us).map (·.1)

end Unit.Bridge
