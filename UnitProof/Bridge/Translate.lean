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
accept one whose translation is not valid in the kernel. It covers
parameters, definitions that refer only to earlier declarations, level
variables and constraints, over universes, products, sums, identity types,
level and constraint products and local definitions; and data types (a
definition whose body is a sum under abstractions over its parameters and
indices), their constructors and splits. Locks and directives take no slot
and are skipped (locks only make the checker unfold less). Modules,
instances and records are not translated yet.

**Constructors are positional.** The kernel names a constructor by its
position in its data type and types it in the style of Curry, so the
translation of `c` is the position of `c` in the data types in scope (which
must agree), and a split lists its branches in the order of the data type
whose constructors are exactly the names of its branches. A source term that
uses a constructor at a data type that does not declare it may translate to
a valid kernel term (the constructor at the same position of that data
type): for constructors, the translation is faithful only up to positions.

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

/-- The constructors of the data types in scope, for each data type in
order: the name of each constructor, the positions of its recursive fields
and its number of fields. The kernel refers to a constructor by its position,
and a split lists its branches in the order of the constructors. -/
abbrev DataTab := List (List (String × List Nat × Nat))

/-- the position of the constructor `c`, the same in every data type in
scope that has a constructor named `c` -/
def DataTab.conPos? (dt : DataTab) (c : String) : Option Nat :=
  match (dt.filterMap fun cs => cs.findIdx? (·.1 == c)) with
  | [] => none
  | n :: ns => if ns.all (· == n) then some n else none

/-- the constructors of the data type split on by branches for the
constructors `names`: those of the data types in scope whose constructors are
exactly these, provided they all agree -/
def DataTab.forSplit? (dt : DataTab) (names : List String) :
    Option (List (String × List Nat × Nat)) :=
  match dt.filter fun cs => cs.length == names.length && cs.all (fun c => names.contains c.1) with
  | [] => none
  | cs :: rest => if rest.all (· == cs) then some cs else none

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
def trExpD : Nat → DataTab → Scope → Exp → Option Tm
  | 0, _, _, _ => none
  | d + 1, dt, sc, e =>
  let trExp := trExpD d dt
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
    | .con c as => do
      let n ← dt.conPos? c
      pure (.con n (← as.mapM (trExp sc)))
    | .split _ _ bs _ => do
      if bs.isEmpty then pure (.split []) else
      let names := bs.map fun | .mk c _ _ _ => c
      let cs ← dt.forSplit? names
      -- one branch per constructor, in order; it binds the fields, then the
      -- recursive results of all the recursive fields
      let brs ← cs.mapM fun (c, recs, nf) => do
        let .mk _ xs rs b ← bs.find? (fun | .mk c' _ _ _ => c' == c)
        if xs.length != nf then none
        let rname (j : Nat) : String :=
          match rs.find? (fun | .mk j' _ _ _ => j' == Int.ofNat j) with
          | some (.mk _ _ _ y) => y
          | none => ""
        let sc' := (recs.map rname).foldl Scope.bind (xs.foldl Scope.bind sc)
        pure (Br.mk (nf + recs.length) (← trExp sc' b))
      pure (.split brs)
    | _ => none

/-- the depth bound of the translation -/
def trDepth : Nat := 100000

/-- the translation of an expression -/
def trExp (dt : DataTab) (sc : Scope) (e : Exp) : Option Tm := trExpD trDepth dt sc e

/-- the abstractions around a term, and its body -/
def stripLams : Exp → List String × Exp
  | .lam x b => let (xs, e) := stripLams b; (x :: xs, e)
  | e => ([], e)

/-- the domains of `n` products, with their names, and the codomain -/
def stripPis : Nat → Exp → Option (List (String × Exp) × Exp)
  | 0, e => some ([], e)
  | n + 1, .pi x a b => do
    let (ds, c) ← stripPis n b
    pure ((x, a) :: ds, c)
  | _, _ => none

/-- the head and the arguments of an application -/
def spineE : Exp → Exp × List Exp
  | .app f a => let (h, as) := spineE f; (h, as ++ [a])
  | e => (e, [])

/-- all the products of a type, with their names, and the codomain -/
def allPis : Exp → List (String × Exp) × Exp
  | .pi x a b => let (ds, c) := allPis b; ((x, a) :: ds, c)
  | e => ([], e)

/-- the translation of a telescope, each type in the scope of the earlier ones;
the scope after it -/
def trTele (dt : DataTab) : Scope → List (String × Exp) → Option (List Tm × Scope)
  | sc, [] => some ([], sc)
  | sc, (x, a) :: ds => do
    let A ← trExp dt sc a
    let (As, sc') ← trTele dt (sc.bind x) ds
    pure (A :: As, sc')

/-- The translation of the field `e` at position `j` of a constructor of the
data type at slot `np + j` (in the scope `sc` of the field), whose parameters
are the slots `np + j - 1, …, j`: a recursive field `(Δ) -> D ps es`, the
parameters being the parameters of the data type, or a field in which `D`
does not occur. -/
def trField (dt : DataTab) (sc : Scope) (np j : Nat) (e : Exp) : Option Field :=
  let (ds, c) := allPis e
  match spineE c with
  | (.var v, args) =>
    match trTele dt sc ds with
    | some (Δ, scΔ) =>
      if scΔ.find? v == some (np + j + Δ.length) then do
        if args.length < np then none
        let ps := args.take np
        let ok := (List.range np).all fun p =>
          match ps[p]? with
          | some (.var y) => scΔ.find? y == some (np - 1 - p + j + Δ.length)
          | _ => false
        if !ok then none
        pure (.recur Δ (← (args.drop np).mapM (trExp dt scΔ)))
      else (trExp dt sc e).map .arg
    | none => none
  | _ => (trExp dt sc e).map .arg

/-- the translation of the fields of a constructor, from position `j`; the
scope after them -/
def trFields (dt : DataTab) (np : Nat) : Nat → Scope → List (String × Exp) →
    Option (List Field × Scope)
  | _, sc, [] => some ([], sc)
  | j, sc, (x, e) :: fs => do
    let f ← trField dt sc np j e
    let (rest, sc') ← trFields dt np (j + 1) (sc.bind x) fs
    pure (f :: rest, sc')

/-- the positions of the recursive fields -/
def recPositions (fs : List Field) : List Nat :=
  (fs.zipIdx.filter fun (f, _) => match f with | .recur .. => true | _ => false).map (·.2)

/-- The translation of a data type `i`/`x` whose type is `a` and whose
definition is `b`: abstractions over the parameters and the indices around a
sum. The kernel entry and the constructors for the table. -/
def trData (dt : DataTab) (sc : Scope) (i x : String) (a b : Exp) :
    Option (Entry × List (String × List Nat × Nat)) := do
  let (lnames, body) := stripLams b
  let .sum _ ixs labels := body | none
  let ni := ixs.length
  if lnames.length < ni then none
  let np := lnames.length - ni
  let (ds, cod) ← stripPis (np + ni) a
  let .U lv := cod | none
  let (ps, scP) ← trTele dt sc (ds.take np)
  let (ix, scI) ← trTele dt scP (ds.drop np)
  let l ← trLv sc lv
  if trLv scI lv != some (l.shift (np + ni)) then none
  -- the scope of the constructors: `D`, then the parameters
  let scC := (lnames.take np).foldl Scope.bind ((i, x) :: sc)
  let cs ← labels.mapM fun (.mk c tel es) => do
    let (fs, scF) ← trFields dt np 0 scC tel
    pure (c, Ctor.mk fs (← es.mapM (trExp dt scF)))
  pure (.data ps ix l (cs.map (·.2)),
    cs.map fun (c, k) => (c, recPositions k.fields, k.fields.length))

/-- The translation of a list of units, after the scope `sc` and the data
types `dt`: the kernel entries in declaration order, and the scope after
them. -/
def trUnits (dt : DataTab) (sc : Scope) : List Decl → Option (Segment × Scope)
  | [] => some ([], sc)
  | .par i x a :: us => do
    let A ← trExp dt sc a
    let (s, sc') ← trUnits dt ((i, x) :: sc) us
    pure (.hyp A :: s, sc')
  | .defn i x a b :: us =>
    match trData dt sc i x a b with
    | some (e, cs) => do
      let (s, sc') ← trUnits (cs :: dt) ((i, x) :: sc) us
      pure (e :: s, sc')
    | none => do
      let A ← trExp dt sc a
      let t ← trExp dt sc b
      let (s, sc') ← trUnits dt ((i, x) :: sc) us
      pure (.defn A t :: s, sc')
  | .lvl x :: us => do
    let (s, sc') ← trUnits dt (sc.bind x) us
    pure (.lvl :: s, sc')
  | .cstr cs :: us => trCstrs dt sc cs us
  | .lock _ :: us => trUnits dt sc us
  | .dir _ :: us => trUnits dt sc us
  | _ => none
where
  /-- the constraints of one unit, one slot each, then the rest -/
  trCstrs (dt : DataTab) (sc : Scope) : List Cs → List Decl → Option (Segment × Scope)
    | [], us => trUnits dt sc us
    | c :: cs, us => do
      let k ← trCs sc c
      let (s, sc') ← trCstrs dt sc.anon cs us
      pure (.cstr k :: s, sc')

/-- the translation of a whole program -/
def trProgram (us : List Decl) : Option Segment := (trUnits [] [] us).map (·.1)

end Unit.Bridge
