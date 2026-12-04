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
indices), their constructors and splits; modules and records (segments,
whose members are reached through instance steps), record types with fixed
fields, elements of records and their members. An instance `module I = m`
(and `open m`) abbreviates its module expression; when it gives arguments it
is checked where it is declared, by an anonymous definition that refers to a
member of the instance (a reference to it is valid only if its arguments
are of the types of the parameters, and its constraints hold). Locks
and directives take no slot and are skipped (locks only make the checker
unfold less).

**Constructors by name.** The kernel names a constructor by its position in
its data type and types it in the style of Curry. So that a constructor can
be typed only at a data type that declares it, every constructor name of the
program has one position, the same in every data type, and each data type has
a constructor at every position: its own where it declares that name, and
elsewhere a dummy one, with more fields (all of the empty type the program
starts with) than any real constructor has, which no constructor term of the
translation fits. A split has a branch at every position, an absurd one at
the dummy positions, so it can be typed only at a data type whose
constructors are exactly the names of its branches.

**Members of records by name.** The kernel projects the member at a
position of the record of the element, whatever that record is. So a member
is translated only when its element is annotated with its record type, as
the filling pass writes it (`let #el : R[fs] = a in #el.l`): the kernel
then types the element at the record the annotation names, and the member is
the position of `l` in that record. A member without the annotation is not
translated.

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
  match dt.filter fun cs =>
      let real := cs.filter (·.1 != "")
      real.length == names.length && real.all (fun c => names.contains c.1) with
  | [] => none
  | cs :: rest => if rest.all (· == cs) then some cs else none

/-- What the translation knows of a module or a record: its members in
order, with their ids and names, and what it knows of those that are modules
or records. A member is found by its position. -/
inductive MInfo where
  /-- the members: id, name, whether it has a type (a parameter, a definition
  or a data type), and what is known of it if it is a module or a record -/
  | mk (mems : List (String × String × Bool × Option MInfo))
  /-- a record whose first parameters are the level variables `lvs`: it is
  translated as a module of those levels whose last member is the record of
  the rest (`inner`) -/
  | lvRec (lvs : List String) (inner : MInfo)

/-- the position of the member `x` (an id or a name), and what is known of it -/
def MInfo.member? (info : MInfo) (x : String) : Option (Nat × Option MInfo) :=
  match info with
  | .mk mems => do
    let k ← mems.findIdx? fun (a, b, _) => a == x || b == x
    let (_, _, _, sub) ← mems[k]?
    pure (k, sub)
  | .lvRec .. => none

/-- the position of the field (or derived member) `x` of a record, in the
record segment itself -/
def MInfo.fieldPos? (info : MInfo) (x : String) : Option (Nat × Option MInfo) :=
  match info with
  | .lvRec _ inner => inner.member? x
  | _ => info.member? x

/-- the position of the first member that has a type -/
def MInfo.typed? : MInfo → Option Nat
  | .mk mems => mems.findIdx? (·.2.2.1)
  | .lvRec .. => none

/-- An instance `module I = m` (or `open m`): an abbreviation for the module
expression, translated in the scope of depth `depth`: the slot and the
steps, the arguments still to be given to the last module, and what is known
of it. It takes no slot. -/
structure InstInfo where
  /-- the reference to the module, as `ref i st` -/
  ref : Tm
  /-- the arguments for the module, if the expression ends with them -/
  args : Option (List Kernel.Arg)
  /-- the depth of the scope of the declaration -/
  depth : Nat
  /-- what is known of the module -/
  info : MInfo

/-- what the translation knows of the declarations in scope -/
structure Tab where
  /-- the data types -/
  dt : DataTab := []
  /-- the modules and records, by id -/
  mods : List (String × MInfo) := []
  /-- the instances, by id and name -/
  insts : List ((String × String) × InstInfo) := []
  /-- the names of the members of each record, in order -/
  recs : List (List String) := []
  /-- the names of all the constructors of the program: the position of a
  constructor in every data type -/
  ctors : List String := []
  /-- the number of fields of a dummy constructor: more than the fields and
  than the variables bound by a branch of any real constructor -/
  dummy : Nat := 1

/-- the position of the field `l`, the same in every record in scope that
has a member named `l` -/
def Tab.recPos? (tb : Tab) (l : String) : Option Nat :=
  match (tb.recs.filterMap fun ms => ms.findIdx? (· == l)) with
  | [] => none
  | n :: ns => if ns.all (· == n) then some n else none

/-- shift the arguments of an instance by `n` slots -/
def shiftArgs (n : Nat) (as : List Kernel.Arg) : List Kernel.Arg :=
  match (Tm.ref 0 [.mk as 0]).shift n with
  | .ref _ [.mk as' _] => as'
  | _ => as

/-- The translation of a module expression: the slot of the module and the
steps to it, the arguments it is given last (none if it does not end with
arguments) and what is known of it. -/
def trMExp (trA : Arg → Option Kernel.Arg) (tb : Tab) (sc : Scope) :
    MExp → Option (Nat × List Step × Option (List Kernel.Arg) × MInfo)
  | .var x =>
    match sc.find? x with
    | some i => do
      let (id, _) ← sc[i]?
      let (_, info) ← tb.mods.find? (·.1 == id)
      pure (i, [], none, info)
    | none => do
      let (_, ii) ← tb.insts.find? fun ((a, b), _) => a == x || b == x
      let .ref i st := ii.ref.shift (sc.length - ii.depth) | none
      pure (i, st, ii.args.map (shiftArgs (sc.length - ii.depth)), ii.info)
  | .sub m x => do
    let (i, st, as?, info) ← trMExp trA tb sc m
    let (k, sub) ← info.member? x
    pure (i, st ++ [.mk (as?.getD []) k], none, ← sub)
  | .app m as => do
    let (i, st, as?, info) ← trMExp trA tb sc m
    if as?.isSome then none
    pure (i, st, some (← as.mapM trA), info)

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
def trExpD : Nat → Tab → Scope → Exp → Option Tm
  | 0, _, _, _ => none
  | d + 1, dt, sc, e =>
  let trExp := trExpD d dt
  let trA (sc : Scope) : Arg → Option Kernel.Arg
    | .tm t => (trExp sc t).map .tm
    | .lv l => (trLv sc l).map .lv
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
      match us.toList, b with
      -- a member of an element annotated with its record type: the member is
      -- found by its label in the record the annotation names
      | [.defn _ x (.segT m fs) t], .proj (.var y) l
      | [.defn _ x (.segT m fs) t], .mem _ _ l (.var y) => do
        if y != x then none
        let A ← trExp sc (.segT m fs)
        let (_, _, _, info) ← trMExp (trA sc) dt sc m
        let (k, _) ← info.fieldPos? l
        pure (.letE A (← trExp sc t) (.proj (.var 0) k))
      -- local definitions, one after the other: a let for each (a reference
      -- to one is by its id, or by its name)
      | ds, _ =>
        let rec lets (sc : Scope) : List Decl → Option Tm
          | [] => trExp sc b
          | .defn i x a t :: rest => do
            pure (.letE (← trExp sc a) (← trExp sc t) (← lets ((i, x) :: sc) rest))
          | _ :: _ => none
        lets sc ds
    | .con c as => do
      let n ← dt.dt.conPos? c
      if as.length ≥ dt.dummy then none
      pure (.con n (← as.mapM (trExp sc)))
    | .split _ _ [.mk c xs _ b] (.record ls) => do
      -- a split on an element of a record: an abstraction over the element,
      -- whose body has the field variables replaced by its projections. The
      -- record is the one named `c`; its fields are found by name, and every
      -- record in scope with that name must give them the same positions
      if xs.length != ls.length then none
      let cands := dt.mods.filter fun (id, _) => id == c || id.endsWith ("." ++ c)
      let poss := cands.filterMap fun (_, info) => ls.mapM fun l => (info.fieldPos? l).map (·.1)
      let ks ← poss.head?
      if poss.length != cands.length || !poss.all (· == ks) then none
      let body ← trExp (xs.foldl Scope.bind (sc.bind "")) b
      let projs := ks.map fun k => Sv.t (.proj (.var 0) k)
      pure (.lam (body.subst (Sb.prepend projs 0)))
    | .split _ _ bs _ => do
      let names := bs.map fun | .mk c _ _ _ => c
      let cs ← dt.dt.forSplit? names
      -- one branch per constructor, in order; it binds the fields, then the
      -- recursive results of all the recursive fields
      let brs ← cs.mapM fun (c, recs, nf) => do
        -- a dummy constructor: its first field is empty
        if c == "" then pure (Br.mk nf (.app (.split []) (.var 0))) else
        let .mk _ xs rs b ← bs.find? (fun | .mk c' _ _ _ => c' == c)
        if xs.length != nf then none
        let rname (j : Nat) : String :=
          match rs.find? (fun | .mk j' _ _ _ => j' == Int.ofNat j) with
          | some (.mk _ _ _ y) => y
          | none => ""
        let sc' := (recs.map rname).foldl Scope.bind (xs.foldl Scope.bind sc)
        pure (Br.mk (nf + recs.length) (← trExp sc' b))
      pure (.split brs)
    | .acc m x => do
      let (i, st, as?, info) ← trMExp (trA sc) dt sc m
      let (k, _) ← info.member? x
      pure (.ref i (st ++ [.mk (as?.getD []) k]))
    | .segT m fs => do
      let (i, st, as?, info) ← trMExp (trA sc) dt sc m
      if as?.isSome then none
      match info with
      | .lvRec lvs inner => do
        -- every level parameter must be fixed: it is the argument of the module
        let ls ← lvs.mapM fun x => do
          let .lv l ← fs.lookup x | none
          trLv sc l
        let fixes ← (fs.filter fun (x, _) => !lvs.contains x).mapM fun (x, a) => do
          let (k, _) ← inner.member? x
          let .tm v := a | none
          pure (Fix.mk k (← trExp sc v))
        pure (.recT (.ref i (st ++ [.mk (ls.map .lv) lvs.length])) fixes)
      | _ => do
        let fixes ← fs.mapM fun (x, a) => do
          let (k, _) ← info.member? x
          let .tm v := a | none
          pure (Fix.mk k (← trExp sc v))
        pure (.recT (.ref i st) fixes)
    | .new m => do
      let (i, st, as?, info) ← trMExp (trA sc) dt sc m
      let as := as?.getD []
      -- the levels of a record with level parameters go to its module
      let (st', as') ← match info with
        | .lvRec lvs _ => do
          let n := lvs.length
          let lvA := as.take n
          if lvA.length != n || !lvA.all (fun | .lv _ => true | _ => false) then none
          pure (st ++ [.mk lvA n], as.drop n)
        | _ => pure (st, as)
      let ts ← as'.mapM fun | .tm t => some t | .lv _ => none
      pure (.new (.ref i st') ts)
    | _ => none

/-- the depth bound of the translation -/
def trDepth : Nat := 100000

/-- the translation of an expression -/
def trExp (dt : Tab) (sc : Scope) (e : Exp) : Option Tm := trExpD trDepth dt sc e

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
def trTele (dt : Tab) : Scope → List (String × Exp) → Option (List Tm × Scope)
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
def trField (dt : Tab) (sc : Scope) (np j : Nat) (e : Exp) : Option Field :=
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
def trFields (dt : Tab) (np : Nat) : Nat → Scope → List (String × Exp) →
    Option (List Field × Scope)
  | _, sc, [] => some ([], sc)
  | j, sc, (x, e) :: fs => do
    let f ← trField dt sc np j e
    let (rest, sc') ← trFields dt np (j + 1) (sc.bind x) fs
    pure (f :: rest, sc')

/-- the positions of the recursive fields -/
def recPositions (fs : List Field) : List Nat :=
  (fs.zipIdx.filter fun (f, _) => match f with | .recur .. => true | _ => false).map (·.2)

/-- the id of the empty data type the translation puts first -/
def emptyId : String := "#Empty"

/-- The translation of a data type `i`/`x` whose type is `a` and whose
definition is `b`: abstractions over the parameters and the indices around a
sum. The kernel entry and the constructors for the table. -/
def trData (dt : Tab) (sc : Scope) (i x : String) (a b : Exp) :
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
  -- one constructor at each position of the program; a dummy one, with
  -- `dt.dummy` fields of the empty type, where this data type has none
  let e ← scC.find? emptyId
  let dummy : Ctor := Ctor.mk ((List.range dt.dummy).map fun j => .arg (.var (e + j)))
    (ix.map fun _ => .app (.split []) (.var 0))
  if !(cs.all fun (c, _) => dt.ctors.contains c) then none
  let all := dt.ctors.map fun g => match cs.find? (·.1 == g) with
    | some (_, k) => (g, k)
    | none => ("", dummy)
  pure (.data ps ix l (all.map (·.2)),
    all.map fun (c, k) => (c, recPositions k.fields, k.fields.length))

/-- the translation of an argument of an instance -/
def trArg (dt : Tab) (sc : Scope) : Arg → Option Kernel.Arg
  | .tm t => (trExp dt sc t).map .tm
  | .lv l => (trLv sc l).map .lv

/-- The translation of a list of units, after the scope `sc` and what is
known `dt` of the declarations in it: the kernel entries in declaration
order, and the scope and what is known after them. -/
def trUnits (dt : Tab) (sc : Scope) : List Decl → Option (Segment × Scope × Tab)
  | [] => some ([], sc, dt)
  | .par i x a :: us => do
    let A ← trExp dt sc a
    let (s, r) ← trUnits dt ((i, x) :: sc) us
    pure (.hyp A :: s, r)
  | .defn i x a b :: us =>
    match trData dt sc i x a b with
    | some (e, cs) => do
      let (s, r) ← trUnits { dt with dt := cs :: dt.dt } ((i, x) :: sc) us
      pure (e :: s, r)
    | none => do
      let A ← trExp dt sc a
      let t ← trExp dt sc b
      let (s, r) ← trUnits dt ((i, x) :: sc) us
      pure (.defn A t :: s, r)
  | .lvl x :: us => do
    let (s, r) ← trUnits dt (sc.bind x) us
    pure (.lvl :: s, r)
  | .cstr cs :: us => trCstrs dt sc cs us
  | .mod i x k body _ :: us => do
    let (sb, scb, dtb) ← trUnits dt sc body
    let typed := sb.map fun | .hyp _ | .defn .. | .data .. => true | _ => false
    let mems : List (String × String × Bool × Option MInfo) :=
      ((scb.take sb.length).reverse.zip typed).map fun ((a, b), ty) =>
        (a, b, ty, (dtb.mods.find? fun (p : String × MInfo) => p.1 == a).map (·.2))
    let (k', recs) := match k with
      | .module => (Kernel.SegKind.module, dtb.recs)
      | .record _ => (Kernel.SegKind.record, mems.map (fun (m : String × String × Bool × Option MInfo) => m.2.1) :: dtb.recs)
    -- a record whose first parameters are levels (and with no other level
    -- variables): a module of the levels, whose last member is the record
    let isLvl : Entry → Bool := fun | .lvl => true | _ => false
    let nL := (sb.takeWhile isLvl).length
    let lvRec := k' == Kernel.SegKind.record && nL > 0 && !(sb.drop nL).any isLvl
    let (entry, info) : Entry × MInfo :=
      if lvRec then
        (Entry.seg .module (sb.take nL ++ [Entry.seg .record (sb.drop nL)]),
          MInfo.lvRec ((mems.take nL).map fun (m : String × String × Bool × Option MInfo) => m.2.1) (.mk (mems.drop nL)))
      else (Entry.seg k' sb, .mk mems)
    let dt' : Tab := { dt with dt := dtb.dt, recs := recs, mods := (i, info) :: dt.mods }
    let (s, r) ← trUnits dt' ((i, x) :: sc) us
    pure (entry :: s, r)
  | .inst i x m :: us => do
    let (j, st, as?, info) ← trMExp (trArg dt sc) dt sc m
    let ii : InstInfo := { ref := .ref j st, args := as?, depth := sc.length, info := info }
    let dt' := { dt with insts := ((i, x), ii) :: dt.insts }
    if as?.isNone && st.isEmpty then trUnits dt' sc us else do
    -- The instance is checked where it is declared: an anonymous entry that
    -- refers to a member of it, which is valid only if its arguments are.
    let k ← info.typed?
    let probe : Tm := .app (.lam (.U .zero)) (.ref j (st ++ [.mk (as?.getD []) k]))
    let (s, r) ← trUnits dt' sc.anon us
    pure (.defn (.U (.suc .zero)) probe :: s, r)
  | .lock _ :: us => trUnits dt sc us
  | .dir _ :: us => trUnits dt sc us
where
  /-- the constraints of one unit, one slot each, then the rest -/
  trCstrs (dt : Tab) (sc : Scope) : List Cs → List Decl → Option (Segment × Scope × Tab)
    | [], us => trUnits dt sc us
    | c :: cs, us => do
      let k ← trCs sc c
      let (s, r) ← trCstrs dt sc.anon cs us
      pure (.cstr k :: s, r)

/-- The names of the constructors of the data types of a list of units (in
modules too), with the numbers of their fields; `n` bounds the nesting of
modules. -/
def ctorsOf : Nat → List Decl → List (String × Nat)
  | 0, _ => []
  | _, [] => []
  | n + 1, .defn _ _ _ b :: us =>
    let here := match (stripLams b).2 with
      | .sum _ _ labels => labels.map fun (.mk c tel _) => (c, tel.length)
      | _ => []
    here ++ ctorsOf (n + 1) us
  | n + 1, .mod _ _ _ body _ :: us => ctorsOf n body ++ ctorsOf (n + 1) us
  | n + 1, _ :: us => ctorsOf (n + 1) us

/-- The translation of a whole program. It starts with an empty data type.
Every data type has a constructor at each position given to a constructor
name of the program: its own where it has a constructor of that name, a
dummy one (with more empty fields than any real constructor has) elsewhere.
So a constructor, and a split by the names of its branches, can be typed in
the kernel only at a data type that declares those names. -/
def trProgram (us : List Decl) : Option Segment := do
  let cs := ctorsOf trDepth us
  let names := cs.foldl (fun acc (c, _) => if acc.contains c then acc else acc ++ [c]) []
  let m := cs.foldl (fun acc (_, k) => max acc k) 0
  let tb : Tab := { ctors := names, dummy := 2 * m + 1 }
  let (s, _) ← trUnits tb [(emptyId, emptyId)] us
  pure (.data [] [] .zero [] :: s)

end Unit.Bridge
