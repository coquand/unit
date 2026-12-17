module

public import UnitKernel.Syntax

/-!
# Contexts, references, data types and records

UnitKernel/Context.lean -- the operations on contexts used by the typing
rules: resolving a reference through module instances, the types of the
constructors and of the eliminator of a data type, and the members of a
record.

As in Unit (and in ΛΔ, and the segments of Automath), a context contains
definitions as well as hypotheses, and also level variables, constraints,
data types and segments. A context is a list of entries, the most recent
first, so that the head is de Bruijn slot 0. A segment is a list of entries
in declaration order.

## Main definitions

* `Ctx`, `Ctx.extend`, `Ctx.lookup`: contexts.
* `Entry.typeOf`: the type of the term referring to an entry.
* `segVals`, `resolveFrom`, `resolve`: what a reference `M[as].x` denotes.
  Instantiating a module is a substitution: a parameter becomes its argument,
  a level variable its level, and every other member a reference to that
  member of the instance, so that a definition keeps its identity, as a
  closure does in Unit.
* `dataTy`, `rawFieldTele`, `conFieldTele`, `conTarget`, `ixInst`: data types and
  constructors.
* `splitTy`, `recTele`, `branchTy`, `recVals`: the eliminator.
* `projVals`, `hypPositions`: records.
* `skipAt`, `PosAt`: occurrence of a slot, for strict positivity.
-/

@[expose] public section

namespace Unit.Kernel

/-! ## Contexts -/

/-- A context: entries, the most recent first (slot 0). -/
abbrev Ctx := List Entry

/-- extend a context with a segment (in declaration order) -/
def Ctx.extend (Γ : Ctx) (s : Segment) : Ctx := s.reverse ++ Γ

/-- the entry at slot `i`, in the scope of the whole context -/
def Ctx.lookup (Γ : Ctx) (i : Nat) : Option Entry :=
  Γ[i]?.map (·.rename (· + (i + 1)))

/-- the hypotheses of a telescope, as a segment -/
def hyps (Δ : List Tm) : Segment := Δ.map .hyp

/-- the type of the term that refers to an entry, if it is a term -/
def Entry.typeOf : Entry → Option Tm
  | .hyp A => some A
  | .defn A _ => some A
  | .data ps ix l _ => some (piTele ps (piTele ix (.U (l.shift (ps.length + ix.length)))))
  | _ => none

/-- the type of a data type `D (ps) : (ix) -> U l`; the level `l`, in the
scope of the context of the data type, is shifted under the parameters and
the indices -/
def dataTy (ps ix : List Tm) (l : Lvl) : Tm :=
  piTele ps (piTele ix (.U (l.shift (ps.length + ix.length))))

/-! ## References -/

/-- add an instance step to a reference (other terms are left unchanged) -/
def Tm.addStep (r : Tm) (s : Step) : Tm :=
  match r with
  | .ref i st => .ref i (st ++ [s])
  | t => t

/-- Whether an entry is a member that an instance does not bind: a
definition, a data type or a segment. -/
def Entry.isDecl : Entry → Bool
  | .defn .. | .data .. | .seg .. => true
  | _ => false

/-- Whether an entry is a member that an instance does not bind and that has
no value of its own: a data type or a segment. (A definition has its body.) -/
def Entry.isOpaque : Entry → Bool
  | .data .. | .seg .. => true
  | _ => false

/-- The values of the slots of a segment `s` under an instance with the
arguments `as`: a parameter takes the next term argument, a level variable
the next level argument, a constraint a dummy value (it is never referred
to), and any other member `k` the value `self k`, a reference to that member
of the instance. -/
def segVals (self : Nat → Tm) : Segment → List Arg → Nat → List Sv
  | [], _, _ => []
  | .hyp _ :: s, .tm a :: as, k => .t a :: segVals self s as (k + 1)
  | .lvl :: s, .lv l :: as, k => .l l :: segVals self s as (k + 1)
  | .cstr _ :: s, as, k => .t (.U .zero) :: segVals self s as (k + 1)
  | _ :: s, as, k => .t (self k) :: segVals self s as (k + 1)

/-- The entry denoted by the steps `st`, starting from the entry `e` (in the
scope of the current context), denoted by the reference `pre`. A member of an
instance is the entry of the segment with the earlier members substituted
by their values; a parameter of an instance is a definition, whose body is
its argument. -/
def resolveFrom (e : Entry) (pre : Tm) : List Step → Option Entry
  | [] => some e
  | .mk as j :: rest =>
    match e with
    | .seg .module s =>
      let self := fun k => pre.addStep (.mk as k)
      let vals := segVals self s as 0
      match s[j]? with
      | none => none
      | some ej =>
        let ej' := ej.subst (Sb.prepend (vals.take j) 0)
        let ej'' := match ej', vals[j]? with
          | .hyp A, some (.t a) => .defn A a
          | e', _ => e'
        resolveFrom ej'' (pre.addStep (.mk as j)) rest
    | _ => none

/-- the entry denoted by the reference `ref i st`, in the scope of `Γ` -/
def resolve (Γ : Ctx) (i : Nat) (st : List Step) : Option Entry :=
  match Γ.lookup i with
  | some e => resolveFrom e (.ref i []) st
  | none => none

/-! ## Data types -/

/-- The parameters of a data type, as variables seen under `depth` further
slots of the scope of a constructor (whose parameters are the `np` slots
below them). -/
def paramVars (np depth : Nat) : List Tm := vars np depth

/-- The type of the field `f` at position `j` of a constructor, in its raw
scope: the context of the data type, then `D`, the `np` parameters and the
`j` earlier fields. A recursive field `(Δ) -> D ps es` is the product over
`Δ` of `D` applied to the parameters and to `es`. -/
def rawFieldTy (np j : Nat) : Field → Tm
  | .arg A => A
  | .recur Δ es =>
    piTele Δ (apps (.var (Δ.length + j + np)) (paramVars np (Δ.length + j) ++ es))

/-- the types of the fields of a constructor, in their raw scopes, from position `j` -/
def rawFieldTeleFrom (np : Nat) : Nat → List Field → List Tm
  | _, [] => []
  | j, f :: fs => rawFieldTy np j f :: rawFieldTeleFrom np (j + 1) fs

/-- the types of the fields of a constructor, in their raw scopes -/
def rawFieldTele (np : Nat) (fs : List Field) : List Tm := rawFieldTeleFrom np 0 fs

/-- The substitution of the data type `D` and its parameters `P` (terms seen
under `o` slots above the context of the data type) for the slots `D, ps` of
the scope of a constructor, followed by the values `as` of earlier fields. -/
def ctorSb (o : Nat) (D : Tm) (P as : List Tm) : Sb :=
  Sb.prepend ((D.shift o :: P.map (·.shift o) ++ as).map .t) o

/-- the index telescope at the parameters `P` (in the context of the data type) -/
def ixInst (P ix : List Tm) : List Tm := teleSubst (Sb.prepend (P.map .t) 0) ix

/-- the field telescope of a constructor at the data type `D` and the
parameters `P`, in the context of the data type -/
def conFieldTele (D : Tm) (P : List Tm) (c : Ctor) : List Tm :=
  teleSubst (ctorSb 0 D P []) (rawFieldTele P.length c.fields)

/-- The target indices of a constructor at `D` and `P` (seen under `o` slots)
and the fields `as` (in that scope). -/
def conTarget (o : Nat) (D : Tm) (P : List Tm) (c : Ctor) (as : List Tm) : List Tm :=
  c.target.map (·.subst (ctorSb o D P as))

/-- The motive `C` (in the scope of the indices, then of the element) at the
indices `ixs` and the element `x`, all seen under `o` slots above the context
of the split. -/
def motiveAt (o : Nat) (C : Tm) (ixs : List Tm) (x : Tm) : Tm :=
  C.subst (Sb.prepend ((ixs ++ [x]).map .t) o)

/-- The type of a split at the data type `D`, the parameters `P`, the index
telescope `ixT` (already at `P`) and the motive `C`:
`(ix : ixT) -> (x : D P ix) -> C`. -/
def splitTy (D : Tm) (P ixT : List Tm) (C : Tm) : Tm :=
  let k := ixT.length
  piTele ixT (.pi (apps (D.shift k) (P.map (·.shift k) ++ vars k 0)) C)

/-- The context of the motive of a split: the indices, then the element. -/
def motiveCtx (Γ : Ctx) (D : Tm) (P ixT : List Tm) : Ctx :=
  let k := ixT.length
  .hyp (apps (D.shift k) (P.map (·.shift k) ++ vars k 0)) :: Γ.extend (hyps ixT)

/-- the positions of the recursive fields of a list of fields, from position `j`,
with their telescopes and indices -/
def recFieldsFrom : Nat → List Field → List (Nat × List Tm × List Tm)
  | _, [] => []
  | j, .arg _ :: fs => recFieldsFrom (j + 1) fs
  | j, .recur Δ es :: fs => (j, Δ, es) :: recFieldsFrom (j + 1) fs

/-- the recursive fields of a constructor, with their positions -/
def Ctor.recFields (c : Ctor) : List (Nat × List Tm × List Tm) := recFieldsFrom 0 c.fields

/-- The types of the recursive results of a branch, from the `r`-th, in the
context of the split extended by the `n` fields and the earlier recursive
results. The recursive result for the field `j`, `(Δ) -> D ps es`, has type
`(Δ) -> C es (f_j Δ)`. -/
def recTeleFrom (D : Tm) (P : List Tm) (C : Tm) (n : Nat) :
    Nat → List (Nat × List Tm × List Tm) → List Tm
  | _, [] => []
  | r, (j, Δ, es) :: rest =>
    let o := n + r
    let m := Δ.length
    let σ := ctorSb o D P ((List.range j).map fun j' => .var (r + n - 1 - j'))
    let Δ' := teleSubst σ Δ
    let es' := es.map (·.subst (σ.liftN m))
    let fj := apps (.var (m + r + n - 1 - j)) (vars m 0)
    piTele Δ' (motiveAt (o + m) C es' fj) :: recTeleFrom D P C n (r + 1) rest

/-- the types of the recursive results of the branch for the constructor `c` -/
def recTele (D : Tm) (P : List Tm) (C : Tm) (c : Ctor) : List Tm :=
  recTeleFrom D P C c.fields.length 0 c.recFields

/-- The type of the branch for the constructor at position `i`, in the
context of the split extended by its `n` fields and `R` recursive results:
the motive at the target of the constructor and at the constructor applied
to the fields. -/
def branchTy (D : Tm) (P : List Tm) (C : Tm) (i : Nat) (c : Ctor) : Tm :=
  let n := c.fields.length
  let R := c.recFields.length
  motiveAt (n + R) C (conTarget (n + R) D P c (vars n R)) (.con i (vars n R))

/-- The values of the recursive results of a branch, for the fields `as` of
the constructor: for the field `j`, `(Δ) -> D ps es`, the function
`\ Δ -> sp es (a_j Δ)`, where `sp` is the split. -/
def recVals (D : Tm) (P : List Tm) (c : Ctor) (sp : Tm) (as : List Tm) : List Tm :=
  c.recFields.map fun (j, Δ, es) =>
    let m := Δ.length
    let σ := ctorSb 0 D P (as.take j)
    let es' := es.map (·.subst (σ.liftN m))
    lams m (apps (sp.shift m) (es' ++ [apps ((as.getD j (.U .zero)).shift m) (vars m 0)]))

/-- The renaming that skips the slot `d`: the scope without `d` into the scope
with it. -/
def skipAt (d : Nat) (i : Nat) : Nat := if i < d then i else i + 1

/-- The slot `d` does not occur in `t`: `t` comes from the scope without it.
This is strict positivity for the slot of a data type in a constructor. -/
def PosAt (d : Nat) (t : Tm) : Prop := ∃ t' : Tm, t = t'.rename (skipAt d)

/-- the index telescope of a data type (in the scope of its parameters) in the
scope of a constructor at its field `j`: the context, `D`, the `np`
parameters and `j` fields -/
def ixInCtor (np j : Nat) (ix : List Tm) : List Tm :=
  teleSubst (Sb.ren fun i => if i < np then i + j else i + j + 1) ix

/-! ## Records -/

/-- The values of the first `k` members of the record of the element `a`:
their projections. -/
def projVals (a : Tm) (k : Nat) : List Sv := (List.range k).map fun j => .t (.proj a j)

/-- the positions of the fields (the hypotheses) of a segment, from position `k` -/
def hypPositionsFrom : Nat → Segment → List Nat
  | _, [] => []
  | k, .hyp _ :: s => k :: hypPositionsFrom (k + 1) s
  | k, _ :: s => hypPositionsFrom (k + 1) s

/-- the positions of the fields (the hypotheses) of a segment -/
def hypPositions (s : Segment) : List Nat := hypPositionsFrom 0 s

/-- whether every entry of a segment is a field or a definition, as in a record -/
def Segment.isRecord (s : Segment) : Bool :=
  s.all fun | .hyp _ | .defn .. => true | _ => false

/-- whether the field at position `k` is fixed in `fs` -/
def fixedAt (fs : List Fix) (k : Nat) : Option Tm :=
  match fs.find? (fun | .mk j _ => j == k) with
  | some (.mk _ v) => some v
  | none => none

end Unit.Kernel
