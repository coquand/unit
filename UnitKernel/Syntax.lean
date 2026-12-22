module

/-!
# The syntax of the small kernel

UnitKernel/Syntax.lean -- the terms, levels and context entries of the
small kernel of Unit, with renaming and substitution.

The kernel is a specification, independent of the checker in `Unit/`. Its
syntax is the essential part of the resolved core syntax `Unit.Exp`, in a
form suited to proofs:

* variables are de Bruijn indices, and a single index space is shared by
  term variables, level variables, constraints, data types and segments: every
  context entry occupies one slot;
* there are no names, holes, groups, locks or directives;
* every binder is explicit in the syntax, so renaming and substitution are
  structural (a branch of a split records how many variables it binds);
* a data type, a module and a record are context entries, referred to by a
  *reference*: a variable, followed by instance steps `M[args].x` through
  modules (`Tm.ref`).

Lambdas, pairs, constructors and splits are unannotated, as in Unit: the
typing rules (`UnitKernel/Rules.lean`) are in the style of Curry.

## Main definitions

* `Lvl`, `CRel`, `Cstr`: universe levels and constraints between them.
* `Tm`, `Arg`, `Step`, `Fix`, `Br`: terms, instance arguments, instance steps,
  fixed record fields and branches of splits.
* `Field`, `Ctor`, `SegKind`, `Entry`: the fields and constructors of data
  types, and the entries of contexts and segments.
* `Tm.rename`, `Sv`, `Sb`, `Tm.subst`, `Entry.subst`: renaming and parallel
  substitution, with `Sb.lift`, `Sb.liftN` and `Sb.prepend`.
* `apps`, `lams`, `piTele`, `vars`, `teleSubst`: helpers for telescopes.
-/

@[expose] public section

namespace Unit.Kernel

/-! ## Levels -/

/-- A universe level: a term of a join-semilattice with an inflationary
endomorphism (the successor) and a least element (zero). -/
inductive Lvl where
  /-- the level variable bound at this de Bruijn index -/
  | var (i : Nat)
  /-- the level zero -/
  | zero
  /-- the successor `l+` -/
  | suc (l : Lvl)
  /-- the join `a \/ b` -/
  | max (a b : Lvl)
  deriving Repr, Inhabited, DecidableEq

/-- The relation of a constraint between levels. -/
inductive CRel where
  /-- `l <= m` -/
  | le
  /-- `l < m`, that is `l+ <= m` -/
  | lt
  /-- `l = m` -/
  | eq
  deriving Repr, Inhabited, DecidableEq

/-- A constraint `l rel m` between levels. -/
structure Cstr where
  /-- the left-hand level -/
  l : Lvl
  /-- the relation -/
  rel : CRel
  /-- the right-hand level -/
  m : Lvl
  deriving Repr, Inhabited, DecidableEq

/-! ## Terms -/

mutual
/-- The terms of the kernel. Types are terms; universes are Russell
universes. -/
inductive Tm where
  /-- A reference: the entry at de Bruijn index `i`, followed by instance
  steps. `ref i []` is a variable. With steps `[⟨as, k⟩]` it is the member at
  position `k` of the module at `i`, instantiated with the arguments `as`:
  `M[as].x`. Further steps go through nested modules. -/
  | ref (i : Nat) (st : List Step)
  /-- the universe `U l` -/
  | U (l : Lvl)
  /-- the dependent product `(x : A) -> B`; `B` binds one variable -/
  | pi (A B : Tm)
  /-- the abstraction `\ x -> b`; `b` binds one variable -/
  | lam (b : Tm)
  /-- application -/
  | app (f a : Tm)
  /-- the dependent sum `(x : A) * B`; `B` binds one variable -/
  | sig (A B : Tm)
  /-- the pair `(a, b)` -/
  | pair (a b : Tm)
  /-- the first projection `p.1` -/
  | fst (p : Tm)
  /-- the second projection `p.2` -/
  | snd (p : Tm)
  /-- the identity type `Id A x y` -/
  | id (A x y : Tm)
  /-- reflexivity `refl a` -/
  | refl (a : Tm)
  /-- path induction `idJ A x C d y p`, with the motive `C` a family of two
  arguments -/
  | J (A x C d y p : Tm)
  /-- the level product `[l] A`; `A` binds one level variable -/
  | lpi (A : Tm)
  /-- level abstraction `<l> t`; `t` binds one level variable -/
  | llam (t : Tm)
  /-- level application `t @l` -/
  | lapp (t : Tm) (l : Lvl)
  /-- the constraint product `[c] A`; `A` binds one slot, for the constraint -/
  | cpi (c : Cstr) (A : Tm)
  /-- a local definition `let x : A = t in b`; `b` binds one variable -/
  | letE (A t b : Tm)
  /-- the constructor at position `c` of a data type, applied to its fields -/
  | con (c : Nat) (as : List Tm)
  /-- a split: one branch per constructor, in order -/
  | split (bs : List Br)
  /-- the record type `R[fs]`: the record `R` (a reference), with the fields
  `fs` fixed -/
  | recT (R : Tm) (fs : List Fix)
  /-- the element `new R[as]` of a record, with one argument per field -/
  | new (R : Tm) (as : List Tm)
  /-- the member at position `k` of the record of the element `a`: a field, or
  a derived member (a definition of the record) -/
  | proj (a : Tm) (k : Nat)

/-- An argument of a module instance: a term or a level. -/
inductive Arg where
  /-- a term, for a parameter -/
  | tm (t : Tm)
  /-- a level, for a level variable -/
  | lv (l : Lvl)

/-- An instance step `[as].k`: instantiate the current module with `as`, and
take its member at position `k`. -/
inductive Step where
  /-- the arguments and the position of the member -/
  | mk (as : List Arg) (k : Nat)

/-- A fixed field `k := v` of a record type. -/
inductive Fix where
  /-- the position of the field in the record, and its value -/
  | mk (k : Nat) (v : Tm)

/-- A branch of a split. It binds `n` variables: the fields of its
constructor, then the recursive results, one for each recursive field. -/
inductive Br where
  /-- the number of variables bound, and the body -/
  | mk (n : Nat) (b : Tm)
end

/-- the default term is the universe at level zero -/
instance : Inhabited Tm := ⟨.U .zero⟩

/-- The variable at de Bruijn index `i`. -/
abbrev Tm.var (i : Nat) : Tm := .ref i []

/-! ## Data types, segments and context entries -/

/-- A field of a constructor. Strict positivity holds by construction: the
data type being defined occurs only at the head of the type of a recursive
field. -/
inductive Field where
  /-- a field of type `A`, in which the data type does not occur -/
  | arg (A : Tm)
  /-- a recursive field `(Δ) -> D ps es`: a function from the telescope `Δ`
  into the data type at the parameters and at the indices `es` -/
  | recur (Δ : List Tm) (es : List Tm)
  deriving Inhabited

/-- A constructor: its fields, and the indices of its target. -/
structure Ctor where
  /-- the fields, in order; each in the scope of the earlier ones -/
  fields : List Field
  /-- the indices of the target, in the scope of all the fields -/
  target : List Tm
  deriving Inhabited

/-- What a segment is: a module (a context, used through instances; never a
type) or a record (a type of tuples). -/
inductive SegKind where
  /-- a module -/
  | module
  /-- a record -/
  | record
  deriving Repr, Inhabited, DecidableEq

/-- An entry of a context or of a segment. Each entry occupies one de Bruijn
slot. -/
inductive Entry where
  /-- a hypothesis (a parameter) `x : A` -/
  | hyp (A : Tm)
  /-- a definition `x : A = t` -/
  | defn (A t : Tm)
  /-- a level variable -/
  | lvl
  /-- a constraint between levels -/
  | cstr (c : Cstr)
  /-- A data type `D (ps) : (ix) -> U l = cs`. The parameters `ps` are a
  telescope; the indices `ix` a telescope in the scope of the parameters. A
  constructor is in the scope of `D` itself, then of the parameters: slot
  `ps.length` of a constructor's scope is `D`. -/
  | data (ps ix : List Tm) (l : Lvl) (cs : List Ctor)
  /-- a segment: a module or a record, with its entries in order -/
  | seg (k : SegKind) (s : List Entry)
  deriving Inhabited

/-- A segment: a list of entries in declaration order, each in the scope of
the earlier ones. -/
abbrev Segment := List Entry

/-! ## Renaming -/

/-- the renaming under one more binder -/
def liftRen (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => ρ i + 1

/-- rename the variables of a level -/
def Lvl.rename (ρ : Nat → Nat) : Lvl → Lvl
  | .var i => .var (ρ i)
  | .zero => .zero
  | .suc l => .suc (l.rename ρ)
  | .max a b => .max (a.rename ρ) (b.rename ρ)

/-- rename the variables of a constraint -/
def Cstr.rename (ρ : Nat → Nat) (c : Cstr) : Cstr :=
  ⟨c.l.rename ρ, c.rel, c.m.rename ρ⟩

mutual
/-- rename the free variables of a term -/
def Tm.rename (ρ : Nat → Nat) : Tm → Tm
  | .ref i st => .ref (ρ i) (Step.renameList ρ st)
  | .U l => .U (l.rename ρ)
  | .pi A B => .pi (A.rename ρ) (B.rename (liftRen ρ))
  | .lam b => .lam (b.rename (liftRen ρ))
  | .app f a => .app (f.rename ρ) (a.rename ρ)
  | .sig A B => .sig (A.rename ρ) (B.rename (liftRen ρ))
  | .pair a b => .pair (a.rename ρ) (b.rename ρ)
  | .fst p => .fst (p.rename ρ)
  | .snd p => .snd (p.rename ρ)
  | .id A x y => .id (A.rename ρ) (x.rename ρ) (y.rename ρ)
  | .refl a => .refl (a.rename ρ)
  | .J A x C d y p => .J (A.rename ρ) (x.rename ρ) (C.rename ρ) (d.rename ρ) (y.rename ρ)
      (p.rename ρ)
  | .lpi A => .lpi (A.rename (liftRen ρ))
  | .llam t => .llam (t.rename (liftRen ρ))
  | .lapp t l => .lapp (t.rename ρ) (l.rename ρ)
  | .cpi c A => .cpi (c.rename ρ) (A.rename (liftRen ρ))
  | .letE A t b => .letE (A.rename ρ) (t.rename ρ) (b.rename (liftRen ρ))
  | .con c as => .con c (Tm.renameList ρ as)
  | .split bs => .split (Br.renameList ρ bs)
  | .recT R fs => .recT (R.rename ρ) (Fix.renameList ρ fs)
  | .new R as => .new (R.rename ρ) (Tm.renameList ρ as)
  | .proj a k => .proj (a.rename ρ) k

/-- `Tm.rename` on each term of a list -/
def Tm.renameList (ρ : Nat → Nat) : List Tm → List Tm
  | [] => []
  | t :: ts => t.rename ρ :: Tm.renameList ρ ts

/-- rename the free variables of an instance argument -/
def Arg.rename (ρ : Nat → Nat) : Arg → Arg
  | .tm t => .tm (t.rename ρ)
  | .lv l => .lv (l.rename ρ)

/-- `Arg.rename` on each argument of a list -/
def Arg.renameList (ρ : Nat → Nat) : List Arg → List Arg
  | [] => []
  | a :: as => a.rename ρ :: Arg.renameList ρ as

/-- rename the free variables of the arguments of an instance step -/
def Step.rename (ρ : Nat → Nat) : Step → Step
  | .mk as k => .mk (Arg.renameList ρ as) k

/-- `Step.rename` on each step of a list -/
def Step.renameList (ρ : Nat → Nat) : List Step → List Step
  | [] => []
  | s :: ss => s.rename ρ :: Step.renameList ρ ss

/-- rename the free variables of a fixed field -/
def Fix.rename (ρ : Nat → Nat) : Fix → Fix
  | .mk k v => .mk k (v.rename ρ)

/-- `Fix.rename` on each fixed field of a list -/
def Fix.renameList (ρ : Nat → Nat) : List Fix → List Fix
  | [] => []
  | f :: fs => f.rename ρ :: Fix.renameList ρ fs

/-- rename the free variables of a branch (under the variables it binds) -/
def Br.rename (ρ : Nat → Nat) : Br → Br
  | .mk n b => .mk n (b.rename (Nat.repeat liftRen n ρ))

/-- `Br.rename` on each branch of a list -/
def Br.renameList (ρ : Nat → Nat) : List Br → List Br
  | [] => []
  | b :: bs => b.rename ρ :: Br.renameList ρ bs
end

/-- weaken a term by `n` slots -/
def Tm.shift (n : Nat) (t : Tm) : Tm := t.rename (· + n)

/-- weaken a level by `n` slots -/
def Lvl.shift (n : Nat) (l : Lvl) : Lvl := l.rename (· + n)

/-! ## Substitution -/

/-- The value of a slot under a substitution: a variable (so that renamings
are substitutions, for term and level slots alike), a term, or a level. -/
inductive Sv where
  /-- the variable at this index -/
  | v (i : Nat)
  /-- a term -/
  | t (t : Tm)
  /-- a level -/
  | l (l : Lvl)
  deriving Inhabited

/-- rename the free variables of a slot value -/
def Sv.rename (ρ : Nat → Nat) : Sv → Sv
  | .v i => .v (ρ i)
  | .t u => .t (u.rename ρ)
  | .l m => .l (m.rename ρ)

/-- A parallel substitution: a value for every slot. -/
abbrev Sb := Nat → Sv

/-- the substitution under one more binder -/
def Sb.lift (σ : Sb) : Sb
  | 0 => .v 0
  | i + 1 => (σ i).rename (· + 1)

/-- the substitution under `n` more binders -/
def Sb.liftN (n : Nat) (σ : Sb) : Sb := Nat.repeat Sb.lift n σ

/-- The substitution of the values `vs` (in declaration order: the last one
is slot 0) for the top `vs.length` slots, and of the variable `i + k` for
every slot `i` below them (that is, for the slot `i + vs.length`). -/
def Sb.prepend (vs : List Sv) (k : Nat) : Sb := fun i =>
  if i < vs.length then vs.getD (vs.length - 1 - i) (.v 0) else .v (i - vs.length + k)

/-- the renaming `ρ` as a substitution -/
def Sb.ren (ρ : Nat → Nat) : Sb := fun i => .v (ρ i)

/-- substitute in a level (a term in a level slot gives zero) -/
def Lvl.subst (σ : Sb) : Lvl → Lvl
  | .var i =>
    match σ i with
    | .v j => .var j
    | .l l => l
    | .t _ => .zero
  | .zero => .zero
  | .suc l => .suc (l.subst σ)
  | .max a b => .max (a.subst σ) (b.subst σ)

/-- substitute in a constraint -/
def Cstr.subst (σ : Sb) (c : Cstr) : Cstr :=
  ⟨c.l.subst σ, c.rel, c.m.subst σ⟩

mutual
/-- Substitute in a term. For a reference `ref i st`, a reference for slot `i`
is followed by the steps `st`. A reference with steps has no meaning at any
other value: the steps are then dropped, and a level in a term slot gives
its universe. Such terms are ill-typed; the choice keeps substitution
compositional. -/
def Tm.subst (σ : Sb) : Tm → Tm
  | .ref i st =>
    let st' := Step.substList σ st
    match σ i with
    | .v j => .ref j st'
    | .t (.ref j st0) => .ref j (st0 ++ st')
    | .t u => u
    | .l l => .U l
  | .U l => .U (l.subst σ)
  | .pi A B => .pi (A.subst σ) (B.subst σ.lift)
  | .lam b => .lam (b.subst σ.lift)
  | .app f a => .app (f.subst σ) (a.subst σ)
  | .sig A B => .sig (A.subst σ) (B.subst σ.lift)
  | .pair a b => .pair (a.subst σ) (b.subst σ)
  | .fst p => .fst (p.subst σ)
  | .snd p => .snd (p.subst σ)
  | .id A x y => .id (A.subst σ) (x.subst σ) (y.subst σ)
  | .refl a => .refl (a.subst σ)
  | .J A x C d y p => .J (A.subst σ) (x.subst σ) (C.subst σ) (d.subst σ) (y.subst σ)
      (p.subst σ)
  | .lpi A => .lpi (A.subst σ.lift)
  | .llam t => .llam (t.subst σ.lift)
  | .lapp t l => .lapp (t.subst σ) (l.subst σ)
  | .cpi c A => .cpi (c.subst σ) (A.subst σ.lift)
  | .letE A t b => .letE (A.subst σ) (t.subst σ) (b.subst σ.lift)
  | .con c as => .con c (Tm.substList σ as)
  | .split bs => .split (Br.substList σ bs)
  | .recT R fs => .recT (R.subst σ) (Fix.substList σ fs)
  | .new R as => .new (R.subst σ) (Tm.substList σ as)
  | .proj a k => .proj (a.subst σ) k

/-- `Tm.subst` on each term of a list -/
def Tm.substList (σ : Sb) : List Tm → List Tm
  | [] => []
  | t :: ts => t.subst σ :: Tm.substList σ ts

/-- substitute in an instance argument -/
def Arg.subst (σ : Sb) : Arg → Arg
  | .tm t => .tm (t.subst σ)
  | .lv l => .lv (l.subst σ)

/-- `Arg.subst` on each argument of a list -/
def Arg.substList (σ : Sb) : List Arg → List Arg
  | [] => []
  | a :: as => a.subst σ :: Arg.substList σ as

/-- substitute in the arguments of an instance step -/
def Step.subst (σ : Sb) : Step → Step
  | .mk as k => .mk (Arg.substList σ as) k

/-- `Step.subst` on each step of a list -/
def Step.substList (σ : Sb) : List Step → List Step
  | [] => []
  | s :: ss => s.subst σ :: Step.substList σ ss

/-- substitute in a fixed field -/
def Fix.subst (σ : Sb) : Fix → Fix
  | .mk k v => .mk k (v.subst σ)

/-- `Fix.subst` on each fixed field of a list -/
def Fix.substList (σ : Sb) : List Fix → List Fix
  | [] => []
  | f :: fs => f.subst σ :: Fix.substList σ fs

/-- substitute in a branch (under the variables it binds) -/
def Br.subst (σ : Sb) : Br → Br
  | .mk n b => .mk n (b.subst (σ.liftN n))

/-- `Br.subst` on each branch of a list -/
def Br.substList (σ : Sb) : List Br → List Br
  | [] => []
  | b :: bs => b.subst σ :: Br.substList σ bs
end

/-- instantiate the variable bound by `b` with `a` -/
def Tm.inst (b a : Tm) : Tm := b.subst (Sb.prepend [.t a] 0)

/-- instantiate the level variable bound by `b` with `l` -/
def Tm.instL (b : Tm) (l : Lvl) : Tm := b.subst (Sb.prepend [.l l] 0)

/-- remove the slot bound by a constraint product (it is never used by a term) -/
def Tm.unbind (b : Tm) : Tm := b.subst (Sb.prepend [.t (.U .zero)] 0)

/-- substitute in a telescope: each entry is under the earlier ones -/
def teleSubst (σ : Sb) : List Tm → List Tm
  | [] => []
  | A :: Θ => A.subst σ :: teleSubst σ.lift Θ

/-- substitute in a field (whose telescope `Δ` binds the indices) -/
def Field.subst (σ : Sb) : Field → Field
  | .arg A => .arg (A.subst σ)
  | .recur Δ es => .recur (teleSubst σ Δ) (es.map (·.subst (σ.liftN Δ.length)))

/-- substitute in the fields of a constructor: each is under the earlier ones -/
def fieldsSubst (σ : Sb) : List Field → List Field
  | [] => []
  | f :: fs => f.subst σ :: fieldsSubst σ.lift fs

/-- substitute in a constructor -/
def Ctor.subst (σ : Sb) (c : Ctor) : Ctor :=
  ⟨fieldsSubst σ c.fields, c.target.map (·.subst (σ.liftN c.fields.length))⟩

mutual
/-- substitute in an entry -/
def Entry.subst (σ : Sb) : Entry → Entry
  | .hyp A => .hyp (A.subst σ)
  | .defn A t => .defn (A.subst σ) (t.subst σ)
  | .lvl => .lvl
  | .cstr c => .cstr (c.subst σ)
  | .data ps ix l cs =>
    .data (teleSubst σ ps) (teleSubst (σ.liftN ps.length) ix) (l.subst σ)
      (cs.map (·.subst (σ.liftN (ps.length + 1))))
  | .seg k s => .seg k (Entry.substList σ s)

/-- substitute in a segment: each entry is under the earlier ones -/
def Entry.substList (σ : Sb) : List Entry → List Entry
  | [] => []
  | e :: es => e.subst σ :: Entry.substList σ.lift es
end

/-- rename the free variables of an entry -/
def Entry.rename (ρ : Nat → Nat) (e : Entry) : Entry := e.subst (Sb.ren ρ)

/-! ## Telescopes and spines -/

/-- the application of `f` to the arguments `as`, in order -/
def apps (f : Tm) : List Tm → Tm
  | [] => f
  | a :: as => apps (.app f a) as

/-- `n` abstractions around `b` -/
def lams : Nat → Tm → Tm
  | 0, b => b
  | n + 1, b => .lam (lams n b)

/-- the product over the telescope `Δ` -/
def piTele : List Tm → Tm → Tm
  | [], B => B
  | A :: Δ, B => .pi A (piTele Δ B)

/-- The variables of a telescope of length `n`, in declaration order, seen
under `k` further slots: `var (k + n - 1), …, var k`. -/
def vars (n k : Nat) : List Tm :=
  (List.range n).map fun j => .var (k + n - 1 - j)

end Unit.Kernel
