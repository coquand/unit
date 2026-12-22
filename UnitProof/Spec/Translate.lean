module

public import Unit.Units
public import UnitKernel

/-!
# The translation of checked programs to the kernel, as a relation

UnitProof/Spec/Translate.lean -- what a program of the checker (after the
filling pass) means in the kernel. Names become de Bruijn indices; each
declaration, binder, level variable and constraint takes one slot.

The translation is a relation, not a function: `TrE tb sc Γ e t` says that
the kernel term `t`, in the kernel context `Γ`, is a reading of the
expression `e`, in the scope `sc` (whose slots are those of `Γ`). It is not
determined by `e` where the kernel needs more than the syntax says:

* **Members of records by name.** The kernel projects the member at a
  position. The member `a.l` (and the derived member `R[ps].d` at `a`) reads
  as `proj t k` when `a` reads as `t`, the kernel types `t` at a record type
  `R[fs]`, and `l` is at position `k` in the record that `R` names. So the
  checker need not write the record type of an element in the term.
* **Binders.** The kernel types abstractions in the style of Curry: an
  abstraction, a branch or a field binds a hypothesis of any type, and the
  types of the hypotheses are what the members in the body are typed with.
  (A product binds its own domain.)

The correctness of the checker (`UnitProof/Spec/Statement.lean`) asks for
one reading of the program that is valid in the kernel.

The rest follows the earlier translation by functions (branch `certified`):

* **Constructors by name.** Every constructor name of the program has one
  position, the same in every data type, and each data type has a
  constructor at every position: its own where it declares that name, and
  elsewhere a dummy one, with more fields (all of the empty type the program
  starts with) than any real constructor has. A split has a branch at every
  position, an absurd one at the dummy positions.
* **Records with level parameters** are a module of the levels whose last
  member is the record of the rest; a record type must fix all the levels.
* **Instances** `module I = m` abbreviate their module expression; one that
  gives arguments is checked where it is declared, by an anonymous
  definition that refers to a member of it.
* Locks and directives take no slot.

## Main definitions

* `Unit.Spec.TrE`: the reading of an expression.
* `Unit.Spec.TrUnits`: the reading of a list of units as a segment.
* `Unit.Spec.TrProgram`: the reading of a program.
-/

@[expose] public section

namespace Unit.Spec

open Unit.Kernel

/-! ## Scopes and what is known of the declarations -/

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

/-- The constructors of the data types in scope, for each data type in
order: the name of each constructor, the positions of its recursive fields
and its number of fields. -/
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

/-- What is known of a module or a record: its members in order, with their
ids and names, whether each has a type, and what is known of those that are
modules or records. A member is found by its position. -/
inductive MInfo where
  /-- the members -/
  | mk (mems : List (String × String × Bool × Option MInfo))
  /-- a record whose first parameters are the level variables `lvs`: a module
  of those levels whose last member is the record of the rest (`inner`) -/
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

/-- What is known of the segment reached from a module by the steps `st`. A
record with level parameters is reached by the step to its record. -/
def MInfo.follow : MInfo → List Step → Option MInfo
  | info, [] => some info
  | .mk mems, .mk _ k :: st => do
    let (_, _, _, sub) ← mems[k]?
    (← sub).follow st
  | .lvRec lvs inner, .mk _ k :: st => if k == lvs.length then inner.follow st else none

/-- An instance `module I = m`: an abbreviation for the module expression,
read in the scope of depth `depth`. It takes no slot. -/
structure InstInfo where
  /-- the reference to the module, as `ref i st` -/
  ref : Tm
  /-- the arguments for the module, if the expression ends with them -/
  args : Option (List Kernel.Arg)
  /-- the depth of the scope of the declaration -/
  depth : Nat
  /-- what is known of the module -/
  info : MInfo

/-- what is known of the declarations in scope -/
structure Tab where
  /-- the data types -/
  dt : DataTab := []
  /-- the modules and records, by id -/
  mods : List (String × MInfo) := []
  /-- the instances, by id and name -/
  insts : List ((String × String) × InstInfo) := []
  /-- the names of all the constructors of the program -/
  ctors : List String := []
  /-- the number of fields of a dummy constructor -/
  dummy : Nat := 1

/-- What is known of the record (or module) a reference `ref i st` names:
the declaration at slot `i` of the scope, followed along `st`. -/
def Tab.segOf (tb : Tab) (sc : Scope) : Tm → Option MInfo
  | .ref i st => do
    let (id, _) ← sc[i]?
    let (_, info) ← tb.mods.find? (·.1 == id)
    info.follow st
  | _ => none

/-- shift the arguments of an instance by `n` slots -/
def shiftArgs (n : Nat) (as : List Kernel.Arg) : List Kernel.Arg :=
  match (Tm.ref 0 [.mk as 0]).shift n with
  | .ref _ [.mk as' _] => as'
  | _ => as

/-! ## Levels and constraints -/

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

/-! ## Helpers on expressions -/

/-- the abstractions around a term, and its body -/
def stripLams : Exp → List String × Exp
  | .lam x _ b => let (xs, e) := stripLams b; (x :: xs, e)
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

/-- the name of a branch -/
def _root_.Unit.Branch.name : Branch → String
  | .mk c _ _ _ => c

/-- The scope of a branch for a constructor with the recursive fields at
positions `recs`: the fields `xs`, then the recursive results, named as in
`rs` (or anonymous). -/
def branchScope (sc : Scope) (xs : List String) (rs : List RecR) (recs : List Nat) : Scope :=
  let rname (j : Nat) : String :=
    match rs.find? (fun | .mk j' _ _ _ => j' == Int.ofNat j) with
    | some (.mk _ _ _ y) => y
    | none => ""
  (recs.map rname).foldl Scope.bind (xs.foldl Scope.bind sc)

/-- the reference and the arguments of `new m`, where the module expression
reads as the slot `i`, the steps `st` and the arguments `as`: the levels of a
record with level parameters go to its module -/
def newRef (info : MInfo) (i : Nat) (st : List Step) (as : List Kernel.Arg) :
    Option (Tm × List Tm) := do
  let (st', as') ← match info with
    | .lvRec lvs _ => do
      let n := lvs.length
      let lvA := as.take n
      if lvA.length != n || !lvA.all (fun | .lv _ => true | _ => false) then none
      pure (st ++ [.mk lvA n], as.drop n)
    | _ => pure (st, as)
  let ts ← as'.mapM fun | .tm t => some t | .lv _ => none
  pure (.ref i st', ts)

/-- the level fixed for the level parameter `x` in the fixed fields `fs` -/
def fixedLevel (sc : Scope) (fs : List (String × Arg)) (x : String) : Option Kernel.Lvl :=
  match fs.lookup x with
  | some (.lv l) => trLv sc l
  | _ => none

/-- the positions of the recursive fields -/
def recPositions (fs : List Field) : List Nat :=
  (fs.zipIdx.filter fun (f, _) => match f with | .recur .. => true | _ => false).map (·.2)

/-- the id of the empty data type the translation puts first -/
def emptyId : String := "#Empty"

/-- the branch at the position of a dummy constructor: its first field is empty -/
def dummyBranch (nf : Nat) : Br := Br.mk nf (.app (.split []) (.var 0))

/-! ## Expressions -/

mutual

/-- The kernel term `t` in `Γ` is a reading of the expression `e` in the
scope `sc`, given what is known `tb` of the declarations in scope. -/
inductive TrE : Tab → Scope → Ctx → Exp → Tm → Prop where
  /-- a universe -/
  | U : trLv sc l = some l' → TrE tb sc Γ (.U l) (.U l')
  /-- a variable or a declaration -/
  | var : sc.find? x = some i → TrE tb sc Γ (.var x) (.ref i [])
  /-- application -/
  | app : TrE tb sc Γ a t → TrE tb sc Γ b u → TrE tb sc Γ (.app a b) (.app t u)
  /-- abstraction, binding a hypothesis of some type `A`. The kernel's
  abstraction is untyped: the written domain `d` is not translated (the
  checker checks that it is convertible to the domain of the product). -/
  | lam : TrE tb (sc.bind x) (.hyp A :: Γ) b t → TrE tb sc Γ (.lam x d b) (.lam t)
  /-- product -/
  | pi : TrE tb sc Γ a A → TrE tb (sc.bind x) (.hyp A :: Γ) b B →
      TrE tb sc Γ (.pi x a b) (.pi A B)
  /-- sum -/
  | sig : TrE tb sc Γ a A → TrE tb (sc.bind x) (.hyp A :: Γ) b B →
      TrE tb sc Γ (.sig x a b) (.sig A B)
  /-- pair -/
  | pair : TrE tb sc Γ a t → TrE tb sc Γ b u → TrE tb sc Γ (.pair a b) (.pair t u)
  /-- first projection -/
  | fst : TrE tb sc Γ a t → TrE tb sc Γ (.fst a) (.fst t)
  /-- second projection -/
  | snd : TrE tb sc Γ a t → TrE tb sc Γ (.snd a) (.snd t)
  /-- identity type -/
  | idT : TrE tb sc Γ a A → TrE tb sc Γ x t → TrE tb sc Γ y u →
      TrE tb sc Γ (.idT a x y) (.id A t u)
  /-- reflexivity -/
  | refl : TrE tb sc Γ a t → TrE tb sc Γ (.refl a) (.refl t)
  /-- path induction -/
  | idJ : TrE tb sc Γ a A → TrE tb sc Γ x t → TrE tb sc Γ c C → TrE tb sc Γ d D →
      TrE tb sc Γ y u → TrE tb sc Γ p q → TrE tb sc Γ (.idJ a x c d y p) (.J A t C D u q)
  /-- level product -/
  | lpi : TrE tb (sc.bind x) (.lvl :: Γ) a A → TrE tb sc Γ (.lpi x a) (.lpi A)
  /-- level abstraction -/
  | llam : TrE tb (sc.bind x) (.lvl :: Γ) a t → TrE tb sc Γ (.llam x a) (.llam t)
  /-- level application -/
  | lapp : TrE tb sc Γ a t → trLv sc l = some l' → TrE tb sc Γ (.lapp a l) (.lapp t l')
  /-- constraint products, one slot for each constraint -/
  | cpi : TrCpi tb sc Γ cs a t → TrE tb sc Γ (.cpi cs a) t
  /-- local definitions, a let for each -/
  | letE : TrLets tb sc Γ us.toList b t → TrE tb sc Γ (.letE (.mk us idx) b) t
  /-- a constructor, at its position -/
  | con : tb.dt.conPos? c = some n → as.length < tb.dummy → TrEs tb sc Γ as ts →
      TrE tb sc Γ (.con c as) (.con n ts)
  /-- A split on a data type: a branch at every position of a constructor,
  for the data type whose constructors are the names of the branches. -/
  | split : tb.dt.forSplit? (bs.map Branch.name) = some cs → TrBrs tb sc Γ bs cs brs →
      TrE tb sc Γ (.split o k bs on) (.split brs)
  /-- A split on an element of a record: an abstraction over the element
  (a hypothesis of the record type `R[fs]`) whose body has the variables of
  the fields replaced by the projections of the element. -/
  | splitRec : tb.segOf sc R = some info → ls.mapM (fun l => (info.fieldPos? l).map (·.1)) = some ks →
      xs.length = ls.length → Δ.length = xs.length →
      TrE tb (xs.foldl Scope.bind (sc.bind "")) (Ctx.extend (.hyp (.recT R fs) :: Γ) (hyps Δ)) b t →
      TrE tb sc Γ (.split o k [.mk c xs rs b] (.record ls))
        (.lam (t.subst (Sb.prepend (ks.map fun k => Sv.t (.proj (.var 0) k)) 0)))
  /-- a member of a module, through instances -/
  | acc : TrM tb sc Γ m i st as? info → info.member? x = some (k, msub) →
      TrE tb sc Γ (.acc m x) (.ref i (st ++ [.mk (as?.getD []) k]))
  /-- a record type, with some fields fixed -/
  | segT : TrM tb sc Γ m i st none (.mk mems) → TrFixes tb sc Γ (.mk mems) fs fixes →
      TrE tb sc Γ (.segT m fs) (.recT (.ref i st) fixes)
  /-- a record type with level parameters: every level is fixed, and is the
  argument of the module of the record -/
  | segTLv : TrM tb sc Γ m i st none (.lvRec lvs inner) →
      lvs.mapM (fixedLevel sc fs) = some ls →
      TrFixes tb sc Γ inner (fs.filter fun (x, _) => !lvs.contains x) fixes →
      TrE tb sc Γ (.segT m fs) (.recT (.ref i (st ++ [.mk (ls.map .lv) lvs.length])) fixes)
  /-- an element of a record -/
  | new : TrM tb sc Γ m i st as? info → newRef info i st (as?.getD []) = some (R, ts) →
      TrE tb sc Γ (.new m) (.new R ts)
  /-- A member of an element of a record: the position of the member in the
  record of a type of the element. -/
  | proj : TrE tb sc Γ a t → HasType Γ t (.recT R fs) → tb.segOf sc R = some info →
      info.fieldPos? l = some (k, msub) → TrE tb sc Γ (.proj a l) (.proj t k)
  /-- a derived member of an element of a record, as a member -/
  | mem : TrE tb sc Γ a t → HasType Γ t (.recT R fs) → tb.segOf sc R = some info →
      info.fieldPos? l = some (k, msub) → TrE tb sc Γ (.mem m as l a) (.proj t k)

/-- a list of expressions, read in the same scope -/
inductive TrEs : Tab → Scope → Ctx → List Exp → List Tm → Prop where
  /-- none -/
  | nil : TrEs tb sc Γ [] []
  /-- one more -/
  | cons : TrE tb sc Γ e t → TrEs tb sc Γ es ts → TrEs tb sc Γ (e :: es) (t :: ts)

/-- an argument of an instance -/
inductive TrArg : Tab → Scope → Ctx → Arg → Kernel.Arg → Prop where
  /-- a term -/
  | tm : TrE tb sc Γ e t → TrArg tb sc Γ (.tm e) (.tm t)
  /-- a level -/
  | lv : trLv sc l = some l' → TrArg tb sc Γ (.lv l) (.lv l')

/-- the arguments of an instance -/
inductive TrArgs : Tab → Scope → Ctx → List Arg → List Kernel.Arg → Prop where
  /-- none -/
  | nil : TrArgs tb sc Γ [] []
  /-- one more -/
  | cons : TrArg tb sc Γ a a' → TrArgs tb sc Γ as as' → TrArgs tb sc Γ (a :: as) (a' :: as')

/-- A module expression reads as the slot `i` of a module and the steps
`st` to the segment it names, with the arguments `as?` it is given last
(none if it does not end with arguments), and what is known of it. -/
inductive TrM : Tab → Scope → Ctx → MExp → Nat → List Step → Option (List Kernel.Arg) →
    MInfo → Prop where
  /-- a module or a record in scope -/
  | var : sc.find? x = some i → sc[i]? = some (d0, y) → tb.mods.find? (·.1 == d0) = some (d1, info) →
      TrM tb sc Γ (.var x) i [] none info
  /-- an instance, the module expression it abbreviates -/
  | inst : sc.find? x = none → tb.insts.find? (fun ((a, b), _) => a == x || b == x) = some (n, ii) →
      ii.ref.shift (sc.length - ii.depth) = .ref i st →
      TrM tb sc Γ (.var x) i st (ii.args.map (shiftArgs (sc.length - ii.depth))) ii.info
  /-- a member that is a module or a record -/
  | sub : TrM tb sc Γ m i st as? info → info.member? x = some (k, some msub) →
      TrM tb sc Γ (.sub m x) i (st ++ [.mk (as?.getD []) k]) none msub
  /-- arguments -/
  | app : TrM tb sc Γ m i st none info → TrArgs tb sc Γ as as' →
      TrM tb sc Γ (.app m as) i st (some as') info

/-- the fixed fields of a record type, at their positions in the record -/
inductive TrFixes : Tab → Scope → Ctx → MInfo → List (String × Arg) → List Fix → Prop where
  /-- none -/
  | nil : TrFixes tb sc Γ info [] []
  /-- one more -/
  | cons : info.member? x = some (k, msub) → TrE tb sc Γ v t → TrFixes tb sc Γ info fs fixes →
      TrFixes tb sc Γ info ((x, .tm v) :: fs) (.mk k t :: fixes)

/-- constraint products: each constraint takes one slot -/
inductive TrCpi : Tab → Scope → Ctx → List Cs → Exp → Tm → Prop where
  /-- the body -/
  | nil : TrE tb sc Γ a t → TrCpi tb sc Γ [] a t
  /-- one more constraint -/
  | cons : trCs sc c = some k → TrCpi tb sc.anon (.cstr k :: Γ) cs a t →
      TrCpi tb sc Γ (c :: cs) a (.cpi k t)

/-- local definitions, one after the other, a let for each, around the body `b` -/
inductive TrLets : Tab → Scope → Ctx → List Decl → Exp → Tm → Prop where
  /-- the body -/
  | nil : TrE tb sc Γ b t → TrLets tb sc Γ [] b t
  /-- one more definition -/
  | defn : TrE tb sc Γ a A → TrE tb sc Γ u v →
      TrLets tb ((i, x) :: sc) (.defn A v :: Γ) rest b t →
      TrLets tb sc Γ (.defn i x a u :: rest) b (.letE A v t)

/-- The branches of a split, one at each position of a constructor of its
data type: the branch for each real constructor binds its fields and its
recursive results (hypotheses of some types `Δ`); an absurd one for each
dummy constructor. -/
inductive TrBrs : Tab → Scope → Ctx → List Branch → List (String × List Nat × Nat) →
    List Br → Prop where
  /-- none -/
  | nil : TrBrs tb sc Γ bs [] []
  /-- a dummy constructor -/
  | dummy : TrBrs tb sc Γ bs cs brs →
      TrBrs tb sc Γ bs (("", recs, nf) :: cs) (dummyBranch nf :: brs)
  /-- a real constructor -/
  | real : c ≠ "" → bs.find? (·.name == c) = some (.mk c' xs rs b) → xs.length = nf →
      Δ.length = nf + recs.length →
      TrE tb (branchScope sc xs rs recs) (Ctx.extend Γ (hyps Δ)) b t →
      TrBrs tb sc Γ bs cs brs →
      TrBrs tb sc Γ bs ((c, recs, nf) :: cs) (Br.mk (nf + recs.length) t :: brs)

end

/-! ## Data types -/

/-- a telescope, each type in the scope of the earlier ones; the scope and the
context after it -/
inductive TrTele : Tab → Scope → Ctx → List (String × Exp) → List Tm → Scope → Ctx → Prop where
  /-- empty -/
  | nil : TrTele tb sc Γ [] [] sc Γ
  /-- one more type -/
  | cons : TrE tb sc Γ a A → TrTele tb (sc.bind x) (.hyp A :: Γ) ds As sc' Γ' →
      TrTele tb sc Γ ((x, a) :: ds) (A :: As) sc' Γ'

/-- Whether the parameters `ps` of a recursive field are the parameters of
the data type, in the scope `sc` of the field (the data type at slot
`np + j + n`, its parameters below it). -/
def paramsOk (sc : Scope) (np j n : Nat) (ps : List Exp) : Bool :=
  ps.length == np && (List.range np).all fun p =>
    match ps[p]? with
    | some (.var y) => sc.find? y == some (np - 1 - p + j + n)
    | _ => false

/-- The field `e` at position `j` of a constructor of the data type at slot
`np + j` (its parameters below it): a recursive field `(Δ) -> D ps es`, or a
field in which `D` does not occur. -/
inductive TrField : Tab → Scope → Ctx → Nat → Nat → Exp → Field → Prop where
  /-- a recursive field -/
  | recur : allPis e = (ds, c) → spineE c = (.var v, args) →
      TrTele tb sc Γ ds Δ sc' Γ' → sc'.find? v = some (np + j + Δ.length) →
      paramsOk sc' np j Δ.length (args.take np) = true → TrEs tb sc' Γ' (args.drop np) es →
      TrField tb sc Γ np j e (.recur Δ es)
  /-- another field -/
  | arg : TrE tb sc Γ e A → TrField tb sc Γ np j e (.arg A)

/-- the fields of a constructor, from position `j`, each binding a
hypothesis of some type; the scope and the context after them -/
inductive TrFields : Tab → Nat → Nat → Scope → Ctx → List (String × Exp) → List Field →
    Scope → Ctx → Prop where
  /-- none -/
  | nil : TrFields tb np j sc Γ [] [] sc Γ
  /-- one more field -/
  | cons : TrField tb sc Γ np j e f →
      TrFields tb np (j + 1) (sc.bind x) (.hyp A :: Γ) fs rest sc' Γ' →
      TrFields tb np j sc Γ ((x, e) :: fs) (f :: rest) sc' Γ'

/-- the constructors of a data type with `np` parameters, in the scope of
the data type and its parameters -/
inductive TrLabels : Tab → Nat → Scope → Ctx → List Label → List (String × Ctor) → Prop where
  /-- none -/
  | nil : TrLabels tb np sc Γ [] []
  /-- one more -/
  | cons : TrFields tb np 0 sc Γ tel fs scF ΓF → TrEs tb scF ΓF es tgt →
      TrLabels tb np sc Γ ls cs →
      TrLabels tb np sc Γ (.mk c tel es :: ls) ((c, Ctor.mk fs tgt) :: cs)

/-- The kernel data type of the constructors `cs`: one constructor at each
position of a constructor name of the program, a dummy one where the data
type has none; and the constructors for the table. `e` is the slot of the
empty data type in the scope of the constructors. -/
def dataEntry (tb : Tab) (ps ix : List Tm) (l : Kernel.Lvl) (cs : List (String × Ctor)) (e : Nat) :
    Option (Entry × List (String × List Nat × Nat)) := do
  let dummy : Ctor := Ctor.mk ((List.range tb.dummy).map fun j => .arg (.var (e + j)))
    (ix.map fun _ => .app (.split []) (.var 0))
  if !(cs.all fun (c, _) => tb.ctors.contains c) then none
  let all := tb.ctors.map fun g => match cs.find? (·.1 == g) with
    | some (_, k) => (g, k)
    | none => ("", dummy)
  pure (.data ps ix l (all.map (·.2)),
    all.map fun (c, k) => (c, recPositions k.fields, k.fields.length))

/-- A definition `i`/`x` of type `a` whose body `b` is a sum under
abstractions over the parameters and the indices: a data type. -/
inductive TrData : Tab → Scope → Ctx → String → String → Exp → Exp →
    Entry → List (String × List Nat × Nat) → Prop where
  /-- the data type -/
  | mk : stripLams b = (lnames, .sum o ixs labels) → ixs.length ≤ lnames.length →
      stripPis lnames.length a = some (ds, .U lv) →
      TrTele tb sc Γ (ds.take (lnames.length - ixs.length)) ps scP ΓP →
      TrTele tb scP ΓP (ds.drop (lnames.length - ixs.length)) ix scI ΓI →
      trLv sc lv = some l → trLv scI lv = some (l.shift lnames.length) →
      TrLabels tb (lnames.length - ixs.length)
        ((lnames.take (lnames.length - ixs.length)).foldl Scope.bind ((i, x) :: sc))
        (ctorCtx Γ ps ix l) labels cs →
      ((lnames.take (lnames.length - ixs.length)).foldl Scope.bind ((i, x) :: sc)).find? emptyId
        = some e →
      dataEntry tb ps ix l cs e = some (ent, tab) →
      TrData tb sc Γ i x a b ent tab

/-! ## Units and programs -/

/-- the entry of a module or a record, and what is known of it: a record
whose first parameters are levels (and with no other level variables) is a
module of the levels whose last member is the record -/
def segEntry (k : SegKind) (sb : Segment) (mems : List (String × String × Bool × Option MInfo)) :
    Entry × MInfo :=
  let isLvl : Entry → Bool := fun | .lvl => true | _ => false
  let nL := (sb.takeWhile isLvl).length
  match k with
  | .record _ =>
    if nL > 0 && !(sb.drop nL).any isLvl then
      (Entry.seg .module (sb.take nL ++ [Entry.seg .record (sb.drop nL)]),
        MInfo.lvRec ((mems.take nL).map (·.2.1)) (.mk (mems.drop nL)))
    else (Entry.seg .record sb, .mk mems)
  | .module => (Entry.seg .module sb, .mk mems)

/-- the members of a translated segment, with what is known of them -/
def segMembers (tb : Tab) (sb : Segment) (scb : Scope) : List (String × String × Bool × Option MInfo) :=
  let typed := sb.map fun | .hyp _ | .defn .. | .data .. => true | _ => false
  ((scb.take sb.length).reverse.zip typed).map fun ((a, b), ty) =>
    (a, b, ty, (tb.mods.find? fun (p : String × MInfo) => p.1 == a).map (·.2))

/-- The units `us`, after the scope `sc` and the context `Γ` (with what is
known `tb`), read as the segment `s`; the scope and what is known after
them. -/
inductive TrUnits : Tab → Scope → Ctx → List Decl → Segment → Scope → Tab → Prop where
  /-- no units -/
  | nil : TrUnits tb sc Γ [] [] sc tb
  /-- a parameter -/
  | par : TrE tb sc Γ a A → TrUnits tb ((i, x) :: sc) (.hyp A :: Γ) us s sc' tb' →
      TrUnits tb sc Γ (.par i x a :: us) (.hyp A :: s) sc' tb'
  /-- a definition -/
  | defn : TrE tb sc Γ a A → TrE tb sc Γ b t →
      TrUnits tb ((i, x) :: sc) (.defn A t :: Γ) us s sc' tb' →
      TrUnits tb sc Γ (.defn i x a b :: us) (.defn A t :: s) sc' tb'
  /-- a data type -/
  | data : TrData tb sc Γ i x a b e cs →
      TrUnits { tb with dt := cs :: tb.dt } ((i, x) :: sc) (e :: Γ) us s sc' tb' →
      TrUnits tb sc Γ (.defn i x a b :: us) (e :: s) sc' tb'
  /-- a level variable -/
  | lvl : TrUnits tb (sc.bind x) (.lvl :: Γ) us s sc' tb' →
      TrUnits tb sc Γ (.lvl x :: us) (.lvl :: s) sc' tb'
  /-- constraints, one slot each -/
  | cstrNil : TrUnits tb sc Γ us s sc' tb' → TrUnits tb sc Γ (.cstr [] :: us) s sc' tb'
  /-- one more constraint -/
  | cstrCons : trCs sc c = some k →
      TrUnits tb sc.anon (.cstr k :: Γ) (.cstr cs :: us) s sc' tb' →
      TrUnits tb sc Γ (.cstr (c :: cs) :: us) (.cstr k :: s) sc' tb'
  /-- a module or a record -/
  | mod : TrUnits tb sc Γ body sb scb tbb →
      segEntry k sb (segMembers tbb sb scb) = (e, info) →
      TrUnits { tb with dt := tbb.dt, mods := (i, info) :: tb.mods } ((i, x) :: sc) (e :: Γ)
        us s sc' tb' →
      TrUnits tb sc Γ (.mod i x k body items :: us) (e :: s) sc' tb'
  /-- an instance that abbreviates a module (no arguments, no steps) -/
  | instAbbrev : TrM tb sc Γ m j [] none info →
      TrUnits { tb with insts := ((i, x), ⟨.ref j [], none, sc.length, info⟩) :: tb.insts }
        sc Γ us s sc' tb' →
      TrUnits tb sc Γ (.inst i x m :: us) s sc' tb'
  /-- An instance with arguments or steps: checked where it is declared, by
  an anonymous definition that refers to a member of it. -/
  | inst : TrM tb sc Γ m j st as? info → (as?.isSome || !st.isEmpty) = true →
      info.typed? = some k →
      TrUnits { tb with insts := ((i, x), ⟨.ref j st, as?, sc.length, info⟩) :: tb.insts }
        sc.anon (.defn (.U (.suc .zero))
          (.app (.lam (.U .zero)) (.ref j (st ++ [.mk (as?.getD []) k]))) :: Γ) us s sc' tb' →
      TrUnits tb sc Γ (.inst i x m :: us)
        (.defn (.U (.suc .zero)) (.app (.lam (.U .zero)) (.ref j (st ++ [.mk (as?.getD []) k]))) :: s)
        sc' tb'
  /-- a lock takes no slot -/
  | lock : TrUnits tb sc Γ us s sc' tb' → TrUnits tb sc Γ (.lock ids :: us) s sc' tb'
  /-- a directive takes no slot -/
  | dir : TrUnits tb sc Γ us s sc' tb' → TrUnits tb sc Γ (.dir d :: us) s sc' tb'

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

/-- the bound on the nesting of modules for `ctorsOf` -/
def nestBound : Nat := 100000

/-- What is known at the start of a program: the names of all its
constructors, and dummy constructors with more fields than any real one. -/
def initTab (us : List Decl) : Tab :=
  let cs := ctorsOf nestBound us
  let names := cs.foldl (fun acc (c, _) => if acc.contains c then acc else acc ++ [c]) []
  let m := cs.foldl (fun acc (_, k) => max acc k) 0
  { ctors := names, dummy := 2 * m + 1 }

/-- The kernel program `prog` is a reading of the units `us`: an empty data
type, then the reading of the units. -/
def TrProgram (us : List Decl) (prog : Segment) : Prop :=
  ∃ s sc' tb', TrUnits (initTab us) [(emptyId, emptyId)] [.data [] [] .zero []] us s sc' tb' ∧
    prog = .data [] [] .zero [] :: s

end Unit.Spec
