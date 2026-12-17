module

public import Unit.Eval
public import Unit.Pretty

/-!
# Reduction and conversion

Unit/Conv.lean -- weak head reduction under a lock strategy, conversion,
read-back and printing (port of sections 4-7 of Seg.hs).

## Main definitions

* `whnfC`, `whnf`, `whnfFolded`: weak head normal form, unfolding the
  definitions that are not locked (or none).
* `blockingRef`, `unfold1`, `headStep`: opening one blocking definition at a
  time, the later one first when both sides are blocked.
* `CC`: the conversion context (fresh variables, level theory, locks, ranks).
* `eqVal`: structural equality without reduction.
* `conv`: conversion, by names first (`convNames`, `sameDef`), then by
  stepwise unfolding (`compareBy`) and structural comparison with eta
  (`conv'`, `convRest`).
* `rb`: read-back of a value to a term, for diagnostics and `#normal`.
-/

@[expose] public section

namespace Unit

/-- the locked definitions, by id: weak head reduction does not unfold them -/
abbrev Locks := Std.HashSet String

/-- the id of a definition, or the empty string for any other declaration -/
def defId : Decl → String
  | .defn i .. => i
  | _ => ""

------------------------------------------------------------------------
-- Diagnostics: how often definitions are opened (--unfolds, --opened)

/-- whether to count how often each definition is unfolded (`--unfolds`) -/
initialize unfoldOn : IO.Ref Bool ← IO.mkRef false
/-- the number of unfoldings of each definition, by id -/
initialize unfoldCount : IO.Ref (Std.HashMap String Nat) ← IO.mkRef {}
/-- whether to count how conversion checks succeed (`--opened`) -/
initialize convOn : IO.Ref Bool ← IO.mkRef false
/-- the conversion successes: by strict equality, by the same definition, and by comparison after reduction -/
initialize convCount : IO.Ref (Nat × Nat × Nat) ← IO.mkRef (0, 0, 0)

/-- implementation of `countUnfold`: record an unfolding of `i` when counting is on -/
@[noinline] unsafe def countUnfoldImpl {α : Type} (i : String) (x : α) : α :=
  unsafeBaseIO do
    if ← unfoldOn.get then
      unfoldCount.modify fun m => m.insert i ((m.getD i 0) + 1)
    pure x

/-- the value `x`, recording (as a side effect) an unfolding of definition `i` -/
@[implemented_by countUnfoldImpl] def countUnfold {α : Type} (_i : String) (x : α) : α := x

/-- implementation of `countConv`: record a conversion success of kind `k` when counting is on -/
@[noinline] unsafe def countConvImpl (k : Nat) (b : Bool) : Bool :=
  unsafeBaseIO do
    if ← convOn.get then
      convCount.modify fun (x, y, z) =>
        if k == 0 then (x + 1, y, z) else if k == 1 then (x, y + 1, z) else (x, y, z + 1)
    pure b

/-- the result `b`, recording (as a side effect) a conversion success of kind `k` (0: strict, 1: same definition, 2: by reduction) -/
@[implemented_by countConvImpl] def countConv (_k : Nat) (b : Bool) : Bool := b



------------------------------------------------------------------------
-- Weak head normal form

mutual
/-- weak head normal form, unfolding the definitions that `u` selects -/
def whnfC (fuel : Nat) (c : Bool) (u : String → Bool) (v : Val) : Val :=
  match fuel with
  | 0 => .err "out of fuel"
  | fuel + 1 =>
    match v with
    | .ref r e =>
      if u (defId r) && !overBudget v then
        let w := unfoldRef fuel r e
        whnfC fuel c u (if c && !isDataDef r then countUnfold (defId r) w else w)
      else v
    | .app f a =>
      match whnfC fuel c u f with
      | f'@(.split _ _ k is _ _ on) =>
        if (is.length : Int) < k then whnfC fuel c u (vapp fuel f' a)
        else match on with
          | .record _ => whnfC fuel c u (vapp fuel f' a)
          | _ =>
            match whnfC fuel c u a with
            | a'@(.con ..) => if overBudget f' then .app f' a' else whnfC fuel c u (vapp fuel f' a')
            | a' => if (recordFields a').isSome && !overBudget f' then whnfC fuel c u (vapp fuel f' a')
              else .app f' a'
      | .lam _ x b r => whnfC fuel c u (capp fuel x b r a)
      | f' => .app f' a
    | .fst p =>
      match whnfC fuel c u p with
      | .pair a _ => whnfC fuel c u a
      | p' => vfst p'
    | .snd p =>
      match whnfC fuel c u p with
      | .pair _ b => whnfC fuel c u b
      | p' => vsnd p'
    | .proj p l =>
      match whnfC fuel c u p with
      | i@(.inst ..) => whnfC fuel c u (vproj fuel i l)
      | w@(.vvar ..) =>
        match vproj fuel w l with
        | .proj .. => .proj w l
        | a => whnfC fuel c u a
      | p' => vproj fuel p' l
    | .lapp t l =>
      match whnfC fuel c u t with
      | .llam x b r => whnfC fuel c u (lcapp fuel x b r l)
      | t' => .lapp t' l
    | .idJ a x m d y p =>
      match whnfC fuel c u p with
      | .refl _ => whnfC fuel c u d
      | p' => .idJ a x m d y p'
    | .err msg => sig msg v
    | _ => v
  end

/-- weak head normal form unfolding the definitions that `u` selects, counting unfoldings -/
def whnfP (fuel : Nat) (u : String → Bool) (v : Val) : Val := whnfC fuel true u v

/-- weak head normal form without unfolding any definition -/
def whnfFolded (fuel : Nat) (v : Val) : Val := whnfP fuel (fun _ => false) v

/-- weak head normal form unfolding every definition except the locked ones -/
def whnf (fuel : Nat) (s : Locks) (v : Val) : Val := whnfP fuel (fun i => !s.contains i) v

/-- the definition blocking a value in folded weak head normal form -/
def blockingRef (s : Locks) (v : Val) : Option Decl :=
  match v with
  | .ref r _ => if !s.contains (defId r) then some r else none
  | .app f a =>
    match f with
    | .split .. => if saturated f then blockingRef s a else blockingRef s f
    | _ => blockingRef s f
  | .fst p => blockingRef s p
  | .snd p => blockingRef s p
  | .proj p _ => blockingRef s p
  | .lapp p _ => blockingRef s p
  | .idJ _ _ _ _ _ p => blockingRef s p
  | _ => none

/-- open the blocking definition (one delta step), then the beta steps this
exposes -/
def unfold1 (fuel : Nat) (s : Locks) (v0 : Val) : Val :=
  let rec go (v : Val) : Val :=
    match v with
    | .ref r e =>
      if !s.contains (defId r) then
        let w := unfoldRef fuel r e
        if isDataDef r then w else countUnfold (defId r) w
      else v
    | .app f a =>
      match f with
      | .split .. => if saturated f then .app f (go a) else .app (go f) a
      | _ => .app (go f) a
    | .fst p => .fst (go p)
    | .snd p => .snd (go p)
    | .proj p l => .proj (go p) l
    | .lapp p l => .lapp (go p) l
    | .idJ a x c d y p => .idJ a x c d y (go p)
    | _ => v
  whnfFolded fuel (go v0)

------------------------------------------------------------------------
-- Conversion

/-- the conversion context -/
structure CC where
  /-- the next fresh generic variable index -/
  k : Int
  /-- the theory of universe levels (level variables and constraints) -/
  th : Theory
  /-- the locked definitions -/
  s : Locks
  /-- the position of each definition in the program: a definition mentions only definitions of smaller rank -/
  rank : Std.HashMap String Nat
  /-- whether definitions may be opened (false when writing a value back as a term) -/
  opn : Bool

/-- whether a binder name carries a code id (marked by `\x01`), so that equal names mean equal bodies -/
def hasCodeId (x : String) : Bool := x.contains '\x01'

/-- an elimination in the spine of a neutral value -/
inductive Elim where
  /-- application to an argument -/
  | app (v : Val)
  /-- first projection -/
  | fst
  /-- second projection -/
  | snd
  /-- projection of a named field -/
  | proj (l : String)
  /-- application to a level -/
  | lapp (l : Lvl)

/-- split a value into its head and its spine of eliminations (prepended to `es`) -/
def spineE (v : Val) (es : List Elim) : Val × List Elim :=
  match v with
  | .app f a => spineE f (.app a :: es)
  | .fst p => spineE p (.fst :: es)
  | .snd p => spineE p (.snd :: es)
  | .proj p l => spineE p (.proj l :: es)
  | .lapp p l => spineE p (.lapp l :: es)
  | _ => (v, es)

mutual
/-- structural equality of values: no reduction, no unfolding -/
def eqVal (fuel : Nat) (u v : Val) : Bool :=
  match fuel with
  | 0 => sig "out of fuel" false
  | fuel + 1 =>
    if same u v then true else
    match u, v with
    | .U l, .U m => l == m
    | .gen i, .gen j => i == j
    | .lvl l, .lvl m => l == m
    | .const i d, .const j e => i == j && eqVals fuel d e
    | .vvar x _ _, .vvar y _ _ => x == y
    | .ref u r, .ref u' r' => defId u == defId u' && eqEnvs fuel r r'
    | .app a b, .app a' b' => eqVal fuel a a' && eqVal fuel b b'
    | .lam _ x _ r, .lam _ y _ r' => x == y && hasCodeId x && eqEnvs fuel r r'
    | .pi a x _ r, .pi b y _ r' => eqVal fuel a b && x == y && hasCodeId x && eqEnvs fuel r r'
    | .sig a x _ r, .sig b y _ r' => eqVal fuel a b && x == y && hasCodeId x && eqEnvs fuel r r'
    | .con c as, .con d bs => c == d && eqVals fuel as bs
    | .sum t d _ _ _, .sum t' d' _ _ _ => t == t' && eqVals fuel d d'
    | .split t d _ is _ _ _, .split t' d' _ is' _ _ _ => t == t' && eqVals fuel d d' && eqVals fuel is is'
    | .pair a b, .pair a' b' => eqVal fuel a a' && eqVal fuel b b'
    | .fst a, .fst b => eqVal fuel a b
    | .snd a, .snd b => eqVal fuel a b
    | .proj a l, .proj b m => l == m && eqVal fuel a b
    | .idT a x y, .idT b x' y' => eqVal fuel a b && eqVal fuel x x' && eqVal fuel y y'
    | .refl a, .refl b => eqVal fuel a b
    | .idJ a b c d e f, .idJ a' b' c' d' e' f' =>
      eqVals fuel [a, b, c, d, e, f] [a', b', c', d', e', f']
    | .lpi x _ r, .lpi y _ r' => x == y && hasCodeId x && eqEnvs fuel r r'
    | .llam x _ r, .llam y _ r' => x == y && hasCodeId x && eqEnvs fuel r r'
    | .lapp a l, .lapp b m => l == m && eqVal fuel a b
    | .cpi cs a, .cpi ds b => cs == ds && eqVal fuel a b
    | .segT m fs, .segT n gs =>
      m.id == n.id && eqVals fuel m.dyn n.dyn && fs.map (·.1) == gs.map (·.1)
        && eqVals fuel (fs.map (·.2)) (gs.map (·.2))
    | .inst m r, .inst n r' =>
      m.id == n.id && eqVals fuel m.dyn n.dyn
        && (paramNames m.units).all fun x => eqVal fuel (lookupDyn r x) (lookupDyn r' x)
    | .err msg, _ => sig msg false
    | _, .err msg => sig msg false
    | _, _ => false

/-- pointwise structural equality of lists of values -/
def eqVals (fuel : Nat) (as bs : List Val) : Bool :=
  match fuel with
  | 0 => sig "out of fuel" false
  | fuel + 1 =>
    match as, bs with
    | [], [] => true
    | a :: as, b :: bs => eqVal fuel a b && eqVals fuel as bs
    | _, _ => false

/-- structural equality of the dynamic parts of two environments -/
def eqEnvs (fuel : Nat) (r s : Env) : Bool :=
  match fuel with
  | 0 => sig "out of fuel" false
  | fuel + 1 =>
    if same r s then true else
    eqDyn fuel (dynOf r) (dynOf s)

/-- structural equality of two dynamic parts: the same names, bound to
structurally equal values -/
def eqDyn (fuel : Nat) (as bs : List (String × Val)) : Bool :=
  match fuel with
  | 0 => sig "out of fuel" false
  | fuel + 1 =>
    match as, bs with
    | [], [] => true
    | (x, v) :: vs, (y, w) :: ws => x == y && eqVal fuel v w && eqDyn fuel vs ws
    | _, _ => false
  end

/-- in a comparison of two values in folded weak head normal form: open the
head that blocks, and when both are blocked, the later one -/
def headStep (fuel : Nat) (c : CC) (u v : Val) : Option (Val × Val) :=
  if !c.opn then none else
  let s := c.s
  let rank := fun (r : Decl) => c.rank.get? (defId r)
  match blockingRef s u, blockingRef s v with
  | none, none => none
  | some _, none => some (whnf fuel s u, v)
  | none, some _ => some (u, whnf fuel s v)
  | some a, some b =>
    match rank a, rank b with
    | some i, some j =>
      if i > j then some (unfold1 fuel s u, v)
      else if j > i then some (u, unfold1 fuel s v)
      else some (unfold1 fuel s u, unfold1 fuel s v)
    | _, _ => some (unfold1 fuel s u, unfold1 fuel s v)

/-- a comparison, once the names have been tried: the beta steps, then one
head step at a time, with strict equality after each; when no head is
blocked, the given comparison of the outer forms -/
def compareBy (fuel : Nat) (c : CC) (structural : Val → Val → Bool) (u v : Val) : Bool :=
  let u1 := whnfFolded fuel u
  let v1 := whnfFolded fuel v
  -- one head step at a time; each step consumes one unit of fuel
  let rec step (fuel : Nat) (u v : Val) : Bool :=
    match fuel with
    | 0 => sig "out of fuel" false
    | fuel + 1 =>
      if overBudget u then false else
      match headStep fuel c u v with
      | some (u2, v2) => if eqVal fuel u2 v2 then countConv 0 true else step fuel u2 v2
      | none => structural u v
  if (!same u u1 || !same v v1) && eqVal fuel u1 v1 then countConv 0 true
  else step fuel u1 v1

/-- whether two lists of level constraints are equivalent over the theory: each implies the other -/
def equivCs (th : Theory) (cs ds : List Cstr) : Bool :=
  let thd := ds.foldr Theory.addCstr th
  let thc := cs.foldr Theory.addCstr th
  cs.all (Theory.validCstr thd) && ds.all (Theory.validCstr thc)

mutual
/-- conversion of two values: by names first, otherwise by reduction and structural comparison -/
def conv (fuel : Nat) (c : CC) (u v : Val) : Bool :=
  match fuel with
  | 0 => sig "out of fuel" false
  | fuel + 1 =>
    if convNames fuel c u v then true
    else countConv 2 (compareBy fuel c (conv' fuel c) u v)

/-- strict equality, and the same definition at convertible arguments -/
def convNames (fuel : Nat) (c : CC) (u v : Val) : Bool :=
  match fuel with
  | 0 => sig "out of fuel" false
  | fuel + 1 =>
    if c.th.loop then true
    else if eqVal fuel u v then countConv 0 true
    else if sameDef fuel c u v then countConv 1 true
    else false

/-- whether both values are the same definition applied to convertible dynamic parts and spines -/
def sameDef (fuel : Nat) (c : CC) (a b : Val) : Bool :=
  match fuel with
  | 0 => sig "out of fuel" false
  | fuel + 1 =>
    match spineE a [], spineE b [] with
    | (.ref u1 r1, e1), (.ref u2 r2, e2) =>
      defId u1 == defId u2 && e1.length == e2.length
        && convs fuel c (dynVals r1) (dynVals r2) && convSp fuel c e1 e2
    | _, _ => false

/-- pointwise conversion of two lists of values -/
def convs (fuel : Nat) (c : CC) (us vs : List Val) : Bool :=
  match fuel with
  | 0 => sig "out of fuel" false
  | fuel + 1 =>
    match us, vs with
    | [], [] => true
    | u :: us, v :: vs => conv fuel c u v && convs fuel c us vs
    | _, _ => false

/-- conversion of two elimination spines -/
def convSp (fuel : Nat) (c : CC) (s1 s2 : List Elim) : Bool :=
  match fuel with
  | 0 => sig "out of fuel" false
  | fuel + 1 =>
    match s1, s2 with
    | [], [] => true
    | e1 :: s1, e2 :: s2 =>
      let ok := match e1, e2 with
        | .app a, .app b => conv fuel c a b
        | .fst, .fst => true
        | .snd, .snd => true
        | .proj l, .proj l' => l == l'
        | .lapp l, .lapp m => Theory.eqLvl c.th l m
        | _, _ => false
      ok && convSp fuel c s1 s2
    | _, _ => false

/-- structural conversion of two values in weak head normal form, with eta for functions, level abstractions, pairs and instances -/
def conv' (fuel : Nat) (c : CC) (u1 u2 : Val) : Bool :=
  match fuel with
  | 0 => sig "out of fuel" false
  | fuel + 1 =>
    let th := c.th
    let k := c.k
    let x : Val := .gen k
    let c' := { c with k := k + 1 }
    let lxn := "%" ++ toString k
    let lx := Lvl.var lxn
    let cl := { c with k := k + 1, th := th.addVar lxn }
    let etaEq := fun (_ : Unit) => conv fuel c' (vapp fuel u1 x) (vapp fuel u2 x)
    let letaEq := fun (_ : Unit) => conv fuel cl (vlapp fuel u1 lx) (vlapp fuel u2 lx)
    match u1, u2 with
    | .ref a r1, .ref b r2 => defId a == defId b && convs fuel c (dynVals r1) (dynVals r2)
    | .U l, .U m => th.eqLvl l m
    | .lvl l, .lvl m => th.eqLvl l m
    | .gen i, .gen j => i == j
    | .const i d1, .const j d2 => i == j && convs fuel c d1 d2
    | .vvar x md _, .vvar y _ _ => x == y || md.recordFieldNames.isEmpty
    | .lam .., _ => etaEq ()
    | _, .lam .. => etaEq ()
    | .llam .., _ => letaEq ()
    | _, .llam .. => letaEq ()
    | .pair a b, .pair a' b' => conv fuel c a a' && conv fuel c b b'
    | .pair a b, w => conv fuel c a (vfst w) && conv fuel c b (vsnd w)
    | w, .pair a b => conv fuel c (vfst w) a && conv fuel c (vsnd w) b
    | .inst m1 r1, .inst m2 r2 =>
      m1.id == m2.id && convs fuel c m1.dyn m2.dyn
        && (paramNames m1.units).all fun x => conv fuel c (lookupDyn r1 x) (lookupDyn r2 x)
    | .inst m r, w => m.recordFieldNames.all fun x => conv fuel c (lookupDyn r x) (vproj fuel w x)
    | w, .inst m r => m.recordFieldNames.all fun x => conv fuel c (vproj fuel w x) (lookupDyn r x)
    | .segT m1 f1, .segT m2 f2 =>
      m1.id == m2.id && convs fuel c m1.dyn m2.dyn && f1.map (·.1) == f2.map (·.1)
        && convs fuel c (f1.map (·.2)) (f2.map (·.2))
    | .pi a x1 b1 r1, .pi b x2 b2 r2 => conv fuel c a b && conv fuel c' (capp fuel x1 b1 r1 x) (capp fuel x2 b2 r2 x)
    | .sig a x1 b1 r1, .sig b x2 b2 r2 => conv fuel c a b && conv fuel c' (capp fuel x1 b1 r1 x) (capp fuel x2 b2 r2 x)
    | .lpi x1 b1 r1, .lpi x2 b2 r2 => conv fuel cl (lcapp fuel x1 b1 r1 lx) (lcapp fuel x2 b2 r2 lx)
    | .cpi cs a, .cpi ds b =>
      equivCs th cs ds && conv fuel { c with th := cs.foldr Theory.addCstr th } a b
    | .cpi cs a, w => cs.all (Theory.validCstr th) && conv fuel c a w
    | w, .cpi cs a => cs.all (Theory.validCstr th) && conv fuel c w a
    | .idT a x1 y1, .idT b x2 y2 => conv fuel c a b && conv fuel c x1 x2 && conv fuel c y1 y2
    | .refl a, .refl b => conv fuel c a b
    | .idJ a1 b1 c1 d1 e1 f1, .idJ a2 b2 c2 d2 e2 f2 =>
      convs fuel c [a1, b1, c1, d1, e1, f1] [a2, b2, c2, d2, e2, f2]
    | .con k1 vs, .con k2 ws => k1 == k2 && convs fuel c vs ws
    | .sum t1 d1 _ _ _, .sum t2 d2 _ _ _ => t1 == t2 && convs fuel c d1 d2
    | .err m, _ => sig m false
    | _, .err m => sig m false
    | _, _ => convRest fuel c u1 u2 etaEq

/-- the remaining cases of `conv'`: record splits by eta, identical splits, and neutral eliminations -/
def convRest (fuel : Nat) (c : CC) (u1 u2 : Val) (etaEq : Unit → Bool) : Bool :=
  match fuel with
  | 0 => sig "out of fuel" false
  | fuel + 1 =>
    let splitSame := match u1, u2 with
      | .split t1 d1 _ i1 _ _ _, .split t2 d2 _ i2 _ _ _ =>
        t1 == t2 && convs fuel c d1 d2 && convs fuel c i1 i2
      | _, _ => false
    if splitSame then true else
    match u1, u2 with
    | .split _ _ _ _ _ _ (.record _), _ => etaEq ()
    | _, .split _ _ _ _ _ _ (.record _) => etaEq ()
    | .app a b, .app a' b' => conv fuel c a a' && conv fuel c b b'
    | .fst a, .fst b => conv fuel c a b
    | .snd a, .snd b => conv fuel c a b
    | .proj a l, .proj b l' => l == l' && conv fuel c a b
    | .lapp a l, .lapp b m => conv fuel c a b && Theory.eqLvl c.th l m
    | _, _ => false
  end

------------------------------------------------------------------------
-- Read-back (for diagnostics and #normal)

/-- a level as level syntax -/
def lvToLv (l : Lvl) : Lv :=
  let atom := fun (p : String × Int) =>
    (List.range p.2.toNat).foldl (fun acc _ => Lv.suc acc) (if p.1 == "0" then Lv.zero else .var p.1)
  match (l.atoms.map atom).reverse with
  | [] => .zero
  | a :: as => as.foldl (fun acc b => .max b acc) a

/-- a level constraint as constraint syntax -/
def Cstr.toCs : Cstr → Cs
  | .eq l m => ⟨lvToLv l, .eq, lvToLv m⟩
  | .le l m => ⟨lvToLv l, .le, lvToLv m⟩
  | .lt l m => ⟨lvToLv l, .lt, lvToLv m⟩

/-- read a value back to a term, naming generic variables `#k` and level variables `%k`; with `full`, reduce to weak head normal form at each step -/
def rb (fuel : Nat) (full : Bool) (s : Locks) (k : Int) (v0 : Val) : Exp :=
  match fuel with
  | 0 => .var "<error: out of fuel>"
  | fuel + 1 =>
    let go := rb fuel full s k
    let nm := fun (i : Int) => "#" ++ toString i
    let lnm := fun (i : Int) => "%" ++ toString i
    let rbArg := fun (a : Val) => match a with
      | .lvl l => Arg.lv (lvToLv l)
      | a => Arg.tm (go a)
    let ambient := fun (x : String) (v : Val) => match v with
      | .lvl l => l.atoms == [(x, 0)]
      | .const c [] => c == x
      | _ => false
    match (if full then whnf fuel s v0 else v0) with
    | .U l => .U (lvToLv l)
    | .lvl l => .var l.toStr
    | .gen i => .var ("#" ++ toString i)
    | .const i d => .var (shortId i ++ (if d.isEmpty then "" else
        "{" ++ ", ".intercalate (d.map fun v => prettyAt 3 (go v)) ++ "}"))
    | .vvar x _ _ => .var (if x.startsWith "%v" then "#" ++ (x.drop 2).toString else x)
    | .ref u r =>
      let d := ((dynOf r).reverse.filter fun (x, v) => !ambient x v).map (·.2)
      .var (qualName (defId u) ++ (if d.isEmpty then "" else
        "[" ++ ", ".intercalate (d.map fun v => prettyAt 8 (go v)) ++ "]"))
    | .app a b => .app (go a) (go b)
    | .lam a x b r => .lam (nm k) (rb fuel full s k a) (rb fuel full s (k + 1) (capp fuel x b r (.gen k)))
    | .pi a x b r => .pi (nm k) (go a) (rb fuel full s (k + 1) (capp fuel x b r (.gen k)))
    | .con c vs => .con c (vs.map go)
    | .sum t .. => .var (shortId t)
    | .split t _ _ is .. => is.foldl (fun a v => .app a (go v)) (.var (shortId t))
    | .sig a x b r => .sig (nm k) (go a) (rb fuel full s (k + 1) (capp fuel x b r (.gen k)))
    | .pair a b => .pair (go a) (go b)
    | .fst a => .fst (go a)
    | .snd a => .snd (go a)
    | .proj a l => .proj (go a) l
    | .idT a x y => .idT (go a) (go x) (go y)
    | .refl a => .refl (go a)
    | .idJ a b c d e f => .idJ (go a) (go b) (go c) (go d) (go e) (go f)
    | .lpi x b r => .lpi (lnm k) (rb fuel full s (k + 1) (lcapp fuel x b r (Lvl.var (lnm k))))
    | .llam x b r => .llam (lnm k) (rb fuel full s (k + 1) (lcapp fuel x b r (Lvl.var (lnm k))))
    | .lapp a l => .lapp (go a) (lvToLv l)
    | .cpi cs a => .cpi (cs.map Cstr.toCs) (go a)
    | .segT m fs => .segT (.var (shortId m.id)) (fs.map fun (x, a) => (x, rbArg a))
    | .inst m r => .new (.app (.var (shortId m.id)) ((paramNames m.units).map fun x => rbArg (lookupDyn r x)))
    | .err msg => .var ("<error: " ++ msg ++ ">")

end Unit
