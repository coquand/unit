module

public import Unit.Units

/-!
# Helpers for property-based testing

Unit/Props.lean -- program transformations and a checking driver used by the
property tester `segprop` (PropTest.lean).  Nothing here changes the checker:
these are additive helpers built from its public functions.

## Main definitions

* `alphaAtom`, `alphaStr`, `alphaUnits`: a consistent, injective renaming of
  the internal binder names (those carrying a code id `\x01`) of a resolved
  program, including the binder names recorded in the path ids of splits and
  data types.
* `weakenProgram`: insert unused parameters and an unused definition.
* `Site`, `chunkCheck`: check a program as `checkUnitsF` does, but keep, for
  every declaration, the context in which it was checked.
* `nfVal`: weak head normal form, then the same for the components of the
  result (not under binders).
* `lcgNext`, `sampleIdx`: deterministic pseudo-random sampling.
-/

@[expose] public section

namespace Unit

------------------------------------------------------------------------
-- Alpha-renaming

/-- rename one internal binder name `b\x01rest` to `b'\x01rest` (prime written as `ʹ`);
other names (without a code id, or internal names starting with `%`) are unchanged.
The renaming is injective and its image is disjoint from the names it leaves alone. -/
def alphaAtom (x : String) : String :=
  if x.startsWith "%" then x else
  match x.splitOn "\x01" with
  | b :: rest@(_ :: _) => b ++ "ʹ" ++ "\x01" ++ "\x01".intercalate rest
  | _ => x

/-- `alphaAtom` on a name, decoding the path id of a split or data type
(`fid\x00path`) and renaming the binder names in it. -/
def alphaStr (s : String) : String :=
  if s.contains '\x00' then
    match s.splitOn "\x00" with
    | [f, ps] => alphaAtom f ++ "\x00" ++ encodePath ((decodePath ps).map (·.map alphaAtom))
    | _ => s
  else alphaAtom s

/-- rename the variables of a level -/
def alphaLv : Lv → Lv
  | .var x => .var (alphaStr x)
  | .suc l => .suc (alphaLv l)
  | .max a b => .max (alphaLv a) (alphaLv b)
  | .zero => .zero

/-- rename the variables of a level constraint -/
def alphaCs (c : Cs) : Cs := ⟨alphaLv c.l, c.rel, alphaLv c.m⟩

mutual
/-- rename the internal binder names of an expression (binders and occurrences) -/
def alphaE (e : Exp) : Exp :=
  match e with
  | .U l => .U (alphaLv l)
  | .var x => .var (alphaStr x)
  | .app a b => .app (alphaE a) (alphaE b)
  | .lam x a b => .lam (alphaStr x) (alphaE a) (alphaE b)
  | .pi x a b => .pi (alphaStr x) (alphaE a) (alphaE b)
  | .letE (.mk ⟨us⟩ _) b => .letE (mkGrp (alphaUnits us)) (alphaE b)
  | .sum t ix cs => .sum (alphaStr t) (alphaTel ix) (alphaLabels cs)
  | .con c as => .con c (alphaExps as)
  | .split t k bs on => .split (alphaStr t) k (alphaBranches bs) on
  | .sig x a b => .sig (alphaStr x) (alphaE a) (alphaE b)
  | .pair a b => .pair (alphaE a) (alphaE b)
  | .fst a => .fst (alphaE a)
  | .snd a => .snd (alphaE a)
  | .proj a l => .proj (alphaE a) l
  | .projU a l => .projU (alphaE a) l
  | .idT a x y => .idT (alphaE a) (alphaE x) (alphaE y)
  | .refl a => .refl (alphaE a)
  | .idJ a x c d y p => .idJ (alphaE a) (alphaE x) (alphaE c) (alphaE d) (alphaE y) (alphaE p)
  | .lpi x a => .lpi (alphaStr x) (alphaE a)
  | .llam x a => .llam (alphaStr x) (alphaE a)
  | .lapp a l => .lapp (alphaE a) (alphaLv l)
  | .cpi cs a => .cpi (cs.map alphaCs) (alphaE a)
  | .acc m x => .acc (alphaM m) x
  | .segT m fs => .segT (alphaM m) (alphaFields fs)
  | .new m => .new (alphaM m)
  | .mem m as l a => .mem (alphaM m) (alphaArgs as) l (alphaE a)
  | .hole => .hole
  | .unfilled => .unfilled

/-- `alphaE` on each expression of a list -/
def alphaExps : List Exp → List Exp
  | [] => []
  | a :: as => alphaE a :: alphaExps as

/-- `alphaE` on a telescope, renaming its names too -/
def alphaTel : List (String × Exp) → List (String × Exp)
  | [] => []
  | (x, a) :: tel => (alphaStr x, alphaE a) :: alphaTel tel

/-- `alphaE` in the labels of a sum -/
def alphaLabels : List Label → List Label
  | [] => []
  | .mk c tel es :: ls => .mk c (alphaTel tel) (alphaExps es) :: alphaLabels ls

/-- `alphaE` in recursive results, renaming their names -/
def alphaRecRs : List RecR → List RecR
  | [] => []
  | .mk j n es y :: rs => .mk j n (alphaExps es) (alphaStr y) :: alphaRecRs rs

/-- `alphaE` in the branches of a split, renaming the pattern variables -/
def alphaBranches : List Branch → List Branch
  | [] => []
  | .mk c xs rs b :: bs =>
    .mk c (xs.map alphaStr) (alphaRecRs rs) (alphaE b) :: alphaBranches bs

/-- `alphaE` on a module argument -/
def alphaArg : Arg → Arg
  | .tm x => .tm (alphaE x)
  | .lv l => .lv (alphaLv l)

/-- `alphaArg` on each argument of a list -/
def alphaArgs : List Arg → List Arg
  | [] => []
  | a :: as => alphaArg a :: alphaArgs as

/-- `alphaArg` on the fixed parameters of a segment type -/
def alphaFields : List (String × Arg) → List (String × Arg)
  | [] => []
  | (x, a) :: fs => (x, alphaArg a) :: alphaFields fs

/-- `alphaE` in a module expression -/
def alphaM : MExp → MExp
  | .var x => .var (alphaStr x)
  | .sub n x => .sub (alphaM n) x
  | .app n as => .app (alphaM n) (alphaArgs as)

/-- `alphaE` in a directive -/
def alphaDir : Directive → Directive
  | .normal e => .normal (alphaE e)
  | .type e => .type (alphaE e)
  | .fails us => .fails (alphaUnits us)
  | .conv a b => .conv (alphaE a) (alphaE b)

/-- `alphaE` in a unit -/
def alphaUnit : Decl → Decl
  | .defn i x a b => .defn (alphaStr i) (alphaStr x) (alphaE a) (alphaE b)
  | .par i x a => .par (alphaStr i) (alphaStr x) (alphaE a)
  | .lvl x => .lvl (alphaStr x)
  | .cstr cs => .cstr (cs.map alphaCs)
  | .mod i x k us _ => Decl.mkMod (alphaStr i) (alphaStr x) k (alphaUnits us)
  | .inst i x m => .inst (alphaStr i) (alphaStr x) (alphaM m)
  | .lock ids => .lock (ids.map alphaStr)
  | .dir d => .dir (alphaDir d)

/-- `alphaUnit` on each unit of a list -/
def alphaUnits : List Decl → List Decl
  | [] => []
  | u :: us => alphaUnit u :: alphaUnits us
end

------------------------------------------------------------------------
-- Weakening

/-- the prefix of the names of the declarations inserted by `weakenProgram` -/
def weakPrefix : String := "segpropWk"

/-- an unused parameter -/
def weakPar (n : Nat) : Decl :=
  let x := weakPrefix ++ "P" ++ toString n
  .par x x (.U .zero)

/-- an unused definition -/
def weakDef : Decl :=
  let x := weakPrefix ++ "D"
  .defn x x (.U (.suc .zero)) (.U .zero)

/-- insert unused declarations: a parameter and a definition at the start, and a
parameter before each top-level unit that does not continue a group of definitions -/
def weakenProgram (us : List Decl) : List Decl :=
  let rec go (n : Nat) (prevDef : Bool) : List Decl → List Decl
    | [] => []
    | u :: rest =>
      if u.isDef && prevDef then u :: go n true rest
      else weakPar n :: u :: go (n + 1) u.isDef rest
  weakPar 0 :: weakDef :: go 1 false us

------------------------------------------------------------------------
-- A checking driver that keeps the contexts

/-- a declaration as checked: its event label, the context it was checked in (for a
definition, its group entered), the unit with its holes filled, and its event -/
structure Site where
  /-- the event label (qualified by the enclosing modules) -/
  label : String
  /-- the context in which the declaration was checked -/
  cx : Cx
  /-- the declaration, its holes filled -/
  unit : Decl
  /-- the lazily computed result of checking it -/
  ev : Event

/-- check units as `checkUnitsF` does (modules are entered here, everything else is
handed to `checkUnitsF` one unit or one group of definitions at a time), keeping every
declaration's context; gives the final context, the sites and the filled units -/
def chunkCheck (fuel : Nat) (cx : Cx) (us : List Decl) : Cx × List Site × List Decl :=
  match fuel with
  | 0 => (cx, [], us)
  | fuel + 1 =>
    match us with
    | [] => (cx, [], [])
    | u :: rest =>
      match u with
      | .mod i x k mus0 _ =>
        let (cxIn, sitesIn, mus) := chunkCheck fuel { cx with psorts := [] } mus0
        let u' := Decl.mkMod i x k mus
        let cx1 := { cx with env := mkGroup fuel cx.env (mkGrp [u']) }
        let cx2 := { cx1 with locks := cxIn.locks, segSort := cxIn.segSort.insert i cxIn.psorts }
        let (cx3, sites, us') := chunkCheck fuel cx2 rest
        let pre := fun (s : Site) => { s with label := x ++ "." ++ s.label,
                                               ev := { s.ev with label := x ++ "." ++ s.ev.label } }
        (cx3, sitesIn.map pre ++ sites, u' :: us')
      | .defn .. =>
        let g0 := (u :: rest).takeWhile isGroupUnit
        let rest' := (u :: rest).dropWhile isGroupUnit
        let (cx1, evs, g) := checkUnitsF fuel cx g0
        let sites := (g.zip evs).map fun (d, e) => Site.mk e.label cx1 d e
        let (cx2, sites2, us') := chunkCheck fuel cx1 rest'
        (cx2, sites ++ sites2, g ++ us')
      | _ =>
        let (cx1, evs, us1) := checkUnitsF fuel cx [u]
        let d := us1.headD u
        let sites := evs.map fun e => Site.mk e.label cx1 d e
        let (cx2, sites2, us') := chunkCheck fuel cx1 rest
        (cx2, sites ++ sites2, us1 ++ us')

------------------------------------------------------------------------
-- Normal forms (outside binders)

/-- weak head normal form under the locks `s`, then the same for the components of the
result, not under binders (the bodies of closures are left as they are) -/
def nfVal (fuel : Nat) (s : Locks) (v : Val) : Val :=
  match fuel with
  | 0 => v
  | fuel + 1 =>
    let go := nfVal fuel s
    match whnf fuel s v with
    | .app f a => .app (go f) (go a)
    | .con c vs => .con c (vs.map go)
    | .pair a b => .pair (go a) (go b)
    | .fst a => .fst (go a)
    | .snd a => .snd (go a)
    | .proj a l => .proj (go a) l
    | .idT a x y => .idT (go a) (go x) (go y)
    | .refl a => .refl (go a)
    | .pi a x b r => .pi (go a) x b r
    | .sig a x b r => .sig (go a) x b r
    | .lapp a l => .lapp (go a) l
    | w => w

------------------------------------------------------------------------
-- Deterministic sampling

/-- the next state of a linear congruential generator (Knuth's MMIX constants, mod 2^64) -/
def lcgNext (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

/-- `k` distinct indices below `n`, pseudo-randomly chosen from the seed (all of them,
in order, when `k ≥ n`) -/
def sampleIdx (seed : UInt64) (n k : Nat) : List Nat := Id.run do
  if k ≥ n then return List.range n
  let mut a := (List.range n).toArray
  let mut s := seed
  for j in [0:k] do
    s := lcgNext s
    let r := j + ((s >>> 33).toNat % (n - j))
    a := a.swapIfInBounds j r
  return (a.extract 0 k).toList.mergeSort (· ≤ ·)

end Unit
