module

/-!
# Universe levels and level constraints

Unit/Level.lean -- universe levels and level constraints (port of Level.hs).

Levels are the terms of a join-semilattice with an inflationary
endomorphism:  l ::= a | l+ | l \/ m .  Internally there is one
distinguished variable "0" with 0 <= a for every a.

A theory is a finite presentation (level variables, constraints).  The
uniform word problem and loop checking are decided as in Bezem-Coquand:
constraints become Horn clauses over atoms x+k, and A -> b is decided by
computing the least model above A by forward reasoning, with a cap that
detects loops.

## Main definitions

* `Lvl`: levels in normal form, with `Lvl.zero`, `Lvl.suc`, `Lvl.max`,
  `Lvl.subst`.
* `Cstr`: constraints  l = m ,  l <= m ,  l < m .
* `Theory`: a presentation as Horn clauses over atoms; `Theory.addCstr`
  adds a constraint, `Theory.leastModel` does forward reasoning, and
  `Theory.leq`, `Theory.eqLvl`, `Theory.validCstr` decide what the theory
  proves.
-/

@[expose] public section

namespace Unit

/-- a level in normal form: a join of atoms x+k, one atom per variable (the
largest offset), sorted by variable.  Never empty. -/
structure Lvl where
  /-- the atoms x+k, sorted by variable; "0" stands for the bottom level -/
  atoms : List (String × Int)
  deriving BEq, Inhabited, Repr, Hashable

namespace Lvl

/-- merge adjacent atoms of the same variable, keeping the larger offset -/
def mergeAtoms : List (String × Int) → List (String × Int)
  | (x, k) :: (y, j) :: rest =>
    if x == y then mergeAtoms ((x, max k j) :: rest)
    else (x, k) :: mergeAtoms ((y, j) :: rest)
  | r => r
termination_by l => l.length

/-- drop the atom 0+k when another atom has offset >= k (0+k is below it) -/
def drop0 (r : List (String × Int)) : List (String × Int) :=
  match r.filterMap (fun (x, k) => if x == "0" then some k else none) with
  | [k] => if r.any (fun (x, j) => x != "0" && j >= k) then r.filter (·.1 != "0") else r
  | _ => r

/-- the normal form of a join of atoms: sorted, one atom per variable,
and 0+k dropped when another atom is at least as large -/
def norm (as : List (String × Int)) : Lvl :=
  let sorted := as.mergeSort (fun a b => decide (a.1 ≤ b.1))
  ⟨drop0 (mergeAtoms sorted)⟩

/-- the level variable x -/
def var (x : String) : Lvl := ⟨[(x, 0)]⟩
/-- the bottom level 0 -/
def zero : Lvl := ⟨[("0", 0)]⟩
/-- the successor l+ : every offset raised by one -/
def suc (l : Lvl) : Lvl := ⟨l.atoms.map fun (x, k) => (x, k + 1)⟩
/-- the join l \/ m -/
def max (a b : Lvl) : Lvl := norm (a.atoms ++ b.atoms)
/-- the level variables of a level (without "0") -/
def vars (l : Lvl) : List String := (l.atoms.filter (·.1 != "0")).map (·.1)

/-- add k to every offset -/
def shift (k : Int) (l : Lvl) : Lvl := ⟨l.atoms.map fun (y, j) => (y, j + k)⟩

/-- substitute levels for variables -/
def subst (f : String → Lvl) (l : Lvl) : Lvl :=
  match l.atoms.map (fun (x, k) => shift k (if x == "0" then zero else f x)) with
  | [] => zero
  | a :: as => as.foldl (fun acc b => Lvl.max acc b) a |> fun r =>
      -- foldr1 lmax: the result is normalised either way
      r

/-- render a level as x++ or (a \/ b+) -/
def toStr (l : Lvl) : String :=
  let atom := fun (p : String × Int) => p.1 ++ String.ofList (List.replicate p.2.toNat '+')
  match l.atoms with
  | [a] => atom a
  | as => "(" ++ " \\/ ".intercalate (as.map atom) ++ ")"

end Lvl

/-- a constraint between two levels -/
inductive Cstr where
  /-- l = m -/
  | eq (l m : Lvl)
  /-- l <= m -/
  | le (l m : Lvl)
  /-- l < m , that is  l+ <= m -/
  | lt (l m : Lvl)
  deriving BEq, Inhabited, Repr

/-- an atom x+k : a variable with an offset -/
abbrev Atom := String × Int
/-- a non-empty body implies an atom -/
abbrev Clause := List Atom × Atom

/-- a finite presentation of levels: variables and constraints as Horn
clauses, with a flag for whether the clauses have a loop -/
structure Theory where
  /-- the level variables, including "0" -/
  vars : List String
  /-- the clauses (constraints and 0 <= x for each variable) -/
  cl : List Clause
  /-- whether the theory has a loop (then it proves everything) -/
  loop : Bool
  deriving Inhabited

namespace Theory

/-- the theory with only the variable "0" -/
def empty : Theory := ⟨["0"], [], false⟩

/-- add a level variable v with the clause 0 <= v (if it is new) -/
def addVar (v : String) (th : Theory) : Theory :=
  if th.vars.contains v then th
  else { th with vars := v :: th.vars, cl := ([(v, 0)], ("0", 0)) :: th.cl }

/-- l <= m  is  m \/ l = m : every atom of l follows from the atoms of m -/
def leClauses (l m : Lvl) : List Clause := l.atoms.map fun b => (m.atoms, b)

/-- the Horn clauses of a constraint -/
def cstrClauses : Cstr → List Clause
  | .eq l m => leClauses l m ++ leClauses m l
  | .le l m => leClauses l m
  | .lt l m => leClauses l.suc m

/-- the two levels of a constraint -/
def cstrLvls : Cstr → List Lvl
  | .eq l m => [l, m]
  | .le l m => [l, m]
  | .lt l m => [l, m]

/-- a model: V -> {-1} u N ; -1 for the empty set -/
abbrev Model := List (String × Int)

/-- the value of x in a model (-1 if absent) -/
def val (f : Model) (x : String) : Int := (f.lookup x).getD (-1)

/-- the largest increase of offset a clause can give (at least 1), used
for the loop cap -/
def maxGain (cs : List Clause) : Int :=
  cs.foldl (fun acc (body, (_, l)) =>
    let mn := (body.map (·.2)).foldl min (body.head!.2)
    Max.max acc (l - mn)) 1

/-- forward reasoning; `none` when the cap is passed (a loop).

The iteration needs no arbitrary limit. Each round that does not stop raises
the value of at least one variable: the head of a clause, or a variable of
`f0`. No value exceeds the cap, or the iteration stops. Every value starts at
least at `lo`, the smaller of -1 and the least value in `f0`. So with `h`
such variables there are at most `h * (cap - lo + 1)` raising rounds, and one
more round observes the fixed point. The rounds are counted by `rounds`. The
branch where they run out is unreachable. If it were reached, it would answer
the current approximation, which can only make `leq` fail and `hasLoop` say
no. It must never answer `none`, which would make `leq` succeed (the Lean
port once stopped after 100000 rounds with `none`, and so accepted false
inequalities). -/
def leastModel (th : Theory) (f0 : Model) : Option Model :=
  let cs := th.cl
  let vs := (th.vars ++ f0.map (·.1)).eraseDups
  let mx := (f0.map (·.2) ++ cs.flatMap (fun (b, _) => b.map (·.2))).foldl Max.max 0
  let cap := mx + (vs.length + 1 : Int) * maxGain cs + 1
  let raise := fun (f : Model) (p : String × Int) =>
    (p.1, Max.max p.2 (val f p.1)) :: f.filter (·.1 != p.1)
  let heads := (vs ++ cs.map (·.2.1)).eraseDups
  let lo := (f0.map (·.2)).foldl min (-1)
  let rounds := heads.length * (cap - lo + 1).toNat + 1
  let rec go (fuel : Nat) (f : Model) : Option Model :=
    match fuel with
    | 0 => some f
    | fuel + 1 =>
      let new := cs.filterMap fun (body, (y, l)) =>
        let k0 := (body.map fun (x, k) => val f x - k).foldl min (val f body.head!.1 - body.head!.2)
        if k0 >= 0 then
          let n := l + k0
          if n > val f y then some (y, n) else none
        else none
      if new.isEmpty then some f
      else if new.any (·.2 > cap) then none
      else go fuel (new.foldl raise f)
  go rounds f0

/-- does the theory have a loop: the least model above all variables at the
largest offset passes the cap -/
def hasLoop (th : Theory) : Bool :=
  let m := (th.cl.flatMap (fun (b, _) => b.map (·.2))).foldl Max.max 0
  (leastModel th (th.vars.map fun v => (v, m))).isNone

/-- add a constraint, with its variables, recording whether it creates a loop -/
def addCstr (c : Cstr) (th0 : Theory) : Theory :=
  let vs := ((cstrLvls c).flatMap Lvl.vars).eraseDups
  let th1 := vs.foldr addVar th0
  let th := { th1 with cl := cstrClauses c ++ th1.cl }
  { th with loop := th0.loop || hasLoop th }

/-- the theory proves  l <= m ; a theory with a loop proves everything -/
def leq (th : Theory) (l m : Lvl) : Bool :=
  if th.loop then true
  else
    let fromAtoms (as : List Atom) : Model :=
      (as.map (·.1)).eraseDups.map fun x =>
        (x, (as.filter (·.1 == x)).foldl (fun acc p => Max.max acc p.2) (as.find? (·.1 == x)).get!.2)
    match leastModel th (fromAtoms m.atoms) with
    | none => true
    | some g => l.atoms.all fun (y, k) => val g y >= k

/-- the theory proves  l = m -/
def eqLvl (th : Theory) (l m : Lvl) : Bool := l == m || (leq th l m && leq th m l)

/-- the theory proves the constraint -/
def validCstr (th : Theory) : Cstr → Bool
  | .eq l m => eqLvl th l m
  | .le l m => leq th l m
  | .lt l m => leq th l.suc m

end Theory

end Unit
