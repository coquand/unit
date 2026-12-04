module

public import UnitProof.Bridge.Translate

/-!
# Writing certificates

UnitProof/Bridge/Emit.lean -- an elaborator on kernel terms that writes the
certificates the replayer checks. It is not trusted: a wrong certificate fails
to replay, so a mistake here can only make the verified pipeline reject a
program, never accept one. Its functions are therefore `partial`.

It covers the translation: universes, products, sums, identity types,
levels, constraint products, local definitions, data types, constructors,
splits, modules and records, with references through instances of modules.

* Typing is bidirectional: abstractions, pairs and level abstractions are
  checked against a type; everything else is inferred, then converted, with
  cumulativity between universes and the elimination of constraint products.
* Conversion is type-directed: η for functions and pairs, then weak head
  normal forms (β, δ, ζ, the projections of pairs and of records, level β,
  path induction and splits), then congruence. Each reduction step is recorded as a
  certificate. A split has no type of its own: its type is the one at which
  it is reached, when a definition is unfolded.
* Inequalities of levels are found by shortest paths over the constraints.

## Main definitions

* `Unit.Bridge.Emit.infer`, `Unit.Bridge.Emit.check`,
  `Unit.Bridge.Emit.isType`, `Unit.Bridge.Emit.tyEq`, `Unit.Bridge.Emit.defEq`.
* `Unit.Bridge.Emit.progCert`: the certificate of a translated program.
-/

@[expose] public section

namespace Unit.Bridge.Emit

open Unit.Kernel

/-- remove the `k` innermost slots from the variables of a level -/
def lvlUnshift (k : Nat) : Kernel.Lvl → Option Kernel.Lvl
  | .var i => if i < k then none else some (.var (i - k))
  | .zero => some .zero
  | .suc l => (lvlUnshift k l).map .suc
  | .max a b => do pure (.max (← lvlUnshift k a) (← lvlUnshift k b))

/-- the first success among the alternatives -/
def firstOf {α : Type} : List (Unit → Option α) → Option α
  | [] => none
  | f :: fs => match f () with
    | some a => some a
    | none => firstOf fs

/-- the constraints of a context, with their slots -/
def cstrsOf (Γ : Ctx) : List (Nat × Kernel.Cstr) :=
  (List.range Γ.length).filterMap fun i =>
    match Γ.lookup i with
    | some (.cstr c) => some (i, c)
    | _ => none

/-- `suc` applied `n` times -/
def sucN : Nat → Kernel.Lvl → Kernel.Lvl
  | 0, l => l
  | n + 1, l => .suc (sucN n l)

/-- `l` as `suc` applied `k` times to a variable or zero (`none`) -/
def splitLv : Kernel.Lvl → Option (Option Nat × Nat)
  | .var i => some (some i, 0)
  | .zero => some (none, 0)
  | .suc l => (splitLv l).map fun (a, k) => (a, k + 1)
  | .max .. => none

/-- the level of an atom -/
def atomLv : Option Nat → Kernel.Lvl
  | some i => .var i
  | none => .zero

/-- `l <= suc^n l` -/
def inflN (l : Kernel.Lvl) : Nat → LeCert
  | 0 => .refl
  | n + 1 => .trans (sucN n l) (inflN l n) .sucInfl

/-- from `a <= b`, `suc^n a <= suc^n b` -/
def monoN : Nat → LeCert → LeCert
  | 0, c => c
  | n + 1, c => .sucMono (monoN n c)

/-- the constraints of a context as edges `suc^a v <= suc^b w`, each with the
certificate of its hypothesis -/
def lvEdges (Γ : Ctx) : List (Option Nat × Nat × Option Nat × Nat × LeCert) :=
  (cstrsOf Γ).flatMap fun (i, c) =>
    let edge (lo hi : Kernel.Lvl) := match splitLv lo, splitLv hi with
      | some (v, a), some (w, b) => [(v, a, w, b, LeCert.hyp i)]
      | _, _ => []
    match c.rel with
    | .le => edge c.l c.m
    | .lt => edge (.suc c.l) c.m
    | .eq => edge c.l c.m ++ edge c.m c.l

/-- A certificate of `suc^k v <= suc^j w` by a shortest-path search over the
constraints: for each atom, the least offset `o` with `suc^k v <= suc^o u`. -/
def lvPath (Γ : Ctx) (v : Option Nat) (k : Nat) (w : Option Nat) (j : Nat) : Option LeCert :=
  let es := lvEdges Γ
  -- one round of relaxation along every edge
  let relax (st : List (Option Nat × Nat × LeCert)) : List (Option Nat × Nat × LeCert) :=
    es.foldl (fun st (u, a, w', b, h) =>
      match st.find? (·.1 == u) with
      | none => st
      | some (_, o, c) =>
        let (o', c') : Nat × LeCert :=
          if a ≤ o then (b + o - a, .trans (sucN o (atomLv u)) c (monoN (o - a) h))
          else (b, .trans (sucN o (atomLv u)) c (.trans (sucN a (atomLv u)) (inflN (sucN o (atomLv u)) (a - o)) h))
        match st.find? (·.1 == w') with
        | some (_, o2, _) => if o' < o2 then (w', o', c') :: st.filter (·.1 != w') else st
        | none => (w', o', c') :: st) st
  let rec loop : Nat → List (Option Nat × Nat × LeCert) → List (Option Nat × Nat × LeCert)
    | 0, st => st
    | n + 1, st => loop n (relax st)
  let st := loop (es.length + 1) [(v, k, .refl)]
  let viaW : Option LeCert := (st.find? (·.1 == w)).bind fun (_, o, c) =>
    if o ≤ j then some (.trans (sucN o (atomLv w)) c (inflN (sucN o (atomLv w)) (j - o))) else none
  let viaZero : Option LeCert := (st.find? (·.1 == none)).bind fun (_, o, c) =>
    if o ≤ j then some (.trans (sucN o .zero) c (monoN o .zero)) else none
  match viaW with
  | some c => some c
  | none => viaZero

/-- `l <= push l`, where `push l` has its successors pushed inside joins -/
partial def pushSuc : Kernel.Lvl → Kernel.Lvl × LeCert
  | .max a b =>
    let (a', ca) := pushSuc a
    let (b', cb) := pushSuc b
    (.max a' b', .maxLub (.trans a' ca .maxL) (.trans b' cb .maxR))
  | .suc x =>
    let (x', cx) := pushSuc x
    match x' with
    | .max a b =>
      let (a2, ca) := pushSuc (.suc a)
      let (b2, cb) := pushSuc (.suc b)
      (.max a2 b2, .trans (.suc (.max a b)) (.sucMono cx)
        (.trans (.max (.suc a) (.suc b)) .sucMax (.maxLub (.trans a2 ca .maxL) (.trans b2 cb .maxR))))
    | _ => (.suc x', .sucMono cx)
  | l => (l, .refl)

/-- the constraints whose upper side is not of the form `suc^j w` (a join),
as `suc^a u <= M`, each with the certificate of its hypothesis -/
def joinEdges (Γ : Ctx) : List (Nat × Option Nat × Nat × Kernel.Lvl × LeCert) :=
  (cstrsOf Γ).flatMap fun (i, c) =>
    let edge (lo hi : Kernel.Lvl) := match splitLv lo, splitLv hi with
      | some (u, a), none => [(i, u, a, hi, LeCert.hyp i)]
      | _, _ => []
    match c.rel with
    | .le => edge c.l c.m
    | .lt => edge (.suc c.l) c.m
    | .eq => edge c.l c.m ++ edge c.m c.l

mutual

/-- `suc^k v <= m`, using the constraints with a join above only if their
index is not in `used` -/
partial def leAtom (Γ : Ctx) (used : List Nat) (v : Option Nat) (k : Nat) (m : Kernel.Lvl) :
    Option LeCert :=
  let l := sucN k (atomLv v)
  if l = m then some .refl else
  let direct : Option LeCert := match splitLv m with
    | some (w, j) => lvPath Γ v k w j
    | none =>
      match m with
      | .max a b => firstOf [
          fun _ => (leAtom Γ used v k a).map fun c => .trans a c .maxL,
          fun _ => (leAtom Γ used v k b).map fun c => .trans b c .maxR]
      | .suc y => firstOf [
          fun _ => match k with
            | k' + 1 => (leAtom Γ used v k' y).map .sucMono
            | 0 => none,
          fun _ => (leAtom Γ used v k y).map fun c => .trans y c .sucInfl]
      | _ => none
  match direct with
  | some c => some c
  | none => leJoin Γ used v k m

/-- `suc^k v <= m` through a constraint `suc^a u <= M` with a join `M`:
`suc^k v <= suc^(a+s) u <= suc^s M`, and each part of the join below `m` -/
partial def leJoin (Γ : Ctx) (used : List Nat) (v : Option Nat) (k : Nat) (m : Kernel.Lvl) :
    Option LeCert :=
  firstOf ((joinEdges Γ).filter (fun e => !used.contains e.1) |>.map fun (i, u, a, M, h) _ => do
    let s := k - a
    let lo := sucN (a + s) (atomLv u)
    let c1 ← lvPath Γ v k u (a + s)
    let (M', cM) := pushSuc (sucN s M)
    let c2 ← leNorm Γ (i :: used) M' m
    -- suc^k v <= lo <= suc^s M <= M' <= m
    pure (.trans lo c1 (.trans (sucN s M) (monoN s h) (.trans M' cM c2))))

/-- `l <= m`, for `l` with its successors inside its joins -/
partial def leNorm (Γ : Ctx) (used : List Nat) (l m : Kernel.Lvl) : Option LeCert :=
  if l = m then some .refl else
  match l with
  | .max a b => do pure (.maxLub (← leNorm Γ used a m) (← leNorm Γ used b m))
  | _ => do
    let (v, k) ← splitLv l
    leAtom Γ used v k m

end

/-- a certificate for `l <= m` -/
def le? (Γ : Ctx) (l m : Kernel.Lvl) : Option LeCert :=
  if l = m then some .refl else
  let (l', c) := pushSuc l
  (leNorm Γ [] l' m).map fun c' => if l' = l then c' else .trans l' c c'

/-- a certificate for `l = m` -/
def lvEq? (Γ : Ctx) (l m : Kernel.Lvl) : Option HoldsCert := do
  pure { le := ← le? Γ l m, ge := ← le? Γ m l }

/-- a certificate that the constraint `c` holds -/
def holds? (Γ : Ctx) (c : Kernel.Cstr) : Option HoldsCert :=
  match c.rel with
  | .le => do pure { le := ← le? Γ c.l c.m }
  | .lt => do pure { le := ← le? Γ (.suc c.l) c.m }
  | .eq => lvEq? Γ c.l c.m

/-- the type of a slot -/
def slotType (Γ : Ctx) (i : Nat) : Option Tm := do
  (← resolve Γ i []).typeOf

/-- the body of a definition at a slot, with its type -/
def slotDefn (Γ : Ctx) (i : Nat) : Option (Tm × Tm) :=
  match resolve Γ i [] with
  | some (.defn A t) => some (A, t)
  | _ => none

/-- `d1 : a = b`, then `d2? : b = c` if there is a second step -/
def dTrans? (b : Tm) (d1 : Cert) : Option Cert → Cert
  | none => d1
  | some d2 => .dTrans b d1 d2

/-- `e1 : A = B`, then `e2? : B = C` if there is a second step -/
def eqTrans? (B : Tm) (e1 : Cert) : Option Cert → Cert
  | none => e1
  | some e2 => .eqTrans B e1 e2

/-- the first of two optional steps, then the second -/
def eqTrans2? (B : Tm) : Option Cert → Option Cert → Option Cert
  | none, e => e
  | some e1, e => some (eqTrans? B e1 e)

/-- `t` with the slot `d` removed: a witness that `t` does not mention `d`
when renaming it back gives `t` -/
def unskip (d : Nat) (t : Tm) : Tm := t.rename fun i => if i ≤ d then i else i - 1

/-- `t` with its `k` innermost slots removed, if it does not mention them -/
def unshiftTm (k : Nat) (t : Tm) : Option Tm :=
  let w := t.rename (· - k)
  if Tm.eqb (w.shift k) t then some w else none

/-- the head and the arguments of an application -/
def spineT : Tm → Tm × List Tm
  | .app f a => let (h, as) := spineT f; (h, as ++ [a])
  | t => (t, [])

/-- applications of the same reference to as many arguments: compared by
congruence before reduction, since a reduct may have a split as its head,
which has no type of its own -/
def sameHead (a b : Tm) : Bool :=
  match spineT a, spineT b with
  | (.ref i st, xs), (.ref j st', ys) =>
    xs.length == ys.length && i == j && st.length == st'.length &&
      (!xs.isEmpty || !Tm.eqb (.ref i st) (.ref j st'))
  | _, _ => false

/-- the first step at which two paths into modules differ -/
def firstDiff : List Step → List Step → Nat → Option Nat
  | s1 :: r1, s2 :: r2, n => if Tm.eqb (.ref 0 [s1]) (.ref 0 [s2]) then firstDiff r1 r2 (n + 1) else some n
  | _, _, _ => none

/-- a list of certificates -/
def certList : List Cert → Cert
  | [] => .nil
  | c :: cs => .cons c (certList cs)

mutual

/-- infer the type of `t`, with a certificate of `HasType Γ t T` -/
partial def infer (Γ : Ctx) (t : Tm) : Option (Tm × Cert) := inferH Γ t []

/-- infer the type of `t`, which is applied to arguments of the types
`hints`: an abstraction takes its domain from them -/
partial def inferH (Γ : Ctx) (t : Tm) (hints : List Tm) : Option (Tm × Cert) :=
  match t with
  | .lam b =>
    match hints with
    | A :: rest => do
      let cA ← isType Γ A
      let (B, cb) ← inferH (.hyp A :: Γ) b (rest.map (·.shift 1))
      pure (.pi A B, .lam cA cb)
    | [] => none
  | .ref i st => do
    pure (← (← resolve Γ i st).typeOf, .ref (← refCert Γ i st))
  | .pair a b => do
    -- a pair, at the non-dependent sum of the types of its components
    let (A, ca) ← infer Γ a
    let (B, cb) ← infer Γ b
    let B' := B.shift 1
    pure (.sig A B', .pair (← isType Γ A) (← isType (.hyp A :: Γ) B') ca cb)
  | .con n as =>
    -- a constructor of a data type in scope without parameters or indices
    firstOf ((List.range Γ.length).map fun i _ => do
      let .data [] [] _ cs ← resolve Γ i [] | none
      let c ← cs[n]?
      if c.fields.length != as.length then none
      let T := Tm.ref i []
      pure (T, ← checkCon Γ n as T))
  | .recT (.ref i st) fs => do
    let (l, c) ← recTCert Γ i st fs
    pure (.U l, c)
  | .new (.ref i st) as => do
    let (l, cT) ← recTCert Γ i st []
    let .seg .record s ← resolve Γ i st | none
    let csa ← segArgsCert Γ (fun k => .proj (.new (.ref i st) as) k) [] [] s (as.map .tm)
    pure (.recT (.ref i st) [], .new l cT csa)
  | .proj a k => do
    let (i, st, fs, ca) ← inferRec Γ a
    let .seg .record s ← resolve Γ i st | none
    let A ← (← s[k]?).typeOf
    pure (A.subst (Sb.prepend (projVals a k) 0), .proj i st fs ca)
  | .U l => some (.U (.suc l), .univ)
  | .pi A B => do
    let (l, cA) ← inferUniv Γ A
    let (m', cB) ← inferUniv (.hyp A :: Γ) B
    let m ← lvlUnshift 1 m'
    pure (.U (.max l m), .pi l m cA cB)
  | .sig A B => do
    let (l, cA) ← inferUniv Γ A
    let (m', cB) ← inferUniv (.hyp A :: Γ) B
    let m ← lvlUnshift 1 m'
    pure (.U (.max l m), .sig l m cA cB)
  | .app f a =>
    match inferPi Γ f with
    | some (A, B, cf) => do pure (appTy Γ A B a (.app A B cf (← check Γ a A)))
    | none => do
      let (Aa, ca) ← infer Γ a
      let (F, cf) ← inferH Γ f (Aa :: hints)
      let (F', e?) ← whnfTy Γ F
      match F' with
      | .pi A B => pure (appTy Γ A B a (.app A B (convTo cf F F' e?) (← subsume Γ ca Aa A)))
      | _ => none
  | .fst p => do
    let (A, B, cp) ← inferSig Γ p
    pure (A, .fst B cp)
  | .snd p => do
    let (A, B, cp) ← inferSig Γ p
    pure (B.inst (.fst p), .snd A B cp)
  | .id A x y => do
    let (l, cA) ← inferUniv Γ A
    pure (.U l, .id cA (← check Γ x A) (← check Γ y A))
  | .refl a => do
    let (A, ca) ← infer Γ a
    let (l, cA) ← inferUniv Γ A
    pure (.id A a a, .refl l cA ca)
  | .J A x C d y p => do
    let (l, cA) ← inferUniv Γ A
    let cx ← check Γ x A
    let m ← match C with
      | .lam (.lam body) => do
        let (m'', _) ← inferUniv (.hyp (.id (A.shift 1) (x.shift 1) (.var 0)) :: .hyp A :: Γ) body
        lvlUnshift 2 m''
      | .lam body => do
        -- one abstraction, whose body is a family over the paths
        let (TB, _) ← infer (.hyp A :: Γ) body
        let (TB', _) ← whnfTy (.hyp A :: Γ) TB
        let .pi _ B2 := TB' | none
        let (B2', _) ← whnfTy (.hyp (.U .zero) :: .hyp A :: Γ) B2
        let .U m'' := B2' | none
        lvlUnshift 2 m''
      | _ => do
        let (TC, _) ← infer Γ C
        let (TC', _) ← whnfTy Γ TC
        match TC' with
        | .pi _ B1 => do
          let (B1', _) ← whnfTy (.hyp A :: Γ) B1
          match B1' with
          | .pi _ B2 => do
            let (B2', _) ← whnfTy (.hyp (.U .zero) :: .hyp A :: Γ) B2
            match B2' with
            | .U m'' => lvlUnshift 2 m''
            | _ => none
          | _ => none
        | _ => none
    let cC ← check Γ C (.pi A (.pi (.id (A.shift 1) (x.shift 1) (.var 0)) (.U (Kernel.Lvl.shift 2 m))))
    let cd ← match motiveRed Γ A x C m x (.refl x) with
      | some (R, e) => do pure (Cert.conv R (← check Γ d R) (.eqSymm e))
      | none => check Γ d (apps C [x, .refl x])
    let cy ← check Γ y A
    let cp ← check Γ p (.id A x y)
    let c := Cert.J l m cA cx cC cd cy cp
    match motiveRed Γ A x C m y p with
    | some (R, e) => pure (R, .conv (apps C [y, p]) c e)
    | none => pure (apps C [y, p], c)
  | .llam u => do
    let (A, c) ← infer (.lvl :: Γ) u
    pure (.lpi A, .llam c)
  | .lapp u l => do
    let (T, c) ← infer Γ u
    let (T', e?) ← whnfTy Γ T
    match T' with
    | .lpi A => pure (A.instL l, .lapp A (convTo c T T' e?))
    | _ => none
  | .letE A t b => do
    let cA ← isType Γ A
    let ct ← check Γ t A
    let (B, cb) ← infer (.defn A t :: Γ) b
    pure (B.inst t, .letE B cA ct cb)
  | _ => none

/-- The motive `C` of path induction over `A` from `x`, in `U m`, applied to
`a` and `b`, when it is an abstraction of an abstraction: the β-reduct, with
a certificate of `TyEq Γ (apps C [a, b]) R`. The domains come from the type
of the motive, so they may depend on the first argument. -/
partial def motiveRed (Γ : Ctx) (A x C : Tm) (m : Kernel.Lvl) (a b : Tm) :
    Option (Tm × Cert) :=
  match C with
  | .lam (.lam body) => do
    let P : Tm := .pi (.id (A.shift 1) (x.shift 1) (.var 0)) (.U (Kernel.Lvl.shift 2 m))
    let b1 : Tm := .lam body
    let cA ← isType Γ A
    let cb1 ← check (.hyp A :: Γ) b1 P
    let ca ← check Γ a A
    let step1 := Cert.beta A P cA cb1 ca
    match P.inst a, b1.inst a with
    | .pi D' E', .lam body' => do
      let cD' ← isType Γ D'
      let cbody ← check (.hyp D' :: Γ) body' E'
      let cbb ← check Γ b D'
      let step2 := Cert.beta D' E' cD' cbody cbb
      let cong := Cert.dApp D' E' step1 (.dRefl cbb)
      let d := Cert.dTrans (.app (.lam body') b) cong step2
      let d' ← convD Γ d (E'.inst b) (.U m)
      pure (body'.inst b, .eqUniv m d')
    | _, _ => none
  | _ => none

/-- `a u1 .. un`, where `a : Aa` is an abstraction, reduced by β as far as
the abstractions go, with a certificate of `DefEq Γ (apps a us) t' T'`, and
`T'` the type of the reduct (from `Aa`, which the abstraction has no way to
give otherwise: its domains are not written) -/
partial def headBeta (Γ : Ctx) (f F : Tm) (us : List Tm) (d? : Option Cert) :
    Option (Tm × Option Cert × Tm) :=
  match us with
  | [] => some (f, d?, F)
  | u :: rest => do
    let (F', _) ← whnfTy Γ F
    let .pi D E := F' | none
    let cu ← check Γ u D
    match f with
    | .lam b => do
      let step := Cert.beta D E (← isType Γ D) (← check (.hyp D :: Γ) b E) cu
      let d := match d? with
        | none => step
        | some df => .dTrans (.app (.lam b) u) (.dApp D E df (.dRefl cu)) step
      headBeta Γ (b.inst u) (E.inst u) rest (some d)
    | _ =>
      let d? := d?.map fun df => Cert.dApp D E df (.dRefl cu)
      headBeta Γ (.app f u) (E.inst u) rest d?

/-- the type `T`, in which the abstraction `a : Aa` was substituted, with the
applications of `a` in head position reduced, along products and sums; with
a certificate of `TyEq Γ T T'` when it changed -/
partial def betaTy (Γ : Ctx) (a Aa T : Tm) : Option (Tm × Option Cert) :=
  let both (D E : Tm) (mk : Tm → Tm → Tm)
      (cert : Cert → Cert → Cert → Cert) : Option (Tm × Option Cert) := do
    -- from the reduced side: the domain `D` itself may have no inferable
    -- universe, being an application of `a`
    let (D', eD?) ← betaTy Γ a Aa D
    let (E', eE?) ← betaTy (.hyp D' :: Γ) (a.shift 1) (Aa.shift 1) E
    if eD?.isNone && eE?.isNone then pure (T, none) else do
    let cD' ← isType Γ D'
    let eD ← match eD? with | some e => pure (Cert.eqSymm e) | none => pure (.eqRefl cD')
    let eE ← match eE? with
      | some e => pure (Cert.eqSymm e)
      | none => do pure (.eqRefl (← isType (.hyp D' :: Γ) E))
    pure (mk D' E', some (.eqSymm (cert cD' eD eE)))
  match T with
  | .pi D E => both D E .pi .eqPi
  | .sig D E => both D E .sig .eqSig
  | _ =>
    let (h, us) := spineT T
    if us.isEmpty || !Tm.eqb h a then some (T, none) else
    match headBeta Γ a Aa us none with
    | some (T', some d, S) => do
      let (S', _) ← whnfTy Γ S
      let .U m := S' | some (T, none)
      let d' ← convD Γ d S (.U m)
      pure (T', some (.eqUniv m d'))
    | _ => some (T, none)

/-- the type `B.inst a` of an application to `a : A`, reduced by `betaTy`
when `a` is an abstraction; with the certificate moved to it -/
partial def appTy (Γ : Ctx) (A B a : Tm) (c : Cert) : Tm × Cert :=
  let T := B.inst a
  match a with
  | .lam _ =>
    match betaTy Γ a A T with
    | some (T', some e) => (T', .conv T c e)
    | _ => (T, c)
  | _ => (T, c)

/-- the parts of a certificate of path induction, under conversions -/
partial def jParts : Cert → Option (Kernel.Lvl × Kernel.Lvl × Cert × Cert × Cert × Cert × Cert × Cert)
  | .J l m cA cx cC cd cy cp => some (l, m, cA, cx, cC, cd, cy, cp)
  | .conv _ c _ => jParts c
  | _ => none

/-- a certificate of `HasType Γ t T'` from one of `HasType Γ t T`, where
`e? : TyEq Γ T T'` (none when they are the same) -/
partial def convTo (c : Cert) (T T' : Tm) : Option Cert → Cert
  | none => c
  | some e => if Tm.eqb T T' then c else .conv T c e

/-- infer a product type for `f` -/
partial def inferPi (Γ : Ctx) (f : Tm) : Option (Tm × Tm × Cert) := do
  let (F, cf) ← infer Γ f
  let (F', e?) ← whnfTy Γ F
  match F' with
  | .pi A B => pure (A, B, convTo cf F F' e?)
  | _ => none

/-- infer a product type for `f`, applied to `a` and then to `args`: when
`f` is an abstraction, its domains are the types of the arguments -/
partial def inferFun (Γ : Ctx) (f a : Tm) (args : List Tm := []) : Option (Tm × Tm × Cert) :=
  match inferPi Γ f with
  | some r => some r
  | none => do
    let hs ← (a :: args).mapM fun x => (infer Γ x).map (·.1)
    let (F, cf) ← inferH Γ f hs
    let (F', e?) ← whnfTy Γ F
    match F' with
    | .pi A B => pure (A, B, convTo cf F F' e?)
    | _ => none

/-- infer a sum type for `p` -/
partial def inferSig (Γ : Ctx) (p : Tm) : Option (Tm × Tm × Cert) := do
  let (F, cp) ← infer Γ p
  let (F', e?) ← whnfTy Γ F
  match F' with
  | .sig A B => pure (A, B, convTo cp F F' e?)
  | _ => none

/-- infer the universe of the small type `A` -/
partial def inferUniv (Γ : Ctx) (A : Tm) : Option (Kernel.Lvl × Cert) := do
  let (T, c) ← infer Γ A
  let (T', e?) ← whnfTy Γ T
  match T' with
  | .U l => pure (l, convTo c T T' e?)
  | _ => none

/-- check `t` against `T` -/
partial def check (Γ : Ctx) (t T : Tm) : Option Cert :=
  match t with
  | .lam b => do
    let (T', e?) ← whnfTy Γ T
    match T' with
    | .pi A B => do
      let c := Cert.lam (← isType Γ A) (← check (.hyp A :: Γ) b B)
      pure (back c T' e?)
    | .cpi k A => do
      let c := Cert.cpiIntro (← check (.cstr k :: Γ) (t.shift 1) A)
      pure (back c T' e?)
    | _ => none
  | .pair a b => do
    let (T', e?) ← whnfTy Γ T
    let lv? := (inferUniv Γ T).map (·.1)
    match T' with
    | .sig A B => do
      let c := Cert.pair (← isTypeL Γ A lv?) (← isTypeL (.hyp A :: Γ) B (lv?.map (Kernel.Lvl.shift 1)))
        (← check Γ a A)
        (← check Γ b (B.inst a))
      pure (back c T' e?)
    | _ => none
  | .llam u => do
    let (T', e?) ← whnfTy Γ T
    match T' with
    | .lpi A => pure (back (.llam (← check (.lvl :: Γ) u A)) T' e?)
    | _ => none
  | .con n as => checkCon Γ n as T
  | .letE A t0 b =>
    match infer Γ t with
    | some (S, c) => subsume Γ c S T
    | none => do
      -- the body (an abstraction, say) at `T` itself
      let B := T.shift 1
      pure (.letE B (← isType Γ A) (← check Γ t0 A) (← check (.defn A t0 :: Γ) b B))
  | .app f a =>
    let byInfer : Option Cert := do
      let (S, c) ← infer Γ t
      subsume Γ c S T
    match f, byInfer with
    | .split _, _ | _, none => do
      -- a split (or an abstraction whose type cannot be inferred) applied to
      -- its argument, at a type that does not depend on the argument
      let (Sa, ca) ← infer Γ a
      let cs ← check Γ f (.pi Sa (T.shift 1))
      pure (.app Sa (T.shift 1) cs ca)
    | _, some c => some c
  | .new (.ref i st) as => do
    let (T', e?) ← whnfTy Γ T
    let .recT R fs := T' | none
    if !Tm.eqb R (.ref i st) then none
    let (l, cT) ← recTCert Γ i st fs
    let .seg .record s ← resolve Γ i st | none
    let csa ← segArgsCert Γ (fun k => .proj (.new (.ref i st) as) k) fs [] s (as.map .tm)
    pure (back (.new l cT csa) T' e?)
  | .split bs =>
    firstOf ((splitInfo Γ T bs).map fun (i, st, P, C, ps, ix, cs) _ => do
      let c ← splitCertRaw Γ bs i st P C ps ix cs
      let S := splitTy (.ref i st) P (ixInst P ix) C
      if Tm.eqb S T then pure c else pure (.conv S c (← tyEq Γ S T)))
  | .refl a => do
    let (T', _) ← whnfTy Γ T
    match T' with
    | .id A _ _ => do
      let (l, cA) ← inferUniv Γ A
      subsume Γ (.refl l cA (← check Γ a A)) (.id A a a) T
    | _ => do
      let (S, c) ← infer Γ t
      subsume Γ c S T
  | _ => do
    let (T', e?) ← whnfTy Γ T
    match T' with
    | .cpi k A =>
      match check (.cstr k :: Γ) (t.shift 1) A with
      | some c => some (back (.cpiIntro c) T' e?)
      | none => do
        let (S, c) ← infer Γ t
        subsume Γ c S T
    | _ => do
      let (S, c) ← infer Γ t
      subsume Γ c S T

/-- a certificate of `HasType Γ t T` from one of `HasType Γ t T'`, where
`e? : TyEq Γ T T'` -/
partial def back (c : Cert) (T' : Tm) : Option Cert → Cert
  | none => c
  | some e => .conv T' c (.eqSymm e)

/-- from `c : HasType Γ t S`, a certificate of `HasType Γ t T` -/
partial def subsume (Γ : Ctx) (c : Cert) (S T : Tm) : Option Cert :=
  if Tm.eqb S T then some c else do
  let (S', eS?) ← whnfTy Γ S
  let (T', eT?) ← whnfTy Γ T
  let c1 := convTo c S S' eS?
  match S', T' with
  | .U l, .U m =>
    if l = m then pure (back c1 T' eT?) else do
    pure (back (.cumul l c1 (← le? Γ l m)) T' eT?)
  | .cpi k A, _ =>
    match T' with
    | .cpi .. => do pure (back (.conv S' c1 (← tyEq Γ S' T')) T' eT?)
    | _ => do
      let h ← holds? Γ k
      subsume Γ (.cpiElim k A c1 h) A.unbind T
  | _, _ => do pure (.conv S c (← tyEq Γ S T))

/-- a certificate of `IsType Γ A` -/
partial def isType (Γ : Ctx) (A : Tm) : Option Cert := isTypeL Γ A none

/-- `isType`, given a universe `U l` that `A` is known to lie in, for a type
whose universe cannot be inferred (a split applied to its element, met in
the reduct of a type) -/
partial def isTypeL (Γ : Ctx) (A : Tm) (lv? : Option Kernel.Lvl) : Option Cert :=
  let under (k : Nat) := lv?.map (Kernel.Lvl.shift k)
  match A with
  | .pi A B => do pure (.tyPi (← isTypeL Γ A lv?) (← isTypeL (.hyp A :: Γ) B (under 1)))
  | .sig A B => do pure (.tySig (← isTypeL Γ A lv?) (← isTypeL (.hyp A :: Γ) B (under 1)))
  | .lpi A => do pure (.tyLpi (← isType (.lvl :: Γ) A))
  | .cpi k A => do pure (.tyCpi (← isType (.cstr k :: Γ) A))
  | .letE A t B => do
    pure (.tyLet (← isType Γ A) (← check Γ t A) (← isType (.defn A t :: Γ) B))
  | _ =>
    match inferUniv Γ A, lv? with
    | some (l, c), _ => some (.tyUniv l c)
    | none, some l => do pure (.tyUniv l (← check Γ A (.U l)))
    | none, none => none

/-- the weak head normal form of the type `A`, with a certificate of
`TyEq Γ A A'` when it differs from `A` -/
partial def whnfTy (Γ : Ctx) (A : Tm) : Option (Tm × Option Cert) :=
  match A with
  | .pi .. | .sig .. | .lpi _ | .cpi .. | .U _ | .id .. => some (A, none)
  | .letE A0 t B => do
    let cA ← isType Γ A0
    let ct ← check Γ t A0
    let cB ← isType (.defn A0 t :: Γ) B
    let (A', e?) ← whnfTy Γ (B.inst t)
    pure (A', some (eqTrans? (B.inst t) (.eqZeta cA ct cB) e?))
  | _ =>
    match inferUniv Γ A with
    | none => some (A, none)
    | some (l, _) => do
      let (A', d?) ← whnfTm Γ A (.U l)
      match d? with
      | none => pure (A, none)
      | some d =>
        let (A'', e?) ← whnfTy Γ A'
        pure (A'', some (eqTrans? A' (.eqUniv l d) e?))

/-- `d : DefEq Γ a b S`, as a certificate at the type `T` -/
partial def convD (Γ : Ctx) (d : Cert) (S T : Tm) : Option Cert :=
  if Tm.eqb S T then some d else do
  let (S', eS?) ← whnfTy Γ S
  let (T', eT?) ← whnfTy Γ T
  let d1 := match eS? with
    | none => d
    | some e => .dConv S d e
  match S', T' with
  | .U l, .U m =>
    let d2? : Option Cert := if l = m then some d1 else do pure (.dCumul l d1 (← le? Γ l m))
    d2?.map fun d2 => match eT? with
      | none => d2
      | some e => .dConv T' d2 (.eqSymm e)
  | _, _ => do pure (.dConv S d (← tyEq Γ S T))

/-- the weak head normal form of `t : T`, with a certificate of
`DefEq Γ t t' T` when it differs from `t` -/
partial def whnfTm (Γ : Ctx) (t T : Tm) (args : List Tm := []) : Option (Tm × Option Cert) :=
  match t with
  | .ref _ _ | .app .. => (whnfSp Γ t T args).map fun (t', d, _) => (t', d)
  | .proj a k => do
    let (i, st, fs, ca) ← inferRec Γ a
    let .seg .record s ← resolve Γ i st | none
    let R : Tm := .recT (.ref i st) fs
    let A ← (← s[k]?).typeOf
    let TA := A.subst (Sb.prepend (projVals a k) 0)
    -- the reduct of `proj a k`, with a certificate at the type of the member
    let r? : Option (Tm × Cert) ← pure <| match s[k]? with
      | some (.defn _ body) => some (body.subst (Sb.prepend (projVals a k) 0), .projDefn i st fs ca)
      | some (.hyp _) =>
        match fixedAt fs k with
        | some v => some (v, .projFix i st fs ca)
        | none => do
          let (a', da?) ← whnfTm Γ a R
          let .new R' as := a' | none
          if !Tm.eqb R' (.ref i st) then none
          let n ← (hypPositions s).idxOf? k
          let y ← as[n]?
          let cnew ← check Γ a' R
          let step := Cert.projNew i st fs n cnew
          match da? with
          | none => some (y, step)
          | some da => do
            -- the step is at the type of the member of `new`; move it to `TA`
            let TA' := A.subst (Sb.prepend (projVals a' k) 0)
            let stepA ← convD Γ step TA' TA
            pure (y, .dTrans (.proj a' k) (.dProj i st fs da) stepA)
      | _ => none
    match r? with
    | none => some (t, none)
    | some (y, d) => do
      let d1 ← convD Γ d TA T
      let (t'', d2?) ← whnfTm Γ y T args
      pure (t'', some (dTrans? y d1 d2?))
  | .fst p => do
    let (A, B, _) ← inferSig Γ p
    let (p', dp?) ← whnfTm Γ p (.sig A B)
    let dcong? := dp?.map fun dp => Cert.dFst B dp
    match p' with
    | .pair a b => do
      let step := Cert.fstBeta B (← check Γ (.pair a b) (.sig A B))
      let d1 := match dcong? with
        | none => step
        | some dc => .dTrans (.fst (.pair a b)) dc step
      let d2 ← convD Γ d1 A T
      let (t'', d3?) ← whnfTm Γ a T args
      pure (t'', some (dTrans? a d2 d3?))
    | _ =>
      match dcong? with
      | none => some (t, none)
      | some dc => do pure (.fst p', some (← convD Γ dc A T))
  | .snd p => do
    let (A, B, _) ← inferSig Γ p
    let (p', dp?) ← whnfTm Γ p (.sig A B)
    let dcong? := dp?.map fun dp => Cert.dSnd A B dp
    match p' with
    | .pair a b => do
      let step ← convD Γ (.sndBeta A B (← check Γ (.pair a b) (.sig A B))) (B.inst a) T
      let d1 ← match dcong? with
        | none => pure step
        | some dc => do pure (.dTrans (.snd (.pair a b)) (← convD Γ dc (B.inst (.fst p)) T) step)
      let (t'', d3?) ← whnfTm Γ b T args
      pure (t'', some (dTrans? b d1 d3?))
    | _ =>
      match dcong? with
      | none => some (t, none)
      | some dc => do pure (.snd p', some (← convD Γ dc (B.inst (.fst p)) T))
  | .lapp u l => do
    let (U0, cu) ← infer Γ u
    let (U', e?) ← whnfTy Γ U0
    match U' with
    | .lpi A => do
      let _ := cu
      let _ := e?
      let (u', du?) ← whnfTm Γ u (.lpi A)
      match u' with
      | .llam body => do
        let step := Cert.lbeta A (← check (.lvl :: Γ) body A)
        let d1 ← match du? with
          | none => pure step
          | some du => do
            let h ← lvEq? Γ l l
            pure (.dTrans (.lapp (.llam body) l) (.dLapp A du h) step)
        let d2 ← convD Γ d1 (A.instL l) T
        let (t'', d3?) ← whnfTm Γ (body.instL l) T args
        pure (t'', some (dTrans? (body.instL l) d2 d3?))
      | _ =>
        match du? with
        | none => some (t, none)
        | some du => do
          let h ← lvEq? Γ l l
          pure (.lapp u' l, some (← convD Γ (.dLapp A du h) (A.instL l) T))
    | _ => some (t, none)
  | .J A x C d y p => do
    let (_, cJ) ← infer Γ t
    let (l, m, cA, cx, cC, cd, cy, cp) ← jParts cJ
    let (p', dp?) ← whnfTm Γ p (.id A x y)
    match p' with
    | .refl x'' => do
      let (y', dy?) ← whnfTm Γ y A
      if Tm.eqb y' x && Tm.eqb x'' x then do
        let T0 := apps C [x, .refl x]
        -- a certificate at the type `apps C [a, b]`, moved to `T`
        let toT (c : Cert) (a b : Tm) : Option Cert :=
          match motiveRed Γ A x C m a b with
          | some (R, e) => convD Γ (.dConv (apps C [a, b]) c e) R T
          | none => convD Γ c (apps C [a, b]) T
        let cpr ← check Γ (.refl x) (.id A x x)
        let stepT ← toT (.jBeta (.J l m cA cx cC cd cx cpr)) x (.refl x)
        let d1 ← if dp?.isNone && dy?.isNone then pure stepT else do
          let cong := Cert.dJ l m (.dRefl cA) (.dRefl cx) (.dRefl cC) (.dRefl cd)
            (dy?.getD (.dRefl cy)) (dp?.getD (.dRefl cp))
          let congT ← toT cong y p
          pure (.dTrans (.J A x C d x (.refl x)) congT stepT)
        let (t'', d2?) ← whnfTm Γ d T args
        pure (t'', some (dTrans? d d1 d2?))
      else some (t, none)
    | _ => some (t, none)
  | .letE A t0 b => do
    -- the body at its inferred type, or (an abstraction, say) at `T` itself
    let (B, cb) ← match infer (.defn A t0 :: Γ) b with
      | some r => some r
      | none => do pure (T.shift 1, ← check (.defn A t0 :: Γ) b (T.shift 1))
    let step := Cert.zeta B (← isType Γ A) (← check Γ t0 A) cb
    let d1 ← convD Γ step (B.inst t0) T
    let (t'', d2?) ← whnfTm Γ (b.inst t0) T args
    pure (t'', some (dTrans? (b.inst t0) d1 d2?))
  | _ => some (t, none)

/-- The weak head normal form of `t : T`, as `whnfTm`, for references and
applications; with the type of the head of the result when it is a split
(a split has no type of its own: it is the one at which it was reached). -/
partial def whnfSp (Γ : Ctx) (t T : Tm) (args : List Tm) : Option (Tm × Option Cert × Option Tm) :=
  match t with
  | .split _ => some (t, none, some T)
  | .ref i st =>
    match resolve Γ i st with
    | some (.defn A b) => do
      let d1 ← convD Γ (.delta (← refCert Γ i st)) A T
      let (t', d2?, hd?) ← whnfSp Γ b T args
      pure (t', some (dTrans? b d1 d2?), hd?)
    | _ => some (t, none, none)
  | .app f a => do
    -- when the type of `f` cannot be inferred (an abstraction whose body is
    -- itself an abstraction), check it at a non-dependent product into `T`
    let atT : Unit → Option (Tm × Tm × Cert) := fun _ => do
      let (A, _) ← infer Γ a
      let B := T.shift 1
      pure (A, B, ← check Γ f (.pi A B))
    -- an abstraction is typed at the type it is used at first: its inferred
    -- type may differ from it (a record type with fewer fields fixed)
    let (A, B, cf) ← match f with
      | .lam _ => match atT () with
        | some r => some r
        | none => inferFun Γ f a args
      | _ => match inferFun Γ f a args with
        | some r => some r
        | none => atT ()
    let (f', df?, hd?) ← whnfSp Γ f (.pi A B) (a :: args)
    let ca ← check Γ a A
    let dcong? := df?.map fun df => Cert.dApp A B df (.dRefl ca)
    match f' with
    | .lam b => do
      let step := Cert.beta A B (← isType Γ A) (← check (.hyp A :: Γ) b B) ca
      let d1 := match dcong? with
        | none => step
        | some dc => .dTrans (.app (.lam b) a) dc step
      let d2 ← convD Γ d1 (B.inst a) T
      let (t'', d3?, hd2?) ← whnfSp Γ (b.inst a) T args
      pure (t'', some (dTrans? (b.inst a) d2 d3?), hd2?)
    | _ =>
      -- β for a split applied to its indices and to a constructor
      let sb? : Option (Tm × Cert) := do
        let Ssp ← hd?
        let (h, xs) := spineT (.app f' a)
        let .split bs := h | none
        let (i, st, P, C, ps, ix, cs) ← (splitInfo Γ Ssp bs).find? fun (_, _, _, _, _, ix, _) =>
          xs.length == ix.length + 1
        let ixs := xs.take ix.length
        let (x', dx?) ← whnfTm Γ a A
        let .con n as := x' | none
        let c ← cs[n]?
        let .mk _ b ← bs[n]?
        let csp ← splitCertRaw Γ bs i st P C ps ix cs
        let ccon ← checkCon Γ n as (apps (.ref i st) (P ++ ixs))
        let step := Cert.splitBeta i st P ixs C bs n as csp (← hasTypes Γ P ps) ccon
        let y := b.subst (Sb.prepend ((as ++ recVals (.ref i st) P c (.split bs) as).map .t) 0)
        let stepT ← convD Γ step (Kernel.motiveAt 0 C ixs (.con n as)) T
        let full ← if df?.isNone && dx?.isNone then some stepT else do
          let d1 := Cert.dApp A B (df?.getD (.dRefl cf)) (dx?.getD (.dRefl ca))
          pure (.dTrans (.app f' x') (← convD Γ d1 (B.inst a) T) stepT)
        pure (y, full)
      match sb? with
      | some (y, d) => do
        let (t'', d2?, hd2?) ← whnfSp Γ y T args
        pure (t'', some (dTrans? y d d2?), hd2?)
      | none =>
        match dcong? with
        | none => some (t, none, hd?)
        | some dc => do pure (.app f' a, some (← convD Γ dc (B.inst a) T), hd?)
  | _ => (whnfTm Γ t T args).map fun (t', d) => (t', d, none)

/-- the certificate of `SegArgsEq Γ self acc s as as'`, for a record -/
partial def segArgsEq (Γ : Ctx) (self : Nat → Tm) :
    List Sv → Segment → List Tm → List Tm → Option Cert
  | _, [], [], [] => some .nil
  | acc, .hyp A :: s, a :: as, a' :: as' => do
    let d ← defEq Γ a a' (A.subst (Sb.prepend acc 0))
    pure (.sqHyp d (← segArgsEq Γ self (acc ++ [.t a]) s as as'))
  | acc, .defn _ t :: s, as, as' => do
    pure (.sqDecl (← segArgsEq Γ self (acc ++ [.t (t.subst (Sb.prepend acc 0))]) s as as'))
  | acc, e :: s, as, as' =>
    if e.isOpaque then do
      pure (.sqDecl (← segArgsEq Γ self (acc ++ [.t (self acc.length)]) s as as'))
    else none
  | _, _, _, _ => none

/-- the certificate of `SegArgsEq Γ self acc s as as'`, for the arguments of
a module -/
partial def modArgsEq (Γ : Ctx) (self : Nat → Tm) :
    List Sv → Segment → List Kernel.Arg → List Kernel.Arg → Option Cert
  | _, [], [], [] => some .nil
  | acc, .hyp A :: s, .tm a :: as, .tm a' :: as' => do
    let d ← defEq Γ a a' (A.subst (Sb.prepend acc 0))
    pure (.sqHyp d (← modArgsEq Γ self (acc ++ [.t a]) s as as'))
  | acc, .lvl :: s, .lv l :: as, .lv l' :: as' => do
    pure (.sqLvl (← lvEq? Γ l l') (← modArgsEq Γ self (acc ++ [.l l]) s as as'))
  | acc, .cstr _ :: s, as, as' => do
    pure (.sqCstr (← modArgsEq Γ self (acc ++ [.t (.U .zero)]) s as as'))
  | acc, .defn _ t :: s, as, as' => do
    pure (.sqDecl (← modArgsEq Γ self (acc ++ [.t (t.subst (Sb.prepend acc 0))]) s as as'))
  | acc, e :: s, as, as' =>
    if e.isOpaque then do
      pure (.sqDecl (← modArgsEq Γ self (acc ++ [.t (self acc.length)]) s as as'))
    else none
  | _, _, _, _ => none

/-- certificates of `DefEqs Γ ts ts' Θ` -/
partial def defEqs (Γ : Ctx) : List Tm → List Tm → List Tm → Option Cert
  | [], [], [] => some .nil
  | t :: ts, t' :: ts', A :: Θ => do
    pure (.cons (← defEq Γ t t' A) (← defEqs Γ ts ts' (teleSubst (Sb.prepend [.t t] 0) Θ)))
  | _, _, _ => none

/-- certificates of `HasTypes Γ ts Θ` -/
partial def hasTypes (Γ : Ctx) : List Tm → List Tm → Option Cert
  | [], [] => some .nil
  | t :: ts, A :: Θ => do
    pure (.cons (← check Γ t A) (← hasTypes Γ ts (teleSubst (Sb.prepend [.t t] 0) Θ)))
  | _, _ => none

/-- the certificate of the validity of the hypotheses `As` after `Γ` -/
partial def hypsCert (Γ : Ctx) : List Tm → Option Cert
  | [] => some .nil
  | A :: As => do pure (.cons (.eHyp (← isType Γ A)) (← hypsCert (.hyp A :: Γ) As))

/-- The data types a split with the branches `bs` may be on, at the type
`T`: the type is, up to weak head normal forms, a product over the indices
`ix` (at the parameters `P`) and the element `D P ix`, of the motive `C`; the
branches bind the fields and the recursive results of the constructors. -/
partial def splitInfo (Γ : Ctx) (T : Tm) (bs : List Br) :
    List (Nat × List Step × List Tm × Tm × List Tm × List Tm × List Ctor) :=
  go Γ 0 T
where
  shapeOK (cs : List Ctor) : Bool :=
    cs.length == bs.length &&
      (cs.zip bs).all fun (c, .mk nb _) => nb == c.fields.length + c.recFields.length
  go (Γj : Ctx) (j : Nat) (S : Tm) :
      List (Nat × List Step × List Tm × Tm × List Tm × List Tm × List Ctor) :=
    match whnfTy Γj S with
    | some (.pi A B, _) =>
      let found : Option (Nat × List Step × List Tm × Tm × List Tm × List Tm × List Ctor) := do
        let (A', _) ← whnfTy Γj A
        let (D, ys) := spineT A'
        -- the data type, possibly in an instance of a module, outside the indices
        let .ref i st ← unshiftTm j D | none
        let .data ps ix _ cs ← resolve Γ i st | none
        if ix.length != j || ys.length != ps.length + j || !shapeOK cs then none
        let P ← (ys.take ps.length).mapM (unshiftTm j)
        if !((ys.drop ps.length).zip (vars j 0)).all (fun (a, b) => Tm.eqb a b) then none
        pure (i, st, P, B, ps, ix, cs)
      let rest := if j < 8 then go (.hyp A :: Γj) (j + 1) B else []
      match found with
      | some r => r :: rest
      | none => rest
    | _ => []

/-- the certificate of a split at the type `splitTy D P (ixInst P ix) C` -/
partial def splitCertRaw (Γ : Ctx) (bs : List Br) (i : Nat) (st : List Step) (P : List Tm)
    (C : Tm) (ps ix : List Tm) (cs : List Ctor) : Option Cert := do
  let D : Tm := .ref i st
  let ixT := ixInst P ix
  let k := ixT.length
  let X := apps (D.shift k) (P.map (·.shift k) ++ vars k 0)
  let ΓI := Γ.extend (hyps ixT)
  let cbrs ← ((cs.zip bs).zipIdx).mapM fun ((c, b), n) => do
    let .mk _ body := b
    let tele := conFieldTele D P c ++ recTele D P C c
    pure (Cert.br (← hypsCert Γ tele) (← check (Γ.extend (hyps tele)) body (branchTy D P C n c)))
  pure (.split i st P C (← refCert Γ i st) (← hasTypes Γ P ps) (← hypsCert Γ ixT) (← isType ΓI X)
    (← isType (.hyp X :: ΓI) C) (certList cbrs))

/-- check the constructor `con n as` against `T`, an instance of its data type -/
partial def checkCon (Γ : Ctx) (n : Nat) (as : List Tm) (T : Tm) : Option Cert := do
  let (T', _) ← whnfTy Γ T
  let (.ref i st, ys) := spineT T' | none
  let .data ps _ _ cs ← resolve Γ i st | none
  let c ← cs[n]?
  let D : Tm := .ref i st
  let P := ys.take ps.length
  let cP ← hasTypes Γ P ps
  let cas ← hasTypes Γ as (conFieldTele D P c)
  subsume Γ (.con i st P (← refCert Γ i st) cP cas) (apps D (P ++ conTarget 0 D P c as)) T

/-- the certificate of the reference `ref i st` -/
partial def refCert (Γ : Ctx) (i : Nat) (st : List Step) : Option Cert :=
  match st.getLast? with
  | none => some .rRoot
  | some (.mk as _) => do
    let pre := st.dropLast
    let .seg .module s ← resolve Γ i pre | none
    let csa ← segArgsCert Γ (fun k => .ref i (pre ++ [Step.mk as k])) [] [] s as
    pure (.rStep (← refCert Γ i pre) csa)

/-- the certificate of `SegArgs Γ self fs acc s as` -/
partial def segArgsCert (Γ : Ctx) (self : Nat → Tm) (fs : List Fix) :
    List Sv → Segment → List Kernel.Arg → Option Cert
  | _, [], [] => some .nil
  | acc, .hyp A :: s, .tm a :: as => do
    let A' := A.subst (Sb.prepend acc 0)
    let ca ← check Γ a A'
    let cfix ← match fixedAt fs acc.length with
      | none => some .nil
      | some v => defEq Γ a v A'
    pure (.saHyp ca cfix (← segArgsCert Γ self fs (acc ++ [.t a]) s as))
  | acc, .lvl :: s, .lv l :: as => do
    pure (.saLvl (← segArgsCert Γ self fs (acc ++ [.l l]) s as))
  | acc, .cstr c :: s, as => do
    let h ← holds? Γ (c.subst (Sb.prepend acc 0))
    pure (.saCstr h (← segArgsCert Γ self fs (acc ++ [.t (.U .zero)]) s as))
  | acc, .defn _ t :: s, as => do
    pure (.saDecl (← segArgsCert Γ self fs (acc ++ [.t (t.subst (Sb.prepend acc 0))]) s as))
  | acc, e :: s, as =>
    if e.isOpaque then do
      pure (.saDecl (← segArgsCert Γ self fs (acc ++ [.t (self acc.length)]) s as))
    else none
  | _, _, _ => none

/-- the type of `a`, a record type `recT (ref i st) fs`, with a certificate -/
partial def inferRec (Γ : Ctx) (a : Tm) : Option (Nat × List Step × List Fix × Cert) := do
  let (Ta, ca) ← infer Γ a
  let (Ta', e?) ← whnfTy Γ Ta
  let .recT (.ref i st) fs := Ta' | none
  pure (i, st, fs, convTo ca Ta Ta' e?)

/-- the level of the record type `recT (ref i st) fs` (the join of the levels
of its free fields), with the certificate of its formation -/
partial def recTCert (Γ : Ctx) (i : Nat) (st : List Step) (fs : List Fix) :
    Option (Kernel.Lvl × Cert) := do
  let .seg .record s ← resolve Γ i st | none
  let ls ← levels Γ 0 [] s
  let l := ls.foldl (fun a b => if a = .zero then b else .max a b) .zero
  pure (l, .recT (← refCert Γ i st) (← form l Γ 0 [] s))
where
  levels (Γ' : Ctx) (f : Nat) (acc : List Sv) : Segment → Option (List Kernel.Lvl)
    | [] => some []
    | .hyp A :: s =>
      match fixedAt fs acc.length with
      | some v => levels Γ' f (acc ++ [.t (v.shift f)]) s
      | none => do
        let A' := A.subst (Sb.prepend acc f)
        let (m, _) ← inferUniv Γ' A'
        let m' ← lvlUnshift f m
        let rest ← levels (.hyp A' :: Γ') (f + 1) (acc.map (·.rename (· + 1)) ++ [.v 0]) s
        pure (m' :: rest)
    | .defn _ t :: s => levels Γ' f (acc ++ [.t (t.subst (Sb.prepend acc f))]) s
    | _ => none
  form (l : Kernel.Lvl) (Γ' : Ctx) (f : Nat) (acc : List Sv) : Segment → Option Cert
    | [] => some .nil
    | .hyp A :: s =>
      match fixedAt fs acc.length with
      | some v => do
        let c ← check Γ' (v.shift f) (A.subst (Sb.prepend acc f))
        pure (.rfFixed c (← form l Γ' f (acc ++ [.t (v.shift f)]) s))
      | none => do
        let A' := A.subst (Sb.prepend acc f)
        let c ← check Γ' A' (.U (Kernel.Lvl.shift f l))
        pure (.rfFree c (← form l (.hyp A' :: Γ') (f + 1) (acc.map (·.rename (· + 1)) ++ [.v 0]) s))
    | .defn _ t :: s => do
      pure (.rfDefn (← form l Γ' f (acc ++ [.t (t.subst (Sb.prepend acc f))]) s))
    | _ => none

/-- a certificate of `TyEq Γ A B` -/
partial def tyEq (Γ : Ctx) (A B : Tm) : Option Cert :=
  if Tm.eqb A B then do pure (.eqRefl (← isType Γ A)) else
  let cong? : Option Cert := if !sameHead A B then none else do
    let (l, _) ← inferUniv Γ A
    let (m, _) ← inferUniv Γ B
    pure (.eqUniv (.max l m) (← defEqW Γ A B (.U (.max l m))))
  match cong? with
  | some c => some c
  | none => do
  let (A', eA?) ← whnfTy Γ A
  let (B', eB?) ← whnfTy Γ B
  -- the same normal form: no need for the normal form to be a type on its
  -- own (a split applied to a variable has no type of its own)
  if Tm.eqb A' B' then
    match eA?, eB? with
    | some eA, some eB => some (.eqTrans A' eA (.eqSymm eB))
    | some eA, none => some eA
    | none, some eB => some (.eqSymm eB)
    | none, none => none
  else
  let core ← tyEqW Γ A' B'
  let left := match eA? with
    | none => core
    | some eA => .eqTrans A' eA core
  pure (match eB? with
    | none => left
    | some eB => .eqTrans B' left (.eqSymm eB))

/-- `TyEq Γ A B` for types in weak head normal form -/
partial def tyEqW (Γ : Ctx) (A B : Tm) : Option Cert :=
  if Tm.eqb A B then do pure (.eqRefl (← isType Γ A)) else
  match A, B with
  | .pi A1 B1, .pi A2 B2 => do
    pure (.eqPi (← isType Γ A1) (← tyEq Γ A1 A2) (← tyEq (.hyp A1 :: Γ) B1 B2))
  | .sig A1 B1, .sig A2 B2 => do
    pure (.eqSig (← isType Γ A1) (← tyEq Γ A1 A2) (← tyEq (.hyp A1 :: Γ) B1 B2))
  | .lpi A1, .lpi A2 => do pure (.eqLpi (← tyEq (.lvl :: Γ) A1 A2))
  | .cpi k A1, .cpi k' A2 =>
    if k = k' then do pure (.eqCpi (← tyEq (.cstr k :: Γ) A1 A2)) else none
  | .U l, .U m => do pure (.eqUniv (.suc l) (.dUniv (← lvEq? Γ l m)))
  | _, _ => do
    let (l, _) ← inferUniv Γ A
    let (m, _) ← inferUniv Γ B
    pure (.eqUniv (.max l m) (← defEq Γ A B (.U (.max l m))))

/-- a certificate of `DefEq Γ a b T` -/
partial def defEq (Γ : Ctx) (a b T : Tm) : Option Cert :=
  if Tm.eqb a b then do pure (.dRefl (← check Γ a T)) else
  -- by congruence first only when the heads are equal (as references to
  -- the same member of instances with equal arguments, at worst): otherwise
  -- η would expand the comparison of the heads forever
  let headsEq : Unit → Bool := fun _ =>
    match spineT a, spineT b with
    | (h1, xs), (h2, _) =>
      xs.isEmpty || Tm.eqb h1 h2 ||
        (match h1 with
          | .ref i st => match (resolve Γ i st).bind (·.typeOf) with
            | some F => (defEqW Γ h1 h2 F).isSome
            | none => false
          | _ => false)
  match (if sameHead a b && headsEq () then defEqW Γ a b T else none) with
  | some d => some d
  | none => do
  let (T', eT?) ← whnfTy Γ T
  let back' (d : Cert) : Cert := match eT? with
    | none => d
    | some e => .dConv T' d (.eqSymm e)
  -- at the type `T` itself: its normal form may have a split as its head,
  -- which has no type of its own
  let generic : Unit → Option Cert := fun _ => do
    -- the head normal forms, with the type of their head when it is a split
    let nf (x : Tm) : Option (Tm × Option Cert × Option Tm) := match x with
      | .ref .. | .app .. => whnfSp Γ x T []
      | _ => (whnfTm Γ x T).map fun (t, d) => (t, d, none)
    let (a', da?, ha?) ← nf a
    let (b', db?, _) ← nf b
    let core ← match defEqW Γ a' b' T with
      | some c => some c
      | none => do
        -- the same split applied to equal arguments, at the type the split
        -- was reached at
        let Sh ← ha?
        let (h1, xs) := spineT a'
        let (h2, ys) := spineT b'
        let .split _ := h1 | none
        if !Tm.eqb h1 h2 || xs.length != ys.length then none
        let (d, F) ← spineEq Γ h1 Sh xs ys
        convD Γ d F T
    let left := match da? with
      | none => core
      | some da => .dTrans a' da core
    let full := match db? with
      | none => left
      | some db => .dTrans b' left (.dSymm db)
    pure full
  -- η only when a side is an abstraction (or a pair); neutral terms are
  -- compared by congruence, which would otherwise expand them forever
  let whnfIs (x : Tm) (p : Tm → Bool) : Bool :=
    p x || (match whnfTm Γ x T' with | some (x', _) => p x' | none => false)
  let isLam : Tm → Bool := fun | .lam _ => true | _ => false
  let isPair : Tm → Bool := fun | .pair .. => true | _ => false
  match T' with
  | .pi A B => if !(whnfIs a isLam || whnfIs b isLam) then generic () else do
    let ca ← check Γ a T'
    let cb ← check Γ b T'
    let body ← defEq (.hyp A :: Γ) (.app (a.shift 1) (.var 0)) (.app (b.shift 1) (.var 0)) B
    let la : Tm := .lam (.app (a.shift 1) (.var 0))
    let lb : Tm := .lam (.app (b.shift 1) (.var 0))
    pure (back' (.dTrans la (.eta ca) (.dTrans lb (.dLam (← isType Γ A) body) (.dSymm (.eta cb)))))
  | .sig A B => if !(whnfIs a isPair || whnfIs b isPair) then generic () else do
    let ca ← check Γ a T'
    let cb ← check Γ b T'
    let d1 ← defEq Γ (.fst a) (.fst b) A
    let d2 ← defEq Γ (.snd a) (.snd b) (B.inst (.fst a))
    let pa : Tm := .pair (.fst a) (.snd a)
    let pb : Tm := .pair (.fst b) (.snd b)
    let mid := Cert.dPair (← isType Γ A) (← isType (.hyp A :: Γ) B) d1 d2
    pure (back' (.dTrans pa (.pairEta ca) (.dTrans pb mid (.dSymm (.pairEta cb)))))
  | .recT (.ref i st) fs =>
    let isNew : Tm → Bool := fun | .new .. => true | _ => false
    -- η when a side is an element, or the record has no fields
    let noFields := match resolve Γ i st with
      | some (.seg .record s) => (hypPositions s).isEmpty
      | _ => false
    if !(noFields || whnfIs a isNew || whnfIs b isNew) then generic () else do
    let .seg .record s ← resolve Γ i st | none
    let R : Tm := .ref i st
    -- an element as `new R as`, with a certificate that it is equal to it
    let asNew (x : Tm) : Option (List Tm × Option Cert) := do
      let (x', dx?) ← whnfTm Γ x T'
      match x' with
      | .new R' as => if Tm.eqb R' R then pure (as, dx?) else none
      | _ =>
        let as := (hypPositions s).map (.proj x)
        pure (as, some (.recEta (← check Γ x T')))
    let (as1, d1?) ← asNew a
    let (as2, d2?) ← asNew b
    let n1 : Tm := .new R as1
    let n2 : Tm := .new R as2
    let csq ← segArgsEq Γ (fun k => .proj n1 k) [] s as1 as2
    let core := Cert.dNew (← check Γ n1 T') (← check Γ n2 T') csq
    let left := match d1? with
      | none => core
      | some d1 => .dTrans n1 d1 core
    let full := match d2? with
      | none => left
      | some d2 => .dTrans n2 left (.dSymm d2)
    pure (back' full)
  | _ => generic ()

/-- `DefEq Γ (apps h xs) (apps h ys) F`, for a head `h : Sh` and equal
arguments, with the type `F` -/
partial def spineEq (Γ : Ctx) (h Sh : Tm) (xs ys : List Tm) : Option (Cert × Tm) := do
  let rec go (d : Cert) (F : Tm) : List (Tm × Tm) → Option (Cert × Tm)
    | [] => some (d, F)
    | (x, y) :: rest => do
      let (F', _) ← whnfTy Γ F
      let .pi A B := F' | none
      let d' ← convD Γ d F (.pi A B)
      let dx ← defEq Γ x y A
      go (.dApp A B d' dx) (B.inst x) rest
  go (.dRefl (← check Γ h Sh)) Sh (xs.zip ys)

/-- `DefEq Γ a b T` for terms in weak head normal form -/
partial def defEqW (Γ : Ctx) (a b T : Tm) : Option Cert :=
  if Tm.eqb a b then do pure (.dRefl (← check Γ a T)) else
  match a, b with
  | .U l, .U m => do convD Γ (.dUniv (← lvEq? Γ l m)) (.U (.suc l)) T
  | .pi A1 B1, .pi A2 B2 => do
    let (l, _) ← inferUniv Γ A1
    let (m', _) ← inferUniv (.hyp A1 :: Γ) B1
    let m ← lvlUnshift 1 m'
    let d := Cert.dPi l m (← isType Γ A1) (← defEq Γ A1 A2 (.U l))
      (← defEq (.hyp A1 :: Γ) B1 B2 (.U (Kernel.Lvl.shift 1 m)))
    convD Γ d (.U (.max l m)) T
  | .sig A1 B1, .sig A2 B2 => do
    let (l, _) ← inferUniv Γ A1
    let (m', _) ← inferUniv (.hyp A1 :: Γ) B1
    let m ← lvlUnshift 1 m'
    let d := Cert.dSig l m (← isType Γ A1) (← defEq Γ A1 A2 (.U l))
      (← defEq (.hyp A1 :: Γ) B1 B2 (.U (Kernel.Lvl.shift 1 m)))
    convD Γ d (.U (.max l m)) T
  | .id A1 x1 y1, .id A2 x2 y2 => do
    let (l, _) ← inferUniv Γ A1
    let d := Cert.dId (← defEq Γ A1 A2 (.U l)) (← defEq Γ x1 x2 A1) (← defEq Γ y1 y2 A1)
    convD Γ d (.U l) T
  | .refl a1, .refl a2 => do
    let A ← match T with
      | .id A _ _ => pure A
      | _ => do pure (← infer Γ a1).1
    let (l, cA) ← inferUniv Γ A
    convD Γ (.dRefl' l cA (← defEq Γ a1 a2 A)) (.id A a1 a1) T
  | .app f1 x1, .app f2 x2 => do
    let (A, B, _) ← inferFun Γ f1 x1
    let d := Cert.dApp A B (← defEq Γ f1 f2 (.pi A B)) (← defEq Γ x1 x2 A)
    convD Γ d (B.inst x1) T
  | .fst p1, .fst p2 => do
    let (A, B, _) ← inferSig Γ p1
    convD Γ (.dFst B (← defEq Γ p1 p2 (.sig A B))) A T
  | .snd p1, .snd p2 => do
    let (A, B, _) ← inferSig Γ p1
    convD Γ (.dSnd A B (← defEq Γ p1 p2 (.sig A B))) (B.inst (.fst p1)) T
  | .J A1 x1 C1 d1 y1 p1, .J A2 x2 C2 d2 y2 p2 => do
    let (_, cJ) ← infer Γ a
    let (l, m, _, _, _, _, _, _) ← jParts cJ
    -- `DefEq` at the type `apps C1 [u, v]`, through its β-reduct when there is one
    let atM (u v t1 t2 : Tm) : Option Cert :=
      match motiveRed Γ A1 x1 C1 m u v with
      | some (R, e) => do pure (.dConv R (← defEq Γ t1 t2 R) (.eqSymm e))
      | none => defEq Γ t1 t2 (apps C1 [u, v])
    let toT (c : Cert) : Option Cert :=
      match motiveRed Γ A1 x1 C1 m y1 p1 with
      | some (R, e) => convD Γ (.dConv (apps C1 [y1, p1]) c e) R T
      | none => convD Γ c (apps C1 [y1, p1]) T
    let PC : Tm := .pi A1 (.pi (.id (A1.shift 1) (x1.shift 1) (.var 0)) (.U (Kernel.Lvl.shift 2 m)))
    let d := Cert.dJ l m (← defEq Γ A1 A2 (.U l)) (← defEq Γ x1 x2 A1) (← defEq Γ C1 C2 PC)
      (← atM x1 (.refl x1) d1 d2) (← defEq Γ y1 y2 A1) (← defEq Γ p1 p2 (.id A1 x1 y1))
    toT d
  | .ref i st1, .ref i' st2 => do
    -- references that differ in the arguments of one module
    if i != i' then none
    let n ← firstDiff st1 st2 0
    let .mk as k :: rest := st1.drop n | none
    let .mk as' k' :: rest' := st2.drop n | none
    if k != k' || !Tm.eqb (.ref i rest) (.ref i rest') then none
    let pre := st1.take n
    let .seg .module s ← resolve Γ i pre | none
    let csq ← modArgsEq Γ (fun j => .ref i (pre ++ [Step.mk as j])) [] s as as'
    let A ← (← resolve Γ i st1).typeOf
    let d := Cert.dRefArgs n (← refCert Γ i st1) (← refCert Γ i (pre ++ Step.mk as' k :: rest)) csq
    convD Γ d A T
  | .con n1 as1, .con n2 as2 => do
    if n1 != n2 then none
    let (T', _) ← whnfTy Γ T
    let (.ref i st, ys) := spineT T' | none
    let .data ps _ _ cs ← resolve Γ i st | none
    let c ← cs[n1]?
    let D : Tm := .ref i st
    let P := ys.take ps.length
    let tele := conFieldTele D P c
    let d := Cert.dCon i st P (← refCert Γ i st) (← hasTypes Γ P ps) (← hasTypes Γ as1 tele)
      (← defEqs Γ as1 as2 tele)
    convD Γ d (apps D (P ++ conTarget 0 D P c as1)) T
  | .proj a1 k1, .proj a2 k2 => do
    if k1 != k2 then none
    let (i, st, fs, _) ← inferRec Γ a1
    let .seg .record s ← resolve Γ i st | none
    let A ← (← s[k1]?).typeOf
    convD Γ (.dProj i st fs (← defEq Γ a1 a2 (.recT (.ref i st) fs))) (A.subst (Sb.prepend (projVals a1 k1) 0)) T
  | .recT (.ref i st) fs1, .recT R2 fs2 => do
    if !Tm.eqb R2 (.ref i st) || fs1.length != fs2.length then none
    let (l1, c1) ← recTCert Γ i st fs1
    let (l2, c2) ← recTCert Γ i st fs2
    let l := if l1 = l2 then l1 else .max l1 l2
    let up (l' : Kernel.Lvl) (c : Cert) : Option Cert :=
      if l' = l then some c else do pure (.cumul l' c (← le? Γ l' l))
    let fe ← (fs1.zip fs2).mapM fun (.mk k v, .mk k' v') => do
      if k != k' then none
      let (Tv, _) ← infer Γ v
      pure (k, Tv, ← defEq Γ v v' Tv)
    let cfe := fe.foldr (fun (_, Tv, d) rest => Cert.feCons Tv d rest) .nil
    convD Γ (.dRecT (← up l1 c1) (← up l2 c2) cfe) (.U l) T
  | .lapp u1 l1, .lapp u2 l2 => do
    let (U0, _) ← infer Γ u1
    let (U', _) ← whnfTy Γ U0
    match U' with
    | .lpi A => do
      let d := Cert.dLapp A (← defEq Γ u1 u2 (.lpi A)) (← lvEq? Γ l1 l2)
      convD Γ d (A.instL l1) T
    | _ => none
  | _, _ => none

end

/-- the certificate of the fields of a constructor, from position `j`, in
the scope `Γc` of the constructor -/
partial def fieldsCert (Γc : Ctx) (np j : Nat) (ix : List Tm) (l : Kernel.Lvl) :
    List Field → List Tm → Option Cert
  | [], tgt => do
    pure (.fNil (tgt.map (unskip (np + j))) (← hasTypes Γc tgt (ixInCtor np j ix)))
  | .arg A :: fs, tgt => do
    let c ← check Γc A (.U (Kernel.Lvl.shift (1 + np + j) l))
    pure (.fArg (unskip (np + j) A) c (← fieldsCert (.hyp A :: Γc) np (j + 1) ix l fs tgt))
  | .recur Δ es :: fs, tgt => do
    let wsΔ := Δ.zipIdx.map fun (A, k) => unskip (np + j + k) A
    let wses := es.map (unskip (np + j + Δ.length))
    let cΔ ← teleSmall Γc Δ (Kernel.Lvl.shift (1 + np + j) l)
    let cext ← hypsCert Γc Δ
    let ces ← hasTypes (Γc.extend (hyps Δ)) es (ixInCtor np (j + Δ.length) ix)
    let raw := rawFieldTy np j (.recur Δ es)
    let craw ← isType Γc raw
    pure (.fRecur wsΔ wses cΔ cext ces craw (← fieldsCert (.hyp raw :: Γc) np (j + 1) ix l fs tgt))
where
  teleSmall (Γ : Ctx) : List Tm → Kernel.Lvl → Option Cert
    | [], _ => some .nil
    | A :: Δ, l => do pure (.cons (← check Γ A (.U l)) (← teleSmall (.hyp A :: Γ) Δ (Kernel.Lvl.shift 1 l)))

/-- the certificate of the validity of the data type `D (ps) : (ix) -> U l = cs`
after `Γ` -/
def dataCert (Γ : Ctx) (ps ix : List Tm) (l : Kernel.Lvl) (cs : List Ctor) : Option Cert := do
  let cps ← hypsCert Γ ps
  let cix ← hypsCert (Γ.extend (hyps ps)) ix
  let cD ← hypsCert Γ [dataTy ps ix l]
  let cP ← hypsCert (Γ.extend [.hyp (dataTy ps ix l)]) (psInCtor ps)
  let Γc := ctorCtx Γ ps ix l
  let ccs ← cs.mapM fun c => fieldsCert Γc ps.length 0 ix l c.fields c.target
  pure (.eData cps cix cD cP (certList ccs))

mutual

/-- the certificate of the validity of one entry after `Γ` -/
partial def entryCert (Γ : Ctx) : Entry → Option Cert
  | .hyp A => (isType Γ A).map .eHyp
  | .defn A t => do pure (.eDefn (← isType Γ A) (← check Γ t A))
  | .lvl => some .eLvl
  | .cstr _ => some .eCstr
  | .data ps ix l cs => dataCert Γ ps ix l cs
  | .seg _ s => (progCert Γ s).map .eSeg

/-- the certificate of a program after `Γ`, entry by entry -/
partial def progCert (Γ : Ctx) : Segment → Option Cert
  | [] => some .nil
  | e :: s => do pure (.cons (← entryCert Γ e) (← progCert (e :: Γ) s))

end

end Unit.Bridge.Emit
