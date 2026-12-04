module

public import UnitProof.Bridge.Translate

/-!
# Writing certificates

UnitProof/Bridge/Emit.lean -- an elaborator on kernel terms that writes the
certificates the replayer checks. It is not trusted: a wrong certificate fails
to replay, so a mistake here can only make the verified pipeline reject a
program, never accept one. Its functions are therefore `partial`.

It covers the core fragment of the translation: universes, products, sums,
identity types, levels, constraint products and local definitions, with
references to the slots of the context.

* Typing is bidirectional: abstractions, pairs and level abstractions are
  checked against a type; everything else is inferred, then converted, with
  cumulativity between universes and the elimination of constraint products.
* Conversion is type-directed: η for functions and pairs, then weak head
  normal forms (β, δ, ζ, the projections of pairs, level β), then
  congruence. Each reduction step is recorded as a certificate.
* Inequalities of levels are found by a bounded search.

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

/-- `suc^k v <= m` -/
partial def leAtom (Γ : Ctx) (v : Option Nat) (k : Nat) (m : Kernel.Lvl) : Option LeCert :=
  let l := sucN k (atomLv v)
  if l = m then some .refl else
  match splitLv m with
  | some (w, j) => lvPath Γ v k w j
  | none =>
    match m with
    | .max a b => firstOf [
        fun _ => (leAtom Γ v k a).map fun c => .trans a c .maxL,
        fun _ => (leAtom Γ v k b).map fun c => .trans b c .maxR]
    | .suc y => firstOf [
        fun _ => match k with
          | k' + 1 => (leAtom Γ v k' y).map .sucMono
          | 0 => none,
        fun _ => (leAtom Γ v k y).map fun c => .trans y c .sucInfl]
    | _ => none

/-- `l <= m`, for `l` with its successors inside its joins -/
partial def leNorm (Γ : Ctx) (l m : Kernel.Lvl) : Option LeCert :=
  if l = m then some .refl else
  match l with
  | .max a b => do pure (.maxLub (← leNorm Γ a m) (← leNorm Γ b m))
  | _ => do
    let (v, k) ← splitLv l
    leAtom Γ v k m

/-- a certificate for `l <= m` -/
def le? (Γ : Ctx) (l m : Kernel.Lvl) : Option LeCert :=
  if l = m then some .refl else
  let (l', c) := pushSuc l
  (leNorm Γ l' m).map fun c' => if l' = l then c' else .trans l' c c'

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
  | .ref i [] => do
    pure (← slotType Γ i, .ref .rRoot)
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
    | some (A, B, cf) => do pure (B.inst a, .app A B cf (← check Γ a A))
    | none => do
      let (Aa, ca) ← infer Γ a
      let (F, cf) ← inferH Γ f (Aa :: hints)
      let (F', e?) ← whnfTy Γ F
      match F' with
      | .pi A B => pure (B.inst a, .app A B (convTo cf F F' e?) (← subsume Γ ca Aa A))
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
    match T' with
    | .sig A B => do
      let c := Cert.pair (← isType Γ A) (← isType (.hyp A :: Γ) B) (← check Γ a A)
        (← check Γ b (B.inst a))
      pure (back c T' e?)
    | _ => none
  | .llam u => do
    let (T', e?) ← whnfTy Γ T
    match T' with
    | .lpi A => pure (back (.llam (← check (.lvl :: Γ) u A)) T' e?)
    | _ => none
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
partial def isType (Γ : Ctx) (A : Tm) : Option Cert :=
  match A with
  | .pi A B => do pure (.tyPi (← isType Γ A) (← isType (.hyp A :: Γ) B))
  | .sig A B => do pure (.tySig (← isType Γ A) (← isType (.hyp A :: Γ) B))
  | .lpi A => do pure (.tyLpi (← isType (.lvl :: Γ) A))
  | .cpi k A => do pure (.tyCpi (← isType (.cstr k :: Γ) A))
  | .letE A t B => do
    pure (.tyLet (← isType Γ A) (← check Γ t A) (← isType (.defn A t :: Γ) B))
  | _ => do
    let (l, c) ← inferUniv Γ A
    pure (.tyUniv l c)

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
  | .ref i [] =>
    match slotDefn Γ i with
    | some (A, b) => do
      let d1 ← convD Γ (.delta .rRoot) A T
      let (t', d2?) ← whnfTm Γ b T args
      pure (t', some (dTrans? b d1 d2?))
    | none => some (t, none)
  | .app f a => do
    let (A, B, cf) ← inferFun Γ f a args
    let (f', df?) ← whnfTm Γ f (.pi A B) (a :: args)
    let ca ← check Γ a A
    let dcong? := df?.map fun df => Cert.dApp A B df (.dRefl ca)
    match f' with
    | .lam b => do
      let step := Cert.beta A B (← isType Γ A) (← check (.hyp A :: Γ) b B) ca
      let d1 := match dcong? with
        | none => step
        | some dc => .dTrans (.app (.lam b) a) dc step
      let d2 ← convD Γ d1 (B.inst a) T
      let (t'', d3?) ← whnfTm Γ (b.inst a) T args
      pure (t'', some (dTrans? (b.inst a) d2 d3?))
    | _ =>
      match dcong? with
      | none => some (t, none)
      | some dc => do pure (.app f' a, some (← convD Γ dc (B.inst a) T))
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
    let (B, cb) ← infer (.defn A t0 :: Γ) b
    let step := Cert.zeta B (← isType Γ A) (← check Γ t0 A) cb
    let d1 ← convD Γ step (B.inst t0) T
    let (t'', d2?) ← whnfTm Γ (b.inst t0) T args
    pure (t'', some (dTrans? (b.inst t0) d1 d2?))
  | _ => some (t, none)

/-- a certificate of `TyEq Γ A B` -/
partial def tyEq (Γ : Ctx) (A B : Tm) : Option Cert :=
  if Tm.eqb A B then do pure (.eqRefl (← isType Γ A)) else do
  let (A', eA?) ← whnfTy Γ A
  let (B', eB?) ← whnfTy Γ B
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
  if Tm.eqb a b then do pure (.dRefl (← check Γ a T)) else do
  let (T', eT?) ← whnfTy Γ T
  let back' (d : Cert) : Cert := match eT? with
    | none => d
    | some e => .dConv T' d (.eqSymm e)
  match T' with
  | .pi A B => do
    let ca ← check Γ a T'
    let cb ← check Γ b T'
    let body ← defEq (.hyp A :: Γ) (.app (a.shift 1) (.var 0)) (.app (b.shift 1) (.var 0)) B
    let la : Tm := .lam (.app (a.shift 1) (.var 0))
    let lb : Tm := .lam (.app (b.shift 1) (.var 0))
    pure (back' (.dTrans la (.eta ca) (.dTrans lb (.dLam (← isType Γ A) body) (.dSymm (.eta cb)))))
  | .sig A B => do
    let ca ← check Γ a T'
    let cb ← check Γ b T'
    let d1 ← defEq Γ (.fst a) (.fst b) A
    let d2 ← defEq Γ (.snd a) (.snd b) (B.inst (.fst a))
    let pa : Tm := .pair (.fst a) (.snd a)
    let pb : Tm := .pair (.fst b) (.snd b)
    let mid := Cert.dPair (← isType Γ A) (← isType (.hyp A :: Γ) B) d1 d2
    pure (back' (.dTrans pa (.pairEta ca) (.dTrans pb mid (.dSymm (.pairEta cb)))))
  | _ => do
    let (a', da?) ← whnfTm Γ a T'
    let (b', db?) ← whnfTm Γ b T'
    let core ← defEqW Γ a' b' T'
    let left := match da? with
      | none => core
      | some da => .dTrans a' da core
    let full := match db? with
      | none => left
      | some db => .dTrans b' left (.dSymm db)
    pure (back' full)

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

/-- the certificate of the validity of one entry after `Γ` -/
def entryCert (Γ : Ctx) : Entry → Option Cert
  | .hyp A => (isType Γ A).map .eHyp
  | .defn A t => do pure (.eDefn (← isType Γ A) (← check Γ t A))
  | .lvl => some .eLvl
  | .cstr _ => some .eCstr
  | _ => none

/-- the certificate of a program after `Γ`, entry by entry -/
def progCert (Γ : Ctx) : Segment → Option Cert
  | [] => some .nil
  | e :: s => do pure (.cons (← entryCert Γ e) (← progCert (e :: Γ) s))

end Unit.Bridge.Emit
