module

public import Unit.Quote

/-!
# Filling hidden arguments

Unit/Fill.lean -- hidden arguments: the Agda-wiki design, without
unification (port of section 12 of Seg.hs).

A declaration may have hidden binders  f {x : A} (y : B) : C ; only uses of
f are read differently: the resolver puts a hole at each hidden position,
and this pass fills the holes before the core sees the term.  A hole is
filled by one-way matching: the domain of a later explicit argument, with
the holes as rigid placeholders, against the inferred type of that
argument; then the result type against the expected type.  The solution
is quoted back into a term of the current scope.

## Main definitions

* `hasHole`: whether a term still needs filling.
* `matchV`: one-way matching of a pattern with placeholders `?m..` against
  a value, structurally and unfolding only when needed.
* `fillC`, `fillI`, `fillT`: filling in checking mode, in inference mode,
  and for types.
* `fillSpine`: an application spine with holes, in two passes (matching,
  then rebuilding).
* `fillInst`, `fillM`: arguments of segments.
* `fillLocal`, `fillGroupE`: let / where groups and mutual groups.
-/

@[expose] public section

namespace Unit

mutual
/-- whether a term still needs filling: a hole, an unresolved member projection, or a split whose arity, kind or recursive positions are not yet known -/
def hasHole (e : Exp) : Bool :=
  match e with
  | .hole => true
  | .projU .. => true
  | .mem _ _ _ a => hasHole a
  | .app a b => hasHole a || hasHole b
  | .lam _ a b => hasHole a || hasHole b
  | .pi _ a b => hasHole a || hasHole b
  | .letE (.mk ⟨us⟩ _) b => unitsHole us || hasHole b
  | .sum _ ix cs => telHole ix || labelsHole cs
  | .con _ as => expsHole as
  | .split _ k bs on => k < 0 || on == .unknown || branchesHole bs
  | .sig _ a b => hasHole a || hasHole b
  | .pair a b => hasHole a || hasHole b
  | .fst a => hasHole a
  | .snd a => hasHole a
  | .proj a _ => hasHole a
  | .idT a x y => hasHole a || hasHole x || hasHole y
  | .refl a => hasHole a
  | .idJ a x c d y p =>
    hasHole a || (hasHole x || (hasHole c || (hasHole d || (hasHole y || hasHole p))))
  | .lpi _ a => hasHole a
  | .llam _ a => hasHole a
  | .lapp a _ => hasHole a
  | .cpi _ a => hasHole a
  | .acc m _ => mHole m
  | .segT m fs => mHole m || fieldsHole fs
  | .new m => mHole m
  | _ => false

/-- whether an expression of a list needs filling -/
def expsHole : List Exp → Bool
  | [] => false
  | a :: as => hasHole a || expsHole as

/-- whether a type of a telescope needs filling -/
def telHole : List (String × Exp) → Bool
  | [] => false
  | (_, a) :: tel => hasHole a || telHole tel

/-- whether a field or a target index of the labels of a sum needs filling -/
def labelsHole : List Label → Bool
  | [] => false
  | .mk _ tel es :: ls => (telHole tel || expsHole es) || labelsHole ls

/-- whether a branch of a split has an unannotated recursive result or a body that needs filling -/
def branchesHole : List Branch → Bool
  | [] => false
  | .mk _ _ rs b :: bs => (rs.any (fun r => r.j < 0) || hasHole b) || branchesHole bs

/-- whether a unit of a list needs filling -/
def unitsHole : List Decl → Bool
  | [] => false
  | u :: us => unitHole u || unitsHole us

/-- whether an argument (a term, not a level) needs filling -/
def argHole : Arg → Bool
  | .tm a => hasHole a
  | _ => false

/-- whether an argument of a list needs filling -/
def argsHole : List Arg → Bool
  | [] => false
  | a :: as => argHole a || argsHole as

/-- whether a fixed parameter of a segment type needs filling -/
def fieldsHole : List (String × Arg) → Bool
  | [] => false
  | (_, a) :: fs => argHole a || fieldsHole fs

/-- whether a segment expression has an argument that needs filling -/
def mHole : MExp → Bool
  | .var _ => false
  | .sub n _ => mHole n
  | .app n as => mHole n || argsHole as

/-- whether a declaration (a definition or a parameter) needs filling -/
def unitHole : Decl → Bool
  | .defn _ _ a b => hasHole a || hasHole b
  | .par _ _ a => hasHole a
  | _ => false
end

/-- an application with a hidden argument of its own (not only inside its
arguments) -/
def spineHoles : Exp → Bool
  | .app _ .hole => true
  | .app f _ => spineHoles f
  | .lapp f _ => spineHoles f
  | _ => false

/-- whether a term is an application (to a term or a level) -/
def isApp : Exp → Bool
  | .app .. | .lapp .. => true
  | _ => false

/-- whether a term is a hole -/
def isHoleExp : Exp → Bool
  | .hole => true
  | _ => false

/-- whether an argument is a hole -/
def isHoleArg : Arg → Bool
  | .tm .hole => true
  | _ => false

/-- a data body filled keeps the shape of the unfilled one -/
def dataShape (b fb : Exp) : Exp :=
  match b with
  | .lam x a b' => .lam x (match fb with | .lam _ a' _ => a' | _ => a)
      (dataShape b' (match fb with | .lam _ _ c => c | _ => b'))
  | .llam x b' => .llam x (dataShape b' (match fb with | .llam _ c => c | _ => b'))
  | .sum i ix cs => match fb with
    | .sum _ ix' cs' => .sum i ix' cs'
    | _ => .sum i ix cs
  | _ => fb

------------------------------------------------------------------------
-- Matching

/-- whether a value is a matching placeholder `?m..` -/
def isHoleV : Val → Bool
  | .const n [] => n.startsWith "?m"
  | _ => false

/-- split a value into its head and its applied arguments (prepended to `as`) -/
def spineV (v : Val) (as : List Val) : Val × List Val :=
  match v with
  | .app f a => spineV f (a :: as)
  | _ => (v, as)

/-- whether a value is a type former (a rigid head that reduction will not change) -/
def primHead : Val → Bool
  | .idT .. | .pi .. | .sig .. | .U _ | .sum .. | .segT .. | .lpi .. | .cpi .. => true
  | _ => false

/-- did weak head normalisation compute something? -/
def progressed (a b : Val) : Bool :=
  match (spineV a []).1 with
  | .ref u _ =>
    match (spineV b []).1 with
    | .ref u' _ => defId u != defId u'
    | _ => true
  | _ =>
    match a, b with
    | .ref .., .ref .. => false
    | .app .., .app .. => false
    | .fst _, .fst _ => false
    | .snd _, .snd _ => false
    | .proj .., .proj .. => false
    | .idJ .., .idJ .. => false
    | .lapp .., .lapp .. => false
    | .ref .., _ => true
    | .app .., _ => true
    | .fst _, _ => true
    | .snd _, _ => true
    | .proj .., _ => true
    | .idJ .., _ => true
    | .lapp .., _ => true
    | _, _ => false

/-- solutions of matching: placeholder names with their values (a name prefixed by `!` records a second solution) -/
abbrev Sols := List (String × Val)

/-- strip the level applications common to the heads of a pattern and a value -/
def peelLapps (hp ht : Val) : Val × Val :=
  match hp, ht with
  | .lapp a _, .lapp b _ => peelLapps a b
  | _, _ => (hp, ht)

/-- one-way matching of a pattern (with placeholders ?m..) against a value,
structurally and without unfolding definitions -/
def matchV (fuel : Nat) (cx : Cx) (p0 t0 : Val) (sols0 : Sols) : Sols :=
  let rec go (fuel : Nat) (k : Int) (p t : Val) (sols : Sols) : Sols :=
    match fuel with
    | 0 => sols
    | fuel + 1 =>
      let goList := fun (k : Int) (as bs : List Val) (sols : Sols) =>
        (as.zip bs).foldl (fun acc (a, b) => go fuel k a b acc) sols
      let under := fun (k : Int) (x : String) (b : Exp) (r : Env) (y : String) (b' : Exp) (r' : Env)
          (sols : Sols) => go fuel (k + 1) (capp fuel x b r (.gen k)) (capp fuel y b' r' (.gen k)) sols
      let sameHead := fun (hp ht : Val) (sols : Sols) => match hp, ht with
        | .gen i, .gen j => if i == j then some sols else none
        | .const a [], .const b [] => if a == b && !isHoleV hp then some sols else none
        | .vvar a .., .vvar b .. => if a == b then some sols else none
        | .ref u _, .ref u' _ => if defId u == defId u' then some (go fuel k hp ht sols) else none
        | .proj a l, .proj b l' => if l == l' && !isHoleV a then some (go fuel k a b sols) else none
        | .fst a, .fst b => if !isHoleV a then some (go fuel k a b sols) else none
        | .snd a, .snd b => if !isHoleV a then some (go fuel k a b sols) else none
        | _, _ => none
      -- a definition applied to a level: the same head
      let sameHeadL := fun (hp ht : Val) (sols : Sols) =>
        let (hp', ht') := peelLapps hp ht
        sameHead hp' ht' sols
      let fallback := fun (_ : Unit) =>
        let t' := whnfFolded fuel t
        let p' := whnfFolded fuel p
        if progressed t t' || progressed p p' then go fuel k p' t' sols
        else if primHead p then
          let t2 := whnf fuel cx.locks t
          if progressed t t2 then go fuel k p t2 sols
          else if primHead t then
            let p2 := whnf fuel cx.locks p
            if progressed p p2 then go fuel k p2 t sols else sols
          else sols
        else if primHead t then
          let p2 := whnf fuel cx.locks p
          if progressed p p2 then go fuel k p2 t sols else sols
        else sols
      let notPair := fun (v : Val) => match whnfFolded fuel v with | .pair .. => false | _ => true
      let notInst := fun (v : Val) => match whnfFolded fuel v with | .inst .. => false | _ => true
      match p, t with
      | .const n [], _ =>
        if n.startsWith "?m" then
          match sols.lookup n with
          | none => (n, t) :: sols
          | some _ => if k == cx.k then ("!" ++ n, t) :: sols else sols
        else fallback ()
      | .pi a x b r, .pi a' y b' r' => under k x b r y b' r' (go fuel k a a' sols)
      | .sig a x b r, .sig a' y b' r' => under k x b r y b' r' (go fuel k a a' sols)
      | .idT a x y, .idT b x' y' => go fuel k y y' (go fuel k x x' (go fuel k a b sols))
      | .refl a, .refl b => go fuel k a b sols
      | .app .., .app .. =>
        let (hp, ap) := spineV p []
        let (ht, at2) := spineV t []
        if ap.length == at2.length then
          match sameHeadL hp ht sols with
          | some sols1 => goList k ap at2 sols1
          | none => fallback ()
        else fallback ()
      | .con c as, .con d bs => if c == d then goList k as bs sols else fallback ()
      | .pair a b, .pair a' b' => go fuel k b b' (go fuel k a a' sols)
      | .pair a b, _ => if notPair t then go fuel k b (vsnd t) (go fuel k a (vfst t) sols) else fallback ()
      | .fst a, .fst b => if !isHoleV a then go fuel k a b sols else fallback ()
      | .snd a, .snd b => if !isHoleV a then go fuel k a b sols else fallback ()
      | .proj a l, .proj b l' => if l == l' && !isHoleV a then go fuel k a b sols else fallback ()
      | .lapp a _, .lapp b _ => go fuel k a b sols
      | .ref u r, .ref u' r' => if defId u == defId u' then goList k (dynVals r) (dynVals r') sols else fallback ()
      | .segT m fs, .segT n gs =>
        if m.id == n.id then goList k (fs.map (·.2)) (gs.map (·.2)) (goList k m.dyn n.dyn sols)
        else fallback ()
      | .inst m r, .inst n r' =>
        if m.id == n.id then
          goList k ((paramNames m.units).map (lookupDyn r)) ((paramNames n.units).map (lookupDyn r'))
            (goList k m.dyn n.dyn sols)
        else if notInst t then
          goList k (m.recordFieldNames.map (lookupDyn r)) (m.recordFieldNames.map (vproj fuel t)) sols
        else fallback ()
      | .inst m r, _ =>
        if notInst t then goList k (m.recordFieldNames.map (lookupDyn r)) (m.recordFieldNames.map (vproj fuel t)) sols
        else fallback ()
      | .sum i d _ _ _, .sum j d' _ _ _ => if i == j then goList k d d' sols else fallback ()
      | _, _ => fallback ()
  go fuel cx.k p0 t0 sols0

------------------------------------------------------------------------
-- Filling

/-- an argument of a spine: a term or a level -/
inductive SArg where
  /-- a term argument -/
  | tm (e : Exp)
  /-- a level argument -/
  | lv (l : Lv)

/-- what pass 1 found for an argument -/
inductive PreE where
  /-- a hidden argument still to be solved -/
  | hole
  /-- an explicit argument, filled (or a hole when postponed to pass 2) -/
  | tm (x : Exp)
  /-- a level argument -/
  | lv (l : Lv)

/-- split a term into its head and its spine of term and level arguments (prepended to `as`) -/
def spineOfE (e : Exp) (as : List SArg) : Exp × List SArg :=
  match e with
  | .app a b => spineOfE a (.tm b :: as)
  | .lapp a l => spineOfE a (.lv l :: as)
  | x => (x, as)

/-- whether a value is a placeholder: a postponed argument `?p..` or a hole `?m..` -/
def isPH : Val → Bool
  | .const n _ => n.startsWith "?p" || n.startsWith "?m"
  | _ => false

/-- the head of a value under applications and projections -/
def headV (v : Val) : Val :=
  match v with
  | .app f _ => headV f
  | .fst a => headV a
  | .snd a => headV a
  | .proj a _ => headV a
  | _ => v

/-- does a domain still mention a placeholder? (shallow: at most three binders deep) -/
def hasPlaceholder (fuel : Nat) (d : Val) : Bool :=
  let rec ph (fuel : Nat) (n : Nat) (v : Val) : Bool :=
    match fuel with
    | 0 => false
    | fuel + 1 =>
      if n == 0 then false else
      match v with
      | .const c _ => isPH (.const c [])
      | .app f a => ph fuel n f || ph fuel n a
      | .pi a x b r => ph fuel n a || ph fuel (n - 1) (capp fuel x b r (.gen (-1)))
      | .sig a x b r => ph fuel n a || ph fuel (n - 1) (capp fuel x b r (.gen (-1)))
      | .idT a x y => ph fuel n a || ph fuel n x || ph fuel n y
      | .ref _ r => (dynVals r).any (ph fuel n)
      | .segT _ fs => fs.any (ph fuel n ·.2)
      | .fst a => ph fuel n a
      | .snd a => ph fuel n a
      | .proj a _ => ph fuel n a
      | .pair a b => ph fuel n a || ph fuel n b
      | .con _ as => as.any (ph fuel n)
      | _ => false
  ph fuel 3 d

/-- the positions of the recursive fields, from the data type -/
def annotate (d c : String) (tel : List (String × Exp)) (rs : List RecR) : Res (List RecR) :=
  let shapes := (tel.zipIdx).filterMap fun ((_, ta), j) => (recShape d ta).map fun n => ((j : Int), (n : Int))
  if rs.isEmpty then pure []
  else if rs.length != shapes.length then
    failWith ("the branch " ++ c ++ " names " ++ toString rs.length ++ " recursive results, but "
      ++ c ++ " has " ++ toString shapes.length ++ " recursive fields")
  else pure ((shapes.zip rs).map fun ((j, n), rr) => RecR.mk j n [] rr.y)

mutual

/-- fill in checking mode -/
def fillC (fuel : Nat) (cx : Cx) (e : Exp) (t0 : Val) : Res Exp :=
  match fuel with
  | 0 => failWith "out of fuel"
  | fuel + 1 =>
    if !hasHole e then pure e else
    let t := cx.force t0
    let fillArgs := fun (as : List Exp) (tel : List (String × Exp)) (r : Env) =>
      let rec go (fuel : Nat) (as : List Exp) (tel : List (String × Exp)) (r : Env) : Res (List Exp) :=
        match fuel with
        | 0 => failWith "out of fuel"
        | fuel + 1 =>
          match as, tel with
          | [], _ => pure []
          | a :: as, (x, ta) :: tel => do
            let a' ← fillC fuel cx a (eval fuel r ta)
            let rest ← go fuel as tel (.var r x (cx.ev a'))
            pure (a' :: rest)
          | as, _ => pure as
      go fuel as tel r
    match e, t with
    | _, .cpi cs a => fillC fuel (cx.addCs cs) e a
    -- a domain not written is the domain of the product, written here
    | .lam x d b, .pi a y bb r => do
      let d' ← fillDomain fuel cx x d a
      let (cx', v) := cx.extVar x a
      (fillC fuel cx' b (capp fuel y bb r v)).map (.lam x d')
    | .llam x b, .lpi y bb r =>
      let (cx', l) := cx.extLvl x
      (fillC fuel cx' b (lcapp fuel y bb r l)).map (.llam x)
    | .pi x a b, .U _ => do
      let a' ← fillC fuel cx a t
      let b' ← fillC fuel (cx.extVar x (cx.ev a')).1 b t
      pure (.pi x a' b')
    | .sig x a b, .U _ => do
      let a' ← fillC fuel cx a t
      let b' ← fillC fuel (cx.extVar x (cx.ev a')).1 b t
      pure (.sig x a' b')
    | .sum i ix cs, .U _ => do
      let cs' ← cs.mapM fun (.mk c tel es) => do
        let tel' ← fillTelIn fuel cx tel t
        let es' ← fillTargets fuel cx tel' ix es
        pure (Label.mk c tel' es')
      pure (.sum i ix cs')
    | .pair a b, .sig ta y bb r => do
      let a' ← fillC fuel cx a ta
      let b' ← fillC fuel cx b (capp fuel y bb r (cx.ev a'))
      pure (.pair a' b')
    | .con c as, .sum _ _ _ cs r =>
      match conOf c cs with
      | some (tel, _) => (fillArgs as tel r).map (.con c)
      | none => pure e
    | .split i k bs on, .pi dom y bb r =>
      let d := cx.force dom
      match splitIndices fuel cx k (bs.map Branch.c) t d with
      | .error msg => failWith msg
      | .ok n =>
        if n > 0 then fillSplitI fuel cx t i n bs
        else if k != 0 then
          let e0 := Exp.split i 0 bs on
          if hasHole e0 then fillC fuel cx e0 t0 else pure e0
        else
          match d with
          | .sum st _ [] cs rs => do
            let bs' ← bs.mapM (fillBranch fuel cx st (cs.map fun l => (l.c, l.tel)) rs (.lam dom y bb r))
            pure (.split i 0 bs' .data)
          | .sum .. => pure (.split i 0 bs .data)
          | _ =>
            match bs with
            | [.mk c xs rs b] =>
              match recordBranch fuel cx d xs with
              | some (cx', el) => do
                let b' ← fillC fuel cx' b (capp fuel y bb r el)
                pure (.split i 0 [.mk c xs rs b'] (recordFieldsOf d))
              | none => pure e
            | _ => pure e
    | .new (.app n as), .segT md fs =>
      let viaNew : Option (Res Exp) :=
        match md.kind with
        | .record hs =>
          if (as.take hs.length).any isHoleArg then
            match checkModHead fuel cx n with
            | .ok md0 =>
              if md0.id == md.id then some do
                let hd ← (hs.zip as).mapM fun (h, a) =>
                  if !isHoleArg a then pure a else
                  match (fs.lookup h).bind (quote cx) with
                  | some q => pure (Arg.tm q)
                  | none => failWith ("new " ++ showM n ++ ": the parameter " ++ h
                      ++ " of the expected type cannot be written here; give it")
                fillC fuel cx (.new (.app n (hd ++ as.drop hs.length))) t0
              else none
            | .error _ => none
          else none
        | .module => none
      match viaNew with
      | some r => r
      | none => fillDefault fuel cx e t
    | .refl a, .idT ta _ _ => (fillC fuel cx a ta).map .refl
    | .letE g b, _ => do
      let (g', cx') ← fillLocal fuel cx g
      (fillC fuel cx' b t).map (.letE g')
    | _, _ => fillDefault fuel cx e t
termination_by structural fuel

/-- fill a term with no special checking rule: an application spine against the expected type, otherwise by inference -/
def fillDefault (fuel : Nat) (cx : Cx) (e : Exp) (t : Val) : Res Exp :=
  match fuel with
  | 0 => failWith "out of fuel"
  | fuel + 1 =>
    if isApp e && !spineHoles e then (fillApp fuel cx e).map (·.1)
    else if isApp e then (fillSpine fuel cx e (some t)).map (·.1)
    else (fillI fuel cx e).map (·.1)
termination_by structural fuel

/-- the targets of a constructor, in the scope of its fields -/
def fillTargets (fuel : Nat) (cx : Cx) (tel ix : List (String × Exp)) (es : List Exp) : Res (List Exp) :=
  match fuel with
  | 0 => failWith "out of fuel"
  | fuel + 1 =>
    if ix.isEmpty || !es.any hasHole then pure es else
    let cxF := tel.foldl (fun c (x, a) => (c.extVar x (c.ev a)).1) cx
    let rec go (fuel : Nat) (r : Env) (ix : List (String × Exp)) (es : List Exp) : Res (List Exp) :=
      match fuel with
      | 0 => failWith "out of fuel"
      | fuel + 1 =>
        match ix, es with
        | (x, ia) :: ix', a :: es' => do
          let a' ← fillC fuel cxF a (eval fuel r ia)
          let rest ← go fuel (.var r x (cxF.ev a')) ix' es'
          pure (a' :: rest)
        | _, es' => pure es'
    go fuel cxF.env ix es
termination_by structural fuel

/-- fill a branch of a split on a data type (without indices), in the context of its fields and recursive results -/
def fillBranch (fuel : Nat) (cx : Cx) (st : String) (cs : List (String × List (String × Exp))) (r : Env)
    (f : Val) (b : Branch) : Res Branch :=
  match fuel with
  | 0 => failWith "out of fuel"
  | fuel + 1 =>
    match b with
    | .mk c xs rs body =>
      match cs.lookup c with
      | none => pure b
      | some tel => do
        let rs' ← annotate (sumDef st) c tel rs
        let (cx', vs) ← openTel cx xs tel r
        let cx'' ← recCx fuel cx' st c tel r f vs rs'
        let body' ← fillC fuel cx'' body (vapp fuel f (.con c vs))
        pure (.mk c xs rs' body')
termination_by structural fuel

/-- a split on a family with k indices -/
def fillSplitI (fuel : Nat) (cx : Cx) (t : Val) (si : String) (k : Nat) (bs : List Branch) : Res Exp :=
  match fuel with
  | 0 => failWith "out of fuel"
  | fuel + 1 =>
    let (cxI, _, rest) := peelGens cx k t
    match cxI.force rest with
    | .pi dom .. =>
      match cxI.force dom with
      | .sum st _ _ cs r => do
        let bs' ← bs.mapM (fillBranchI fuel cx cxI t si k st cs r)
        pure (.split si k bs' .data)
      | _ => failWith "split: not on an indexed family (internal)"
    | _ => failWith "split: not on an indexed family (internal)"
termination_by structural fuel

/-- fill a branch of a split on an indexed family, computing the indices of its recursive results -/
def fillBranchI (fuel : Nat) (_cx cxI : Cx) (t : Val) (si : String) (k : Nat) (st : String) (cs : List Label)
    (r : Env) (b : Branch) : Res Branch :=
  match fuel with
  | 0 => failWith "out of fuel"
  | fuel + 1 =>
    match b with
    | .mk c xs rs body =>
      match conOf c cs with
      | none => pure b
      | some (tel, es) => do
        let rs0 ← annotate (sumDef st) c tel rs
        let (cx', vs) ← openTel cxI xs tel r
        let ivs := es.map (eval fuel (telEnv r tel vs))
        let cx'' := { cx' with env := recIdxBind si ivs cx'.env }
        let rs' ← rs0.mapM fun (.mk j n _ y) => do
          let jn := j.toNat
          let (cxY, vals) := fieldIdx cx'' si c j k (telEnv r (tel.take jn) vs) (tel.getD jn ("", .hole)).2
          let es' ← vals.mapM fun v => match quote cxY v with
            | some q => pure q
            | none => failWith ("split: the index  " ++ cxY.showV v ++ "  of the recursive field "
                ++ toString (jn + 1) ++ " of " ++ c ++ " cannot be written in the branch")
          pure (RecR.mk j n es' y)
        let cx3 ← recCxI fuel cx'' si st c k tel r t vs rs'
        let body' ← fillC fuel cx3 body (motiveAt cxI t (ivs ++ [.con c vs]))
        pure (.mk c xs rs' body')
termination_by structural fuel

/-- fill a telescope whose types are checked against the universe `t` -/
def fillTelIn (fuel : Nat) (cx : Cx) (tel : List (String × Exp)) (t : Val) : Res (List (String × Exp)) :=
  match fuel with
  | 0 => failWith "out of fuel"
  | fuel + 1 =>
    match tel with
    | [] => pure []
    | (x, a) :: tel => do
      let a' ← fillC fuel cx a t
      let rest ← fillTelIn fuel (cx.extVar x (cx.ev a')).1 tel t
      pure ((x, a') :: rest)
termination_by structural fuel

/-- fill a type (possibly large) -/
def fillT (fuel : Nat) (cx : Cx) (e : Exp) : Res Exp :=
  match fuel with
  | 0 => failWith "out of fuel"
  | fuel + 1 =>
    if !hasHole e then pure e else
    match e with
    | .pi x a b => do
      let a' ← fillT fuel cx a
      let b' ← fillT fuel (cx.extVar x (cx.ev a')).1 b
      pure (.pi x a' b')
    | .sig x a b => do
      let a' ← fillT fuel cx a
      let b' ← fillT fuel (cx.extVar x (cx.ev a')).1 b
      pure (.sig x a' b')
    | .lpi x a => (fillT fuel (cx.extLvl x).1 a).map (.lpi x)
    | .cpi cs a => (fillT fuel (cx.addCs (cs.map (evalCs cx.env))) a).map (.cpi cs)
    | .letE g b => do
      let (g', cx') ← fillLocal fuel cx g
      (fillT fuel cx' b).map (.letE g')
    -- a segment type is a type even when it is large (a free parameter not
    -- in a universe), as in checkType: fill its module and arguments
    -- without inferring its type
    | .segT m fs => do
      let m' ← fillM fuel cx m
      let md ← checkModHead fuel cx m'
      let fs' ← fillInst fuel cx md.env (itemUnits md) (fs.map fun (x, a) => (some x, a))
      pure (.segT m' (fs'.filterMap fun (x, a) => x.map (·, a)))
    | _ => (fillI fuel cx e).map (·.1)
termination_by structural fuel

/-- fill in inference mode; returns the filled term and its type -/
def fillI (fuel : Nat) (cx : Cx) (e : Exp) : Res (Exp × Val) :=
  match fuel with
  | 0 => failWith "out of fuel"
  | fuel + 1 =>
    if !hasHole e then do
      let t ← inferD fuel cx e
      pure (e, t)
    else
    let retype := fun (r : Res Exp) => do
      let e' ← r
      let t ← inferD fuel cx e'
      pure (e', t)
    if isApp e && !spineHoles e then fillApp fuel cx e else
    if isApp e then fillSpine fuel cx e none else
    match e with
    | .pi .. => retype (fillT fuel cx e)
    -- an abstraction is checked, never inferred (the core says so)
    | .lam .. => retype (pure e)
    | .sig .. => retype (fillT fuel cx e)
    | .idT a x y => do
      let (a', _) ← fillI fuel cx a
      let va := cx.ev a'
      let x' ← fillC fuel cx x va
      let y' ← fillC fuel cx y va
      retype (pure (.idT a' x' y'))
    | .refl a => do let (a', _) ← fillI fuel cx a; retype (pure (.refl a'))
    | .fst a => do let (a', _) ← fillI fuel cx a; retype (pure (.fst a'))
    | .snd a => do let (a', _) ← fillI fuel cx a; retype (pure (.snd a'))
    | .proj a l => do let (a', _) ← fillI fuel cx a; retype (pure (.proj a' l))
    | .projU a l => do
      let (a', ta) ← fillI fuel cx a
      match cx.force ta with
      | .segT md fs =>
        let fixedCase : Option (Res (Exp × Val)) :=
          match fs.lookup l with
          | some v =>
            match v with
            | .lvl _ => none
            | _ => match quote cx v with
              | some e' => some do
                let t ← inferD fuel cx (.proj a' l)
                match check fuel cx e' t with
                | .ok () => pure (e', t)
                | .error _ => pure (.proj a' l, t)
              | none => none
          | none => none
        match fixedCase with
        | some r => r
        | none =>
          if md.isDerived l then
            match quote cx (.segT md []) with
            | some (.segT me _) => do
              let args ← (paramNames md.headUnits).mapM fun p =>
                match fs.lookup p with
                | some (.lvl lv) =>
                  match quote cx (.U lv) with
                  | some (.U lv') => pure (Arg.lv lv')
                  | _ => failWith ("cannot write the level of " ++ p)
                | some v => match quote cx v with
                  | some q => pure (Arg.tm q)
                  | none => failWith ("cannot write the parameter " ++ p)
                | none => failWith ("the parameter " ++ p ++ " of the record is not known")
              retype (pure (.mem me args l a'))
            | _ =>
              match cx.ev a' with
              | .vvar .. => retype (pure (.proj a' l))
              | _ => failWith ("the member " ++ l ++ " of " ++ pretty a' ++ ": its record "
                  ++ shortId md.id ++ " cannot be named here (bring it into scope)")
          else retype (pure (.proj a' l))
      | _ => retype (pure (.proj a' l))
    | .letE g b => do
      let (g', cx') ← fillLocal fuel cx g
      let (b', tb) ← fillI fuel cx' b
      pure (.letE g' b', tb)
    | .idJ a x c d y p => do
      let (a', _) ← fillI fuel cx a
      let va := cx.ev a'
      let x' ← fillC fuel cx x va
      let vx := cx.ev x'
      let c' ← match c with
        | .lam z dz (.lam q dq body) => do
          let dz' ← if isHoleExp dz then pure a' else fillT fuel cx dz
          let (cx1, vz) := cx.extVar z va
          let dq' ← if isHoleExp dq then pure (Exp.idT a' x' (.var z)) else fillT fuel cx1 dq
          let (cx2, _) := cx1.extVar q (.idT va vx vz)
          (fillT fuel cx2 body).map fun b => .lam z dz' (.lam q dq' b)
        | .lam z dz body => do
          -- a motive with one binder (see checkMotive)
          let dz' ← if isHoleExp dz then pure a' else fillT fuel cx dz
          let (cx1, _) := cx.extVar z va
          (fillI fuel cx1 body).map fun (b, _) => .lam z dz' b
        | _ => (fillI fuel cx c).map (·.1)
      let vc := cx.ev c'
      let d' ← fillC fuel cx d (vapp fuel (vapp fuel vc vx) (.refl vx))
      let y' ← fillC fuel cx y va
      let p' ← fillC fuel cx p (.idT va vx (cx.ev y'))
      pure (.idJ a' x' c' d' y' p', vapp fuel (vapp fuel vc (cx.ev y')) (cx.ev p'))
    | .acc m x => do
      let m' ← fillM fuel cx m
      retype (pure (.acc m' x))
    | .segT m fs => do
      let m' ← fillM fuel cx m
      let md ← checkModHead fuel cx m'
      let fs' ← fillInst fuel cx md.env (itemUnits md) (fs.map fun (x, a) => (some x, a))
      retype (pure (.segT m' (fs'.filterMap fun (x, a) => x.map (·, a))))
    | .new m => do
      let m' ← fillM fuel cx m
      retype (pure (.new m'))
    | _ => failWith ("cannot infer the hidden arguments in  " ++ pretty e
        ++ "\n  (give a type, or the arguments as {e})")
termination_by structural fuel

/-- fill the arguments of a segment expression against the segment's parameters -/
def fillM (fuel : Nat) (cx : Cx) (m : MExp) : Res MExp :=
  match fuel with
  | 0 => failWith "out of fuel"
  | fuel + 1 =>
    match m with
    | .var _ => pure m
    | .sub n x => (fillM fuel cx n).map (.sub · x)
    | .app n as =>
      if !as.any argHole then (fillM fuel cx n).map (.app · as)
      else do
        let n' ← fillM fuel cx n
        let md ← checkModHead fuel cx n'
        let as' ← fillInst fuel cx md.env (itemUnits md) (as.map fun a => (none, a))
        pure (.app n' (as'.map (·.2)))
termination_by structural fuel

/-- arguments against the parameters of a segment body, in order -/
def fillInst (fuel : Nat) (cx : Cx) (r0 : Env) (us0 : List Item) (as0 : List (Option String × Arg)) :
    Res (List (Option String × Arg)) :=
  match fuel with
  | 0 => failWith "out of fuel"
  | fuel + 1 =>
    let named := as0.any (·.1.isSome)
    let rec go (fuel : Nat) (r : Env) (us : List Item) (as : List (Option String × Arg)) :
        Res (List (Option String × Arg)) :=
      match fuel with
      | 0 => failWith "out of fuel"
      | fuel + 1 =>
        let pick := fun (x : String) =>
          if named then (as.filter (fun p => p.1 == some x), as) else (as.take 1, as.drop 1)
        match us, as with
        | [], _ => pure []
        | _, [] => if !named then pure [] else pure []
        | .grp g :: us, as => go fuel (mkGroup fuel r g) us as
        | .one u :: us, as =>
          match u with
          | .par i x a =>
            let (mine, rest) := pick x
            match mine with
            | (n, .tm e) :: _ => do
              let e' ← inCtx ("in the argument for " ++ x) (fillC fuel cx e (eval fuel r a))
              let more ← go fuel (.var r x (cx.ev e')) us rest
              pure ((n, .tm e') :: more)
            | (n, .lv l) :: _ => do
              let more ← go fuel r us rest
              pure ((n, .lv l) :: more)
            | [] => go fuel (.var r x (.const ("?" ++ i) [])) us rest
          | .lvl x =>
            let (mine, rest) := pick x
            match mine with
            | (n, .lv l) :: _ => do
              let more ← go fuel (.lvl r x (evalLv cx.env l)) us rest
              pure ((n, .lv l) :: more)
            | p :: _ => do
              let more ← go fuel r us rest
              pure (p :: more)
            | [] => go fuel r us rest
          | .mod .. | .inst .. => go fuel (mkGroup fuel r (mkGrp [u])) us as
          | _ => go fuel r us as
    go fuel r0 us0 as0
termination_by structural fuel

/-- a let / where group, filled in its own context -/
def fillLocal (fuel : Nat) (cx : Cx) (g : Grp) : Res (Grp × Cx) :=
  match fuel with
  | 0 => failWith "out of fuel"
  | fuel + 1 => do
    let (us', cx', errs) := fillGroupE fuel cx g.units.toList
    match errs.flatten with
    | m :: _ => .error m
    | [] => pure (mkGrp us', cx')
termination_by structural fuel

/-- A mutual group: each member is filled in the context of the group, its
earlier siblings filled.  On an error the unit keeps its unfilled form and
the error is reported. -/
def fillGroupE (fuel : Nat) (cx : Cx) (us : List Decl) : List Decl × Cx × List (List String) :=
  match fuel with
  | 0 => (us, cx, us.map fun _ => ["out of fuel"])
  | fuel + 1 => Id.run do
    let g0 := mkGrp us
    let idx := g0.idx
    let mut arr := g0.units
    let mut errs : Array (List String) := #[]
    let mut tys := cx.tys
    for k in [0:arr.size] do
      match arr[k]! with
      | u@(.defn i x a b) =>
        let r1 := mkGroup fuel cx.env (.mk arr idx)
        let cx1 : Cx := { cx with env := r1, tys := tys }
        let ta := inCtx ("in the type of " ++ x) (fillT fuel cx1 a)
        let a' := match ta with | .ok a' => a' | .error _ => unfilledHoles a
        arr := arr.set! k (.defn i x a' b)
        let r2 := mkGroup fuel cx.env (.mk arr idx)
        tys := tys.insert i (eval fuel r2 a')
        let cx2 : Cx := { cx with env := r2, tys := tys }
        let cxb := if isDataDef u then { cx2 with dataFill := [i] } else cx2
        let tb := inCtx ("in the definition of " ++ x) (fillC fuel cxb b (cx2.ev a'))
        let b' := dataShape b (match tb with | .ok b' => b' | .error _ => unfilledHoles b)
        arr := arr.set! k (.defn i x a' b')
        let es := (match ta with | .error m => [m] | .ok _ => []) ++ (match tb with | .error m => [m] | .ok _ => [])
        errs := errs.push es
      | _ => errs := errs.push []
    let us' := arr.toList
    let cxF := enterGroup fuel cx (.mk arr idx)
    return (us', cxF, errs.toList)
termination_by structural fuel

/-- the domain of an abstraction over `x` checked against a product with the
domain `a`: as written, or, when it is not written, `a` written back (with
names only first; only then may a definition with no name here be written as
its body) -/
def fillDomain (fuel : Nat) (cx : Cx) (x : String) (d : Exp) (a : Val) : Res Exp :=
  match fuel with
  | 0 => failWith "out of fuel"
  | fuel + 1 =>
    if !isHoleExp d then fillT fuel cx d else
    let sc := scopeOf cx
    match quoteWith fuel { sc with unfold := false } a with
    | some q => pure q
    | none => match quoteWith fuel sc a with
      | some q => pure q
      | none => failWith ("the domain of the abstraction over " ++ binderName x
          ++ " cannot be written here: no name for  " ++ ((quoteBlame cx a).take 300).toString
          ++ "\n  give it as  \\ (" ++ binderName x ++ " : A) -> ..")
termination_by structural fuel

/-- An application with holes only inside its arguments (in the domain of an
abstraction, say): nothing to match; each argument is filled against its
domain, and an argument without holes is left as it is. -/
def fillApp (fuel : Nat) (cx : Cx) (e0 : Exp) : Res (Exp × Val) :=
  match fuel with
  | 0 => failWith "out of fuel"
  | fuel + 1 => do
    -- constraint products are discharged along the way
    let pi' := fun (t : Val) =>
      let rec go (fuel : Nat) (t : Val) : Val :=
        match fuel with
        | 0 => .err "out of fuel"
        | fuel + 1 =>
          match cx.force t with
          | .cpi cs a => if cs.all cx.th.validCstr then go fuel a else .cpi cs a
          | t' => t'
      go fuel t
    let rec spine (fuel : Nat) (e : Exp) : Res (Exp × Val) :=
      match fuel with
      | 0 => failWith "out of fuel"
      | fuel + 1 =>
        match e with
        | .app f a => do
          let (f', tf) ← spine fuel f
          match pi' tf with
          | .pi dom y b r => do
            let a' ← fillC fuel cx a dom
            pure (.app f' a', capp fuel y b r (cx.ev a'))
          | t' => failWith ("not a function: " ++ pretty f ++ "\n  it has type " ++ cx.showV t')
        | .lapp f l => do
          let (f', tf) ← spine fuel f
          match pi' tf with
          | .lpi y b r => pure (.lapp f' l, lcapp fuel y b r (evalLv cx.env l))
          | t' => failWith ("not level-polymorphic: " ++ pretty f ++ "\n  it has type " ++ cx.showV t')
        | _ => fillI fuel cx e
    let (e', t) ← spine fuel e0
    -- the type unforced (names survive, for writing solutions back), its
    -- constraint products discharged (no definition unfolds to one)
    let rec dis (fuel : Nat) (t : Val) : Val :=
      match fuel with
      | 0 => t
      | fuel + 1 =>
        match whnfFolded fuel t with
        | .cpi cs a => if cs.all cx.th.validCstr then dis fuel a else t
        | _ => t
    pure (e', dis fuel t)
termination_by structural fuel

/-- An application spine with holes.  Pass 1 walks the head's type with the
holes as rigid placeholders and matches; the solutions are quoted; pass 2
rebuilds the spine and fills the arguments that could not be inferred. -/
def fillSpine (fuel : Nat) (cx : Cx) (e : Exp) (mexp : Option Val) : Res (Exp × Val) :=
  match fuel with
  | 0 => failWith "out of fuel"
  | fuel + 1 => do
    let (h, args) := spineOfE e []
    let (h', th) ← fillI fuel cx h
    let hole := fun (i : Nat) => "?m" ++ toString i
    let sc := scopeOf cx
    -- each explicit argument is inferred once (lazily)
    let inferredArr : Array (Option (Thunk (Res (Exp × Val)))) :=
      (args.map fun a => match a with
        | .tm x => if isHoleExp x then none else some (Thunk.mk fun _ => fillI fuel cx x)
        | .lv _ => none).toArray
    let pi' := fun (t : Val) =>
      let rec go (fuel : Nat) (t : Val) : Val :=
        match fuel with
        | 0 => .err "out of fuel"
        | fuel + 1 =>
          match cx.force t with
          | .cpi cs a => if cs.all cx.th.validCstr then go fuel a else .cpi cs a
          | t' => t'
      go fuel t
    let rec pass1 (fuel : Nat) (known : Sols) (th : Val) (as : List SArg) (i : Nat) (sols : Sols) :
        Res (Sols × List (Nat × PreE) × Val) :=
      match fuel with
      | 0 => failWith "out of fuel"
      | fuel + 1 =>
        match as with
        | [] => pure (sols, [], th)
        | a :: as' =>
          let tpi := pi' th
          match a, tpi with
          | .lv l, .lpi x b r => do
            let (s, pre, rt) ← pass1 fuel known (lcapp fuel x b r (evalLv cx.env l)) as' (i + 1) sols
            pure (s, (i, .lv l) :: pre, rt)
          | .tm .hole, .pi _ x b r => do
            let v := (known.lookup (hole i)).getD (.const (hole i) [])
            let (s, pre, rt) ← pass1 fuel known (capp fuel x b r v) as' (i + 1) sols
            pure (s, (i, .hole) :: pre, rt)
          | .tm x, .pi dom y b r =>
            let inf := match inferredArr[i]? with
              | some (some th) => th.get
              | _ => fillI fuel cx x
            match inf with
            | .ok (x', tx) => do
              let sols1 := matchV fuel cx dom tx sols
              let (s, pre, rt) ← pass1 fuel known (capp fuel y b r (cx.ev x')) as' (i + 1) sols1
              pure (s, (i, .tm x') :: pre, rt)
            | .error _ =>
              let lamCase : Option (Res (Sols × List (Nat × PreE) × Val)) :=
                match x, pi' dom with
                | .lam z dz body, .pi a zx zb zr =>
                  if hasPlaceholder fuel a then none else
                  match fillDomain fuel cx z dz a with
                  | .error _ => none
                  | .ok dz' =>
                  let (cxz, vz) := cx.extVar z a
                  match fillI fuel cxz body with
                  | .ok (body', tb) => some do
                    let sols1 := matchV fuel cxz (capp fuel zx zb zr vz) tb sols
                    let x' := Exp.lam z dz' body'
                    let (s, pre, rt) ← pass1 fuel known (capp fuel y b r (cx.ev x')) as' (i + 1) sols1
                    pure (s, (i, .tm x') :: pre, rt)
                  | .error _ => none
                | _, _ => none
              match lamCase with
              | some res => res
              | none =>
                let checked : Option Exp :=
                  if hasPlaceholder fuel dom then none else
                  match fillC fuel cx x dom with
                  | .ok x' => some x'
                  | .error _ => none
                match checked with
                | some x' => do
                  let (s, pre, rt) ← pass1 fuel known (capp fuel y b r (cx.ev x')) as' (i + 1) sols
                  pure (s, (i, .tm x') :: pre, rt)
                | none => do
                  let (s, pre, rt) ← pass1 fuel known (capp fuel y b r (.const ("?p" ++ toString i) [])) as' (i + 1) sols
                  pure (s, (i, .tm .hole) :: pre, rt)
          | _, t' =>
            if isPH (headV t') then
              -- the type is not known yet: stop here, a later round continues
              pure (sols, ((List.range (as'.length + 1)).map fun j => (i + j, PreE.tm .hole)), th)
            else failWith ("too many arguments for " ++ pretty e ++ "\n  at type " ++ cx.showV t')
    let nsol := fun (s : Sols) => (s.filter fun (n, _) => !n.startsWith "!").length
    let rec rounds (fuel : Nat) (sols : Sols) (n : Nat) : Res (Sols × List (Nat × PreE)) :=
      match fuel with
      | 0 => failWith "out of fuel"
      | fuel + 1 => do
        let (sols1, pre, rt) ← pass1 fuel sols th args 0 sols
        -- the expected type only fills holes the arguments left open
        let sols2 := match mexp with
          | none => sols1
          | some t =>
            let new := matchV fuel cx rt t sols1
            let added := new.take (new.length - sols1.length)
            added.filter (fun (nm, _) => !nm.startsWith "!") ++ sols1
        if nsol sols2 > nsol sols && n < 8 then rounds fuel sols2 (n + 1)
        else pure (sols2, pre)
    let (sols', pre) ← rounds fuel [] 0
    -- a second solution that can be written here must agree with the first
    let conflict := sols'.findSome? fun (n, w) =>
      if n.startsWith "!" then
        let n0 := (n.drop 1).toString
        match sols'.lookup n0 with
        | some v =>
          if !conv fuel cx.cc v w && !conv fuel { cx.cc with s := {} } v w then
            match quoteWith fuel sc v, quoteWith fuel sc w with
            | some qv, some qw => some (n0, qv, qw)
            | _, _ => none
          else none
        | none => none
      else none
    match conflict with
    | some (n, qv, qw) =>
      let idx := ((n.drop 2).toString.toNat?).getD 0
      failWith ("hidden argument " ++ toString (1 + idx) ++ " of " ++ pretty h
        ++ " is determined differently by two arguments:\n    " ++ pretty qv
        ++ "\n  and\n    " ++ pretty qw ++ "\n  give it as {e}")
    | none => pure ()
    let qs ← (pre.filter fun (_, p) => match p with | .hole => true | _ => false).mapM fun (i, _) =>
      match sols'.lookup (hole i) with
      | some v =>
        match quoteWith fuel { sc with unfold := false } v with
        | some q => pure (i, q)
        | none => match quoteWith fuel sc v with
          | some q => pure (i, q)
          | none => failWith ("hidden argument " ++ toString (i + 1) ++ " of " ++ pretty h
              ++ " was found, but it cannot be written in this scope: "
              ++ "no name for  " ++ ((quoteBlame cx v).take 300).toString
              ++ "\n  give it as {e}")
      | none => failWith ("cannot infer hidden argument " ++ toString (i + 1) ++ " of "
          ++ pretty h ++ "; give it as {e}\n  in  " ++ ((pretty e).take 300).toString)
    -- strict positivity: a solution mentioning the data type being defined
    match qs.find? (fun (_, q) => (freeNamesE q).any cx.dataFill.contains) with
    | some (i, q) => failWith ("hidden argument " ++ toString (i + 1) ++ " of " ++ pretty h ++ " is  "
        ++ pretty q ++ " , the data type being defined: in a constructor field"
        ++ " it occurs only as  d ps  or  (ys : Psi) -> d ps  (strict positivity)")
    | none => pure ()
    -- pass 2: rebuild, filling postponed explicit arguments by checking
    let rec pass2 (fuel : Nat) (acc : Exp) (th : Val) (as : List (Nat × SArg)) : Res (Exp × Val) :=
      match fuel with
      | 0 => failWith "out of fuel"
      | fuel + 1 =>
        match as with
        | [] => pure (acc, th)
        | (i, a) :: as =>
          match a, pi' th, pre.lookup i with
          | .lv l, .lpi x b r, _ => pass2 fuel (.lapp acc l) (lcapp fuel x b r (evalLv cx.env l)) as
          | .tm .hole, .pi _ x b r, some .hole =>
            let q := (qs.lookup i).getD .hole
            pass2 fuel (.app acc q) (capp fuel x b r (cx.ev q)) as
          | .tm x, .pi dom y b r, some (.tm .hole) => do
            let x' ← fillC fuel cx x dom
            pass2 fuel (.app acc x') (capp fuel y b r (cx.ev x')) as
          | .tm _, .pi _ y b r, some (.tm x') => pass2 fuel (.app acc x') (capp fuel y b r (cx.ev x')) as
          | _, _, _ => failWith ("hidden arguments: malformed application " ++ pretty e)
    let (e', t) ← pass2 fuel h' th (args.zipIdx.map fun (a, i) => (i, a))
    let rec dischargeT (fuel : Nat) (t : Val) : Val :=
      match fuel with
      | 0 => t
      | fuel + 1 =>
        match cx.force t with
        | .cpi cs a => if cs.all cx.th.validCstr then dischargeT fuel a else t
        | _ => t
    pure (e', dischargeT fuel t)
termination_by structural fuel

end

/-- fill a segment argument by inference -/
def fillArg (fuel : Nat) (cx : Cx) (a : Arg) : Res Arg :=
  match a with
  | .tm x => if hasHole x then (fillI fuel cx x).map (Arg.tm ·.1) else pure a
  | _ => pure a

end Unit
