module

public import UnitProof.Kernel.Split

/-!
# Presupposition

UnitProof/Kernel/Presupposition.lean -- from the facts the models give
(`ModelFacts`), the type of a typed term is a type, the sides of an equation
of types are types, and the sides of an equation of terms have its type
(which is a type).

## Main results

* `Unit.Kernel.HasType.presup`, `Unit.Kernel.TyEq.presup`,
  `Unit.Kernel.DefEq.presup`.
-/

@[expose] public section

namespace Unit.Kernel

/-! ## The cases of data types, records and instances (to be proved) -/

theorem HasType.jBeta_body (M : ModelFacts) {Γ : Ctx} {A x C d T : Tm}
    (h : HasType Γ (.J A x C d x (.refl x)) T) : HasType Γ d T := by
  have key : ∀ {Γ : Ctx} {t T : Tm}, Tail Γ t T →
      ∀ A x C d, t = .J A x C d x (.refl x) → HasType Γ d T := by
    intro Γ t T ht
    induction ht with
    | head hh =>
      intro A x C d he
      subst he
      obtain ⟨_, _, _, _, _, hd, _, _, rfl⟩ := hh
      exact hd
    | collapse hv hl hle => intros; exact .collapse hv hl hle
    | conv _ hT ih => intro A x C d he; exact .conv (ih A x C d he) hT
    | cumul _ hle hm ih => intro A x C d he; exact .cumul (ih A x C d he) hle hm
    | cpiIntro hc _ ih =>
      intro A x C d he
      subst he
      exact .cpiIntro hc (ih (A.shift 1) (x.shift 1) (C.shift 1) (d.shift 1) rfl)
    | cpiElim _ hc ih => intro A x C d he; exact .cpiElim (ih A x C d he) hc
    | fixVal ht hT hr hsub hd ih =>
      intro A x C d he
      subst he
      have hdt := ih _ _ _ _ rfl
      have hJ := ht.hasType
      have hJd : DefEq _ _ _ _ := DefEq.jBeta hJ
      refine .fixVal hdt hT hr hsub fun k A0 v hk hv => ?_
      have e1 := DefEq.proj hJd hr hk rfl
      have e2 := hd k A0 v hk hv
      exact .conv (.trans (.symm e1) e2) (TyEq.projVals M hJd hJ hr hk rfl (.univ hT))
  exact key h.gen _ _ _ _ rfl

theorem DefEq.refArgs_typed (M : ModelFacts) {Γ : Ctx} {i : Nat} {st rest : List Step}
    {as as' : List Arg} {k : Nat} {s : Segment} {e : Entry} {A : Tm}
    (h1 : RefOK Γ i (st ++ Step.mk as k :: rest)) (h2 : RefOK Γ i (st ++ Step.mk as' k :: rest))
    (hr : resolve Γ i st = some (.seg .module s))
    (hsa : SegArgsEq Γ (fun j => .ref i (st ++ [Step.mk as j])) [] s as as')
    (hre : resolve Γ i (st ++ Step.mk as k :: rest) = some e) (he : e.typeOf = some A) :
    HasType Γ (.ref i (st ++ Step.mk as' k :: rest)) A := by
  rcases M.instFunct h1 h2 hr hsa hre he with hc | ⟨e', A', hre', he', hT⟩
  · exact hc.hasType
  · exact .conv (.ref h2 hre' he') hT

theorem DefEq.J_typed (M : ModelFacts) {Γ : Ctx} {A A' x x' C C' d d' y y' p p' : Tm} {l m : Lvl}
    (h1 : DefEq Γ A A' (.U l)) (h2 : DefEq Γ x x' A)
    (h3 : DefEq Γ C C' (.pi A (.pi (.id (A.shift 1) (x.shift 1) (.var 0)) (.U (Lvl.shift 2 m)))))
    (h4 : DefEq Γ d d' (apps C [x, .refl x])) (h5 : DefEq Γ y y' A) (h6 : DefEq Γ p p' (.id A x y))
    (tA : HasType Γ A (.U l)) (tx : HasType Γ x A)
    (tCT : IsType Γ (.pi A (.pi (.id (A.shift 1) (x.shift 1) (.var 0)) (.U (Lvl.shift 2 m)))))
    (t1 : HasType Γ A' (.U l)) (t2 : HasType Γ x' A)
    (t3 : HasType Γ C' (.pi A (.pi (.id (A.shift 1) (x.shift 1) (.var 0)) (.U (Lvl.shift 2 m)))))
    (t4 : HasType Γ d' (apps C [x, .refl x])) (t5 : HasType Γ y' A) (t6 : HasType Γ p' (.id A x y)) :
    HasType Γ (.J A' x' C' d' y' p') (apps C [y, p]) := by
  have hv := tA.valid
  have eA : TyEq Γ A A' := .univ h1
  rcases M.piInv tCT with hc | ⟨hAt, hI⟩
  · exact hc.hasType
  rcases M.piInv hI with hc | ⟨hId, hU⟩
  · exact (hc.strip (fun _ h => by cases h)).hasType
  -- the motive's type at `A'` and `x'`
  have hvA : ValidContext (.hyp A :: Γ) := .hyp hAt
  have w1 := DefEq.wk (.hyp A) h1 0 (Nat.zero_le _) (by simpa using hvA)
  have w2 := DefEq.wk (.hyp A) h2 0 (Nat.zero_le _) (by simpa using hvA)
  simp only [Ctx.ins] at w1 w2
  simp only [← Tm.shift1_eq] at w1 w2
  have hvar : HasType (.hyp A :: Γ) (.var 0) (A.shift 1) :=
    .ref (.root hvA (by simp)) (by rw [resolve_nil, Ctx.lookup_zero, Entry.rename_hyp]) rfl
  have eId : TyEq (.hyp A :: Γ) (.id (A.shift 1) (x.shift 1) (.var 0))
      (.id (A'.shift 1) (x'.shift 1) (.var 0)) := by
    have := DefEq.id w1 w2 (.refl hvar)
    exact .univ this
  have eCT : TyEq Γ (.pi A (.pi (.id (A.shift 1) (x.shift 1) (.var 0)) (.U (Lvl.shift 2 m))))
      (.pi A' (.pi (.id (A'.shift 1) (x'.shift 1) (.var 0)) (.U (Lvl.shift 2 m)))) :=
    .pi eA (.pi eId (.refl hU))
  have eD : TyEq Γ (apps C [x, .refl x]) (apps C' [x', .refl x']) :=
    .univ (DefEq.motiveApps h3 h2 (.refl' tA h2))
  have eP : TyEq Γ (.id A x y) (.id A' x' y') := .univ (.id h1 h2 h5)
  have hJ := HasType.J t1 (.conv t2 eA) (.conv t3 eCT) (.conv t4 eD) (.conv t5 eA) (.conv t6 eP)
  exact .conv hJ (.symm (.univ (DefEq.motiveApps h3 h5 h6)))


/-! ## Presupposition -/

mutual

/-- **Presupposition** for typing: the type of a typed term is a type. -/
theorem HasType.presup (M : ModelFacts) {Γ : Ctx} {t A : Tm} : HasType Γ t A → IsType Γ A
  | .ref h1 h2 h3 => HasType.ref_isType M h1 h2 h3
  | .univ hv hl => IsType.U hv (.suc hl)
  | .collapse hv hl hle => .collapse hv hl hle
  | .pi h1 h2 => by
    rcases M.univInv (HasType.presup M h1) with hc | hl
    · exact hc.isType
    rcases M.univInvStrip (fun _ h => by cases h) (HasType.presup M h2) with hc | hm
    · exact hc.isType
    exact IsType.U h1.valid (.max hl hm)
  | .lam hA hb => .pi hA (HasType.presup M hb)
  | .app hf ha => by
    rcases M.piInv (HasType.presup M hf) with hc | ⟨_, hB⟩
    · exact hc.isType
    · exact hB.inst ha
  | .sig h1 h2 => by
    rcases M.univInv (HasType.presup M h1) with hc | hl
    · exact hc.isType
    rcases M.univInvStrip (fun _ h => by cases h) (HasType.presup M h2) with hc | hm
    · exact hc.isType
    exact IsType.U h1.valid (.max hl hm)
  | .pair hB ha _ => .sig (HasType.presup M ha) hB
  | .fst h => by
    rcases M.sigInv (HasType.presup M h) with hc | ⟨hA, _⟩
    · exact hc.isType
    · exact hA
  | .snd h => by
    rcases M.sigInv (HasType.presup M h) with hc | ⟨_, hB⟩
    · exact hc.isType
    · exact hB.inst (.fst h)
  | .id h1 _ _ => HasType.presup M h1
  | .refl h1 h2 => .univ (.id h1 h2 h2)
  | .J _ _ hC _ hy hp => .univ (HasType.motiveApps hC hy hp)
  | .llam h => .lpi (HasType.presup M h)
  | .lapp h hl => by
    rcases M.lpiInv (HasType.presup M h) with hc | hA
    · exact hc.isType
    · exact hA.instL hl
  | .cpiIntro hc h => .cpi hc (HasType.presup M h)
  | .cpiElim h hc => by
    rcases M.cpiInv (HasType.presup M h) with hk | hA
    · exact hk.isType
    · exact hA.unbind hc
  | .letE h1 h2 => (HasType.presup M h2).instDefn h1
  | .con h1 h2 h3 h4 h5 => HasType.con_isType M h1 h2 h3 h4 h5
  | .split h1 h2 h3 h4 _ _ _ => HasType.split_isType h4
  | .recT h1 _ _ hl _ => IsType.U h1.valid hl
  | .new h1 _ _ => .univ h1
  | .proj h1 h2 h3 h4 => HasType.proj_isType M h1 h2 h3 h4 (HasType.presup M h1)
  | .fixVal _ h2 _ _ _ => .univ h2
  | .cumul h _ hm => IsType.U h.valid hm
  | .conv _ h => (TyEq.presup M h).2

/-- **Presupposition** for equal types: both are types. -/
theorem TyEq.presup (M : ModelFacts) {Γ : Ctx} {A B : Tm} : TyEq Γ A B → IsType Γ A ∧ IsType Γ B
  | .univ h => by
    obtain ⟨h1, h2, _⟩ := DefEq.presup M h
    exact ⟨.univ h1, .univ h2⟩
  | .collapse hv hl hle => ⟨.collapse hv hl hle, .collapse hv hl hle⟩
  | .refl h => ⟨h, h⟩
  | .symm h => by
    obtain ⟨h1, h2⟩ := TyEq.presup M h
    exact ⟨h2, h1⟩
  | .trans h1 h2 => ⟨(TyEq.presup M h1).1, (TyEq.presup M h2).2⟩
  | .pi h1 h2 => by
    obtain ⟨a, a'⟩ := TyEq.presup M h1
    obtain ⟨b, b'⟩ := TyEq.presup M h2
    exact ⟨.pi a b, .pi a' (b'.convHyp a' (.symm h1))⟩
  | .sig h1 h2 => by
    obtain ⟨a, a'⟩ := TyEq.presup M h1
    obtain ⟨b, b'⟩ := TyEq.presup M h2
    exact ⟨.sig a b, .sig a' (b'.convHyp a' (.symm h1))⟩
  | .lpi h => by
    obtain ⟨a, a'⟩ := TyEq.presup M h
    exact ⟨.lpi a, .lpi a'⟩
  | .cpi hc h => by
    obtain ⟨a, a'⟩ := TyEq.presup M h
    exact ⟨.cpi hc a, .cpi hc a'⟩
  | .zeta h1 h2 => ⟨.letE h1 h2, h2.instDefn h1⟩

/-- **Presupposition** for equal terms: both sides have the type, which is a
type. -/
theorem DefEq.presup (M : ModelFacts) {Γ : Ctx} {a b A : Tm} :
    DefEq Γ a b A → HasType Γ a A ∧ HasType Γ b A ∧ IsType Γ A
  | .refl h => ⟨h, h, HasType.presup M h⟩
  | .symm h => by
    obtain ⟨h1, h2, h3⟩ := DefEq.presup M h
    exact ⟨h2, h1, h3⟩
  | .trans h1 h2 => ⟨(DefEq.presup M h1).1, (DefEq.presup M h2).2.1, (DefEq.presup M h1).2.2⟩
  | .conv h hT => by
    obtain ⟨h1, h2, _⟩ := DefEq.presup M h
    exact ⟨.conv h1 hT, .conv h2 hT, (TyEq.presup M hT).2⟩
  | .cumul h hle hm => by
    obtain ⟨h1, h2, _⟩ := DefEq.presup M h
    exact ⟨.cumul h1 hle hm, .cumul h2 hle hm, IsType.U h.valid hm⟩
  | .collapse hv hl hle => ⟨.collapse hv hl hle, .collapse hv hl hle, .collapse hv hl hle⟩
  | .univ hv hl hm he =>
    ⟨.univ hv hl, .conv (.univ hv hm) (TyEq.univEq hv (.suc hm) (.suc hl) he.symm.suc),
      IsType.U hv (.suc hl)⟩
  | .pi h1 h2 => by
    obtain ⟨a, a', tU⟩ := DefEq.presup M h1
    obtain ⟨b, b', tU'⟩ := DefEq.presup M h2
    refine ⟨.pi a b, .pi a' (b'.convHyp (.univ a') (.symm (.univ h1))), ?_⟩
    rcases M.univInv tU with hc | hl
    · exact hc.isType
    rcases M.univInvStrip (fun _ h => by cases h) tU' with hc | hm
    · exact hc.isType
    exact IsType.U h1.valid (.max hl hm)
  | .sig h1 h2 => by
    obtain ⟨a, a', tU⟩ := DefEq.presup M h1
    obtain ⟨b, b', tU'⟩ := DefEq.presup M h2
    refine ⟨.sig a b, .sig a' (b'.convHyp (.univ a') (.symm (.univ h1))), ?_⟩
    rcases M.univInv tU with hc | hl
    · exact hc.isType
    rcases M.univInvStrip (fun _ h => by cases h) tU' with hc | hm
    · exact hc.isType
    exact IsType.U h1.valid (.max hl hm)
  | .lam hA h => by
    obtain ⟨b, b', tB⟩ := DefEq.presup M h
    exact ⟨.lam hA b, .lam hA b', .pi hA tB⟩
  | .app h1 h2 => by
    obtain ⟨f, f', tP⟩ := DefEq.presup M h1
    obtain ⟨a, a', _⟩ := DefEq.presup M h2
    rcases M.piInv tP with hc | ⟨_, hB⟩
    · exact ⟨hc.hasType, hc.hasType, hc.isType⟩
    exact ⟨.app f a, .conv (.app f' a') (.symm (M.inst_funct hB a a' h2)), hB.inst a⟩
  | .pair hB h1 h2 => by
    obtain ⟨a, a', tA⟩ := DefEq.presup M h1
    obtain ⟨b, b', _⟩ := DefEq.presup M h2
    exact ⟨.pair hB a b, .pair hB a' (.conv b' (M.inst_funct hB a a' h1)), .sig tA hB⟩
  | .fst h => by
    obtain ⟨p, p', tS⟩ := DefEq.presup M h
    rcases M.sigInv tS with hc | ⟨hA, _⟩
    · exact ⟨hc.hasType, hc.hasType, hc.isType⟩
    exact ⟨.fst p, .fst p', hA⟩
  | .snd h => by
    obtain ⟨p, p', tS⟩ := DefEq.presup M h
    rcases M.sigInv tS with hc | ⟨_, hB⟩
    · exact ⟨hc.hasType, hc.hasType, hc.isType⟩
    exact ⟨.snd p, .conv (.snd p') (M.inst_funct hB (.fst p') (.fst p) (.symm (.fst h))),
      hB.inst (.fst p)⟩
  | .id h1 h2 h3 => by
    obtain ⟨tA, tA', tU⟩ := DefEq.presup M h1
    obtain ⟨x, x', _⟩ := DefEq.presup M h2
    obtain ⟨y, y', _⟩ := DefEq.presup M h3
    exact ⟨.id tA x y, .id tA' (.conv x' (.univ h1)) (.conv y' (.univ h1)), tU⟩
  | .refl' hA h => by
    obtain ⟨a, a', _⟩ := DefEq.presup M h
    exact ⟨.refl hA a, .conv (.refl hA a') (.univ (.id (.refl hA) (.symm h) (.symm h))),
      .univ (.id hA a a)⟩
  | .J h1 h2 h3 h4 h5 h6 => by
    obtain ⟨tA, tA', _⟩ := DefEq.presup M h1
    obtain ⟨x, x', _⟩ := DefEq.presup M h2
    obtain ⟨d, d', _⟩ := DefEq.presup M h4
    obtain ⟨y, y', _⟩ := DefEq.presup M h5
    obtain ⟨p, p', _⟩ := DefEq.presup M h6
    obtain ⟨C, C', tCT⟩ := DefEq.presup M h3
    exact ⟨.J tA x C d y p, DefEq.J_typed M h1 h2 h3 h4 h5 h6 tA x tCT tA' x' C' d' y' p',
      .univ (HasType.motiveApps C y p)⟩
  | .llam h => by
    obtain ⟨t1, t2, tA⟩ := DefEq.presup M h
    exact ⟨.llam t1, .llam t2, .lpi tA⟩
  | .lapp h hl hl' he => by
    obtain ⟨t1, t2, tP⟩ := DefEq.presup M h
    rcases M.lpiInv tP with hc | hA
    · exact ⟨hc.hasType, hc.hasType, hc.isType⟩
    exact ⟨.lapp t1 hl, .conv (.lapp t2 hl') (M.instL_funct hA hl' hl he.symm), hA.instL hl⟩
  | .cpiIntro hc h => by
    obtain ⟨t1, t2, tA⟩ := DefEq.presup M h
    exact ⟨.cpiIntro hc t1, .cpiIntro hc t2, .cpi hc tA⟩
  | .cpiElim h hc => by
    obtain ⟨t1, t2, tP⟩ := DefEq.presup M h
    rcases M.cpiInv tP with hk | hA
    · exact ⟨hk.hasType, hk.hasType, hk.isType⟩
    exact ⟨.cpiElim t1 hc, .cpiElim t2 hc, hA.unbind hc⟩
  | .refArgs h1 h2 hr hsa hre he =>
    ⟨.ref h1 hre he, DefEq.refArgs_typed M h1 h2 hr hsa hre he, HasType.ref_isType M h1 hre he⟩
  | .con h hr hc hP has hd =>
    ⟨.con h hr hc hP has, DefEq.con_typed M h hr hc hP has (DefEqs.presup M hd),
      HasType.con_isType M h hr hc hP has⟩
  | .split h1 h2 _ _ _ _ _ => ⟨h1, h2, HasType.presup M h1⟩
  | .recT h1 h2 _ => ⟨h1, h2, HasType.presup M h1⟩
  | .new h1 h2 _ _ => ⟨h1, h2, HasType.presup M h1⟩
  | .proj h hr hk he => by
    obtain ⟨a, a', tR⟩ := DefEq.presup M h
    exact ⟨.proj a hr hk he, .conv (.proj a' hr hk he) (.symm (TyEq.projVals M h a hr hk he tR)),
      HasType.proj_isType M a hr hk he tR⟩
  | .beta hA hb ha => ⟨.app (.lam hA hb) ha, hb.inst ha, (HasType.presup M hb).inst ha⟩
  | .eta h => by
    have tP := HasType.presup M h
    rcases M.piInv tP with hc | ⟨hA, hB⟩
    · exact ⟨hc.hasType, hc.hasType, hc.isType⟩
    exact ⟨h, M.eta_typed h hA hB, tP⟩
  | .fstBeta h => by
    rcases M.sigInv (HasType.presup M h) with hc | ⟨hA, _⟩
    · exact ⟨hc.hasType, hc.hasType, hc.isType⟩
    rcases M.pairInv h with hc | ⟨ha, _⟩
    · exact ⟨hc.hasType, hc.hasType, hc.isType⟩
    exact ⟨.fst h, ha, hA⟩
  | .sndBeta h => by
    rcases M.sigInv (HasType.presup M h) with hc | ⟨_, hB⟩
    · exact ⟨hc.hasType, hc.hasType, hc.isType⟩
    rcases M.pairInv h with hc | ⟨ha, hb⟩
    · exact ⟨hc.hasType, hc.hasType, hc.isType⟩
    exact ⟨.conv (.snd h) (M.inst_funct hB (.fst h) ha (.fstBeta h)), hb, hB.inst ha⟩
  | .pairEta h => by
    have tS := HasType.presup M h
    rcases M.sigInv tS with hc | ⟨_, hB⟩
    · exact ⟨hc.hasType, hc.hasType, hc.isType⟩
    exact ⟨h, .pair hB (.fst h) (.snd h), tS⟩
  | .jBeta h => ⟨h, HasType.jBeta_body M h, HasType.presup M h⟩
  | .lbeta h hl => ⟨.lapp (.llam h) hl, h.instL hl, (HasType.presup M h).instL hl⟩
  | .leta h => by
    have tP := HasType.presup M h
    rcases M.lpiInv tP with hc | hA
    · exact ⟨hc.hasType, hc.hasType, hc.isType⟩
    exact ⟨h, M.leta_typed h hA, tP⟩
  | .delta h hr => ⟨.ref h hr rfl, DefEq.delta_body M h hr, HasType.ref_isType M h hr rfl⟩
  | .zeta h1 h2 => ⟨.letE h1 h2, h2.instDefn h1, (HasType.presup M h2).instDefn h1⟩
  | .splitBeta h1 hr hP hc hb hcon hixs hnb has => by
    obtain ⟨g1, g2, g3⟩ := DefEq.splitBeta_typed M h1 hr hP hc hb hcon hixs has (HasType.presup M h1)
    exact ⟨g1, g2, g3⟩
  | .projNew h hr hk hn ha =>
    ⟨.proj h hr hk rfl, DefEq.projNew_typed M h hr hk hn ha, HasType.proj_isType M h hr hk rfl (HasType.presup M h)⟩
  | .projDefn h hr hk =>
    ⟨.proj h hr hk rfl, DefEq.projDefn_typed M h hr hk (HasType.presup M h), HasType.proj_isType M h hr hk rfl (HasType.presup M h)⟩
  | .projFix h hr hk hf =>
    ⟨.proj h hr hk rfl, DefEq.projFix_typed M h hr hk hf (HasType.presup M h), HasType.proj_isType M h hr hk rfl (HasType.presup M h)⟩
  | .recEta h hr => ⟨h, DefEq.recEta_typed M h hr (HasType.presup M h), HasType.presup M h⟩

/-- presupposition for equal terms of a telescope -/
theorem DefEqs.presup (M : ModelFacts) {Γ : Ctx} {ts ts' Θ : List Tm} :
    DefEqs Γ ts ts' Θ → DefEqsTyped Γ ts ts' Θ
  | .nil => .nil
  | .cons h hs => by
    obtain ⟨a, a', tA⟩ := DefEq.presup M h
    exact .cons a a' tA h (DefEqs.presup M hs)

end

end Unit.Kernel
