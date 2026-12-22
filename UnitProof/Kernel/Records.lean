module

public import UnitProof.Kernel.Resolved

/-!
# Presupposition for records

UnitProof/Kernel/Records.lean -- the members of a record, substituted by the
projections of an element, are typed: the projections of an element
substitute the members of its record, and equal elements give equal
substitutions.

## Main results

* `Unit.Kernel.recordSb`: the projections of an element substitute the
  members of its record.
* `Unit.Kernel.HasType.proj_isType`: the type of a projection is a type.
* `Unit.Kernel.TyEq.projVals`: equal elements give equal member types.
-/

@[expose] public section

namespace Unit.Kernel

theorem projVals_succ (a : Tm) (k : Nat) :
    projVals a (k + 1) = projVals a k ++ [.t (.proj a k)] := by
  simp [projVals, List.range_succ]

/-- the members of a record are fields and derived members -/
theorem Segment.isRecord_getElem {s : Segment} (h : Segment.isRecord s = true) {k : Nat} (hk : k < s.length) :
    (∃ A, s[k] = .hyp A) ∨ (∃ A t, s[k] = .defn A t) := by
  have := List.all_eq_true.mp h s[k] (List.getElem_mem hk)
  cases hs : s[k] with
  | hyp A => exact .inl ⟨A, rfl⟩
  | defn A t => exact .inr ⟨A, t, rfl⟩
  | _ => rw [hs] at this; simp at this

/-- what a record type that is a type gives: its reference, its valid
record, and its formation -/
theorem recT_data (M : ModelFacts) {Γ : Ctx} {R : Tm} {fs : List Fix} (hT : IsType Γ (.recT R fs)) :
    Collapsed Γ ∨ ∃ i st s l, R = .ref i st ∧ RefOK Γ i st ∧
      resolve Γ i st = some (.seg .record s) ∧ ValidContext (Γ.extend s) ∧ Segment.isRecord s = true ∧
      LvWF Γ l ∧ RecForm Γ 0 [] s fs l ∧ (∀ k v, Fix.mk k v ∈ fs → k ∈ hypPositions s) := by
  rcases M.recTInv hT with hc | ⟨l, i, st, s, l', hR, hrok, hr, hfix, hl, hrf, _⟩
  · exact .inl hc
  have hv := RefOK.resolve_valid M hrok hr
  cases hv with
  | seg hs hrec =>
    cases hs with
    | mk hvs => exact .inr ⟨i, st, s, l', hR, hrok, hr, hvs, hrec rfl, hl, hrf, hfix⟩

/-- **The projections of an element substitute the members of its record**,
up to any position. -/
theorem recordSb {Γ : Ctx} {a : Tm} {i : Nat} {st : List Step} {fs : List Fix} {s : Segment}
    (h : HasType Γ a (.recT (.ref i st) fs)) (hr : resolve Γ i st = some (.seg .record s))
    (hrec : Segment.isRecord s = true) :
    ∀ k, k ≤ s.length → SbOK Γ (Sb.prepend (projVals a k) 0) (Γ.extend (s.take k))
  | 0, _ => by simpa [projVals, Ctx.extend, prepend_nil_id] using SbOK.id h.valid
  | k + 1, hk => by
    have hv := h.valid
    have ih := recordSb h hr hrec k (by omega)
    have hlt : k < s.length := by omega
    have hsk : s[k]? = some s[k] := List.getElem?_eq_getElem hlt
    rw [projVals_succ, Ctx.extend_take_succ Γ hlt]
    refine .base hv (SlotsOK.snoc (ih.slots hv) ?_)
    rcases Segment.isRecord_getElem hrec hlt with ⟨B, hB⟩ | ⟨B, b, hB⟩
    · rw [hB] at hsk ⊢
      refine .inr (.inl ⟨B.rename (· + 1), .proj a k, Entry.rename_hyp _ _, prepend_snoc_zero _ _, ?_⟩)
      rw [Tm.var_subst_t (prepend_snoc_zero _ _), Tm.rename_subst_shift (prepend_snoc_succ _ _)]
      exact .proj h hr hsk rfl
    · rw [hB] at hsk ⊢
      refine .inr (.inr (.inl ⟨B.rename (· + 1), b.rename (· + 1), .proj a k, Entry.rename_defn _ _ _,
        prepend_snoc_zero _ _, ?_, ?_⟩))
      · rw [Tm.var_subst_t (prepend_snoc_zero _ _), Tm.rename_subst_shift (prepend_snoc_succ _ _)]
        exact .proj h hr hsk rfl
      · rw [Tm.var_subst_t (prepend_snoc_zero _ _), Tm.rename_subst_shift (prepend_snoc_succ _ _),
          Tm.rename_subst_shift (prepend_snoc_succ _ _)]
        exact .projDefn h hr hsk

/-- **Equal elements give equal substitutions** of the members of their
record. -/
theorem recordSbEqv {Γ : Ctx} {a a' : Tm} {i : Nat} {st : List Step} {fs : List Fix} {s : Segment}
    (h : DefEq Γ a a' (.recT (.ref i st) fs)) (hr : resolve Γ i st = some (.seg .record s))
    (hrec : Segment.isRecord s = true) :
    ∀ k, k ≤ s.length →
      SbEqv Γ (Sb.prepend (projVals a k) 0) (Sb.prepend (projVals a' k) 0) (Γ.extend (s.take k))
  | 0, _ => fun _ _ _ => .inl rfl
  | k + 1, hk => by
    have ih := recordSbEqv h hr hrec k (by omega)
    have hlt : k < s.length := by omega
    have hsk : s[k]? = some s[k] := List.getElem?_eq_getElem hlt
    rw [projVals_succ, projVals_succ, Ctx.extend_take_succ Γ hlt]
    refine SbEqv.snoc ih (.inr (.inl ?_))
    rcases Segment.isRecord_getElem hrec hlt with ⟨B, hB⟩ | ⟨B, b, hB⟩
    · rw [hB] at hsk ⊢
      refine ⟨B.rename (· + 1), by rw [Entry.rename_hyp]; rfl, by rw [Entry.rename_hyp]; rfl, ?_⟩
      rw [Tm.var_subst_t (prepend_snoc_zero _ _), Tm.var_subst_t (prepend_snoc_zero _ _),
        Tm.rename_subst_shift (prepend_snoc_succ _ _)]
      exact .proj h hr hsk rfl
    · rw [hB] at hsk ⊢
      refine ⟨B.rename (· + 1), by rw [Entry.rename_defn]; rfl, by rw [Entry.rename_defn]; rfl, ?_⟩
      rw [Tm.var_subst_t (prepend_snoc_zero _ _), Tm.var_subst_t (prepend_snoc_zero _ _),
        Tm.rename_subst_shift (prepend_snoc_succ _ _)]
      exact .proj h hr hsk rfl

/-- the member at a position of a valid record, valid after the members
before it -/
theorem record_member {Γ : Ctx} {s : Segment} (hvs : ValidContext (Γ.extend s)) {k : Nat} {e : Entry}
    (hk : s[k]? = some e) : k < s.length ∧ ValidContext (e :: Γ.extend (s.take k)) := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
  exact ⟨hlt, hvs.extend_succ hlt⟩

/-- the type of a member that is a term, valid after the members before it -/
theorem record_memberTy {Γ : Ctx} {s : Segment} (hvs : ValidContext (Γ.extend s)) {k : Nat} {e : Entry}
    {A : Tm} (hk : s[k]? = some e) (he : e.typeOf = some A) : IsType (Γ.extend (s.take k)) A := by
  have hv := (record_member hvs hk).2
  cases hv with
  | hyp hA => simp only [Entry.typeOf, Option.some.injEq] at he; subst he; exact hA
  | defn hA _ => simp only [Entry.typeOf, Option.some.injEq] at he; subst he; exact hA
  | data _ hd => simp only [Entry.typeOf, Option.some.injEq] at he; subst he; exact hd.sort_isType
  | lvl => cases he
  | cstr => cases he
  | seg => cases he

/-- **The type of a projection is a type.** -/
theorem HasType.proj_isType (M : ModelFacts) {Γ : Ctx} {a : Tm} {i : Nat} {st : List Step}
    {fs fs0 : List Fix} {s : Segment} {k : Nat} {e : Entry} {A : Tm}
    (h : HasType Γ a (.recT (.ref i st) fs)) (hr : resolve Γ i st = some (.seg .record s))
    (hk : s[k]? = some e) (he : e.typeOf = some A) (hT : IsType Γ (.recT (.ref i st) fs0)) :
    IsType Γ (A.subst (Sb.prepend (projVals a k) 0)) := by
  rcases recT_data M hT with hc | ⟨i', st', s', _, hR, _, hr', hvs, hrec, _⟩
  · exact hc.isType
  cases hR
  rw [hr] at hr'; cases hr'
  have hlt := (record_member hvs hk).1
  exact IsType.subst (record_memberTy hvs hk he) _ _ (recordSb h hr hrec k (Nat.le_of_lt hlt))

/-- **Equal elements give equal member types.** -/
theorem TyEq.projVals (M : ModelFacts) {Γ : Ctx} {a a' : Tm} {i : Nat} {st : List Step}
    {fs fs0 : List Fix} {s : Segment} {k : Nat} {e : Entry} {A : Tm}
    (h : DefEq Γ a a' (.recT (.ref i st) fs)) (ha : HasType Γ a (.recT (.ref i st) fs))
    (hr : resolve Γ i st = some (.seg .record s))
    (hk : s[k]? = some e) (he : e.typeOf = some A) (hT : IsType Γ (.recT (.ref i st) fs0)) :
    TyEq Γ (A.subst (Sb.prepend (projVals a k) 0)) (A.subst (Sb.prepend (projVals a' k) 0)) := by
  rcases recT_data M hT with hc | ⟨i', st', s', _, hR, _, hr', hvs, hrec, _⟩
  · exact hc.tyEq
  cases hR
  rw [hr] at hr'; cases hr'
  have hlt := (record_member hvs hk).1
  exact M.funct (recordSb ha hr hrec k (Nat.le_of_lt hlt)) (recordSbEqv h hr hrec k (Nat.le_of_lt hlt))
    (record_memberTy hvs hk he)

/-- **δ for records:** a derived member at the projections of an element has
its type. -/
theorem DefEq.projDefn_typed (M : ModelFacts) {Γ : Ctx} {a : Tm} {i : Nat} {st : List Step}
    {fs fs0 : List Fix} {s : Segment} {k : Nat} {A t : Tm}
    (h : HasType Γ a (.recT (.ref i st) fs)) (hr : resolve Γ i st = some (.seg .record s))
    (hk : s[k]? = some (.defn A t)) (hT : IsType Γ (.recT (.ref i st) fs0)) :
    HasType Γ (t.subst (Sb.prepend (projVals a k) 0)) (A.subst (Sb.prepend (projVals a k) 0)) := by
  rcases recT_data M hT with hc | ⟨i', st', s', _, hR, _, hr', hvs, hrec, _⟩
  · exact hc.hasType
  cases hR
  rw [hr] at hr'; cases hr'
  obtain ⟨hlt, hvm⟩ := record_member hvs hk
  cases hvm with
  | defn _ ht => exact HasType.subst ht _ _ (recordSb h hr hrec k (Nat.le_of_lt hlt))

/-! ## The walks along a record -/

/-- the members of a record are fields and derived members (at a position) -/
theorem Segment.isRecord_entry {s : Segment} (h : Segment.isRecord s = true) {k : Nat} {e : Entry}
    (hk : s[k]? = some e) : (∃ A, e = .hyp A) ∨ (∃ A t, e = .defn A t) := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
  exact Segment.isRecord_getElem h hlt

/-- substituting the values `acc` for the top slots above `f` free slots,
then the values `vals` for those free slots -/
theorem prepend_comp_prepend (acc vals : List Sv) {f : Nat} (hf : vals.length = f) :
    Sb.comp (Sb.prepend acc f) (Sb.prepend vals 0)
      = Sb.prepend (acc.map (Sv.subst (Sb.prepend vals 0))) 0 := by
  subst hf
  funext j
  simp only [Sb.comp, Sb.prepend, List.length_map]
  by_cases h1 : j < acc.length
  · simp only [h1, if_true, List.getD_eq_getElem?_getD, List.getElem?_map]
    rw [List.getElem?_eq_getElem (by omega)]; rfl
  · simp only [h1, if_false, Sv.subst, Sb.prepend]
    rw [if_neg (by omega)]
    congr 1
    omega

theorem Tm.subst_prepend_prepend (acc vals : List Sv) {f : Nat} (hf : vals.length = f) (t : Tm) :
    (t.subst (Sb.prepend acc f)).subst (Sb.prepend vals 0)
      = t.subst (Sb.prepend (acc.map (Sv.subst (Sb.prepend vals 0))) 0) := by
  rw [Tm.subst_subst, prepend_comp_prepend acc vals hf]

/-- a term weakened by `f` slots, with values for those slots -/
theorem Tm.shift_subst_prepend (vals : List Sv) {f : Nat} (hf : vals.length = f) (t : Tm) :
    (t.shift f).subst (Sb.prepend vals 0) = t := by
  rw [Tm.shift, Tm.rename_eq_subst, Tm.subst_subst]
  conv => rhs; rw [← Tm.subst_id t]
  congr 1
  funext j
  simp only [Sb.comp, Sb.ren, Sv.subst, Sb.prepend]
  rw [if_neg (by omega)]
  congr 1
  omega

theorem Sv.rename_subst_shift {σ σ' : Sb} (hσ : ∀ k, σ' (k + 1) = σ k) (x : Sv) :
    (x.rename (· + 1)).subst σ' = x.subst σ := by
  rw [Sv.rename_eq_subst, Sv.subst_subst_of (CompH.ofShift hσ)]

/-- **η for records, the walk:** the projections of an element are arguments
for the members of its record, from the position `p` on, when the values of
the members before it are equal to its projections. -/
theorem recEtaWalk (M : ModelFacts) {Γ : Ctx} {a : Tm} {i : Nat} {st : List Step}
    {fs : List Fix} {s : Segment} {self : Nat → Tm}
    (h : HasType Γ a (.recT (.ref i st) fs)) (hr : resolve Γ i st = some (.seg .record s))
    (hrec : Segment.isRecord s = true) (hvs : ValidContext (Γ.extend s)) :
    ∀ (rest : Segment) (p : Nat) (acc : List Sv), rest = s.drop p → acc.length = p →
      SbEqv Γ (Sb.prepend (projVals a p) 0) (Sb.prepend acc 0) (Γ.extend (s.take p)) →
      SegArgs Γ self fs acc rest ((hypPositionsFrom p rest).map fun k => Arg.tm (.proj a k))
  | [], _, _, _, _, _ => .nil
  | e :: rest, p, acc, hrest, hlen, heq => by
    obtain ⟨hsp, _, hsd⟩ := List.drop_eq_cons_facts hrest.symm
    obtain ⟨hlt, hvm⟩ := record_member hvs hsp
    have hS := recordSb h hr hrec p (Nat.le_of_lt hlt)
    have hsp' : s[p] = e := (List.getElem?_eq_some_iff.mp hsp).2
    rcases Segment.isRecord_entry hrec hsp with ⟨A, rfl⟩ | ⟨A, t, rfl⟩
    · have eA : TyEq Γ (A.subst (Sb.prepend (projVals a p) 0)) (A.subst (Sb.prepend acc 0)) :=
        M.funct hS heq (record_memberTy hvs hsp rfl)
      simp only [hypPositionsFrom, List.map_cons]
      refine .hyp (.conv (.proj h hr hsp rfl) eA) (fun v hv => ?_)
        (recEtaWalk M h hr hrec hvs rest (p + 1) _ hsd.symm (by simp [hlen]) ?_)
      · rw [hlen] at hv; exact .conv (.projFix h hr hsp hv) eA
      · rw [projVals_succ, Ctx.extend_take_succ Γ hlt, hsp']
        exact SbEqv.snoc heq (.inl (by rw [prepend_snoc_zero, prepend_snoc_zero]))
    · simp only [hypPositionsFrom]
      refine .defn (recEtaWalk M h hr hrec hvs rest (p + 1) _ hsd.symm (by simp [hlen]) ?_)
      rw [projVals_succ, Ctx.extend_take_succ Γ hlt, hsp']
      refine SbEqv.snoc heq (.inr (.inl ⟨A.rename (· + 1), by rw [Entry.rename_defn]; rfl,
        by rw [Entry.rename_defn]; rfl, ?_⟩))
      rw [Tm.var_subst_t (prepend_snoc_zero _ _), Tm.var_subst_t (prepend_snoc_zero _ _),
        Tm.rename_subst_shift (prepend_snoc_succ _ _)]
      cases hvm with
      | defn _ ht => exact .trans (.projDefn h hr hsp) (M.functTm hS heq ht)

/-- **η for records:** the element of the projections of an element is an
element of its record type. -/
theorem DefEq.recEta_typed (M : ModelFacts) {Γ : Ctx} {a : Tm} {i : Nat} {st : List Step}
    {fs : List Fix} {s : Segment}
    (h : HasType Γ a (.recT (.ref i st) fs)) (hr : resolve Γ i st = some (.seg .record s))
    (hT : IsType Γ (.recT (.ref i st) fs)) :
    HasType Γ (.new (.ref i st) ((hypPositions s).map (.proj a))) (.recT (.ref i st) fs) := by
  rcases M.recTInv hT with hc | ⟨_, hH⟩
  · exact hc.hasType
  rcases recT_data M hT with hc | ⟨i', st', s', _, hR, _, hr', hvs, hrec, _⟩
  · exact hc.hasType
  cases hR
  rw [hr] at hr'; cases hr'
  refine .new hH.hasType hr ?_
  have := recEtaWalk (self := fun k => .proj (.new (.ref i st) ((hypPositions s).map (.proj a))) k)
    M h hr hrec hvs s 0 [] (by simp) rfl (fun _ _ _ => .inl rfl)
  rw [hypPositions, List.map_map]
  exact this

/-- **β for records, the walk:** the arguments of an element of a record,
from the position `p` on, are at the types of their fields at the
projections of the element. -/
theorem projNewWalk (M : ModelFacts) {Γ : Ctx} {i : Nat} {st : List Step} {as : List Tm}
    {fs fs' : List Fix} {s : Segment} {self : Nat → Tm}
    (h : HasType Γ (.new (.ref i st) as) (.recT (.ref i st) fs))
    (hr : resolve Γ i st = some (.seg .record s))
    (hrec : Segment.isRecord s = true) (hvs : ValidContext (Γ.extend s)) :
    ∀ {acc : List Sv} {rest : Segment} {args : List Arg}, SegArgs Γ self fs' acc rest args →
      ∀ (p m : Nat), rest = s.drop p → acc.length = p →
      (∀ n, args[n]? = (as[n + m]?).map .tm) →
      (∀ n k, (hypPositionsFrom p rest)[n]? = some k → (hypPositions s)[n + m]? = some k) →
      SbEqv Γ (Sb.prepend (projVals (.new (.ref i st) as) p) 0) (Sb.prepend acc 0)
        (Γ.extend (s.take p)) →
      ∀ n k A b, (hypPositionsFrom p rest)[n]? = some k → s[k]? = some (.hyp A) →
        as[n + m]? = some b →
        HasType Γ b (A.subst (Sb.prepend (projVals (.new (.ref i st) as) k) 0))
  | _, _, _, .nil => by intro _ _ _ _ _ _ _ n k _ _ hn; simp [hypPositionsFrom] at hn
  | acc, _, _, .hyp (a := b0) (A := A0) (s := rest') (as := args') hb _ hrest0 => by
    intro p m hrest hlen hargs hpos heq n k A b hn hk hab
    obtain ⟨hsp, _, hsd⟩ := List.drop_eq_cons_facts hrest.symm
    have hlt := (record_member hvs hsp).1
    have hsp' : s[p] = .hyp A0 := (List.getElem?_eq_some_iff.mp hsp).2
    have hS := recordSb h hr hrec p (Nat.le_of_lt hlt)
    have eA := M.funct hS heq (record_memberTy hvs hsp rfl)
    have hm : as[m]? = some b0 := by
      have := hargs 0; simp only [List.getElem?_cons_zero, Nat.zero_add] at this
      cases hx : as[m]? with
      | none => rw [hx] at this; cases this
      | some x => rw [hx] at this; simp at this; rw [this]
    have hpm : (hypPositions s)[m]? = some p := by
      have := hpos 0 p (by simp [hypPositionsFrom]); simpa using this
    cases n with
    | zero =>
      simp only [hypPositionsFrom, List.getElem?_cons_zero, Option.some.injEq] at hn
      subst hn
      rw [hsp] at hk; cases hk
      rw [Nat.zero_add, hm] at hab; cases hab
      exact .conv hb (.symm eA)
    | succ n =>
      simp only [hypPositionsFrom, List.getElem?_cons_succ] at hn
      refine projNewWalk M h hr hrec hvs hrest0 (p + 1) (m + 1) hsd.symm (by simp [hlen])
        (fun n => by have := hargs (n + 1); simpa [Nat.add_right_comm, Nat.add_assoc] using this)
        (fun n k hk => by
          have := hpos (n + 1) k (by simpa [hypPositionsFrom] using hk)
          simpa [Nat.add_right_comm, Nat.add_assoc] using this) ?_ n k A b hn hk
        (by simpa [Nat.add_right_comm, Nat.add_assoc] using hab)
      rw [projVals_succ, Ctx.extend_take_succ Γ hlt, hsp']
      refine SbEqv.snoc heq (.inr (.inl ⟨A0.rename (· + 1), by rw [Entry.rename_hyp]; rfl,
        by rw [Entry.rename_hyp]; rfl, ?_⟩))
      rw [Tm.var_subst_t (prepend_snoc_zero _ _), Tm.var_subst_t (prepend_snoc_zero _ _),
        Tm.rename_subst_shift (prepend_snoc_succ _ _)]
      exact .projNew h hr hsp hpm hm
  | acc, _, _, .defn (A := A0) (t := t0) (s := rest') hrest0 => by
    intro p m hrest hlen hargs hpos heq n k A b hn hk hab
    obtain ⟨hsp, _, hsd⟩ := List.drop_eq_cons_facts hrest.symm
    obtain ⟨hlt, hvm⟩ := record_member hvs hsp
    have hsp' : s[p] = .defn A0 t0 := (List.getElem?_eq_some_iff.mp hsp).2
    have hS := recordSb h hr hrec p (Nat.le_of_lt hlt)
    refine projNewWalk M h hr hrec hvs hrest0 (p + 1) m hsd.symm (by simp [hlen]) hargs
      (fun n k hk => hpos n k (by simpa [hypPositionsFrom] using hk)) ?_ n k A b
      (by simpa [hypPositionsFrom] using hn) hk hab
    rw [projVals_succ, Ctx.extend_take_succ Γ hlt, hsp']
    refine SbEqv.snoc heq (.inr (.inl ⟨A0.rename (· + 1), by rw [Entry.rename_defn]; rfl,
      by rw [Entry.rename_defn]; rfl, ?_⟩))
    rw [Tm.var_subst_t (prepend_snoc_zero _ _), Tm.var_subst_t (prepend_snoc_zero _ _),
      Tm.rename_subst_shift (prepend_snoc_succ _ _)]
    cases hvm with
    | defn _ ht => exact .trans (.projDefn h hr hsp) (M.functTm hS heq ht)
  | _, _, _, .lvl _ _ => by
    intro p _ hrest
    obtain ⟨hsp, _, _⟩ := List.drop_eq_cons_facts hrest.symm
    rcases Segment.isRecord_entry hrec hsp with ⟨_, h'⟩ | ⟨_, _, h'⟩ <;> cases h'
  | _, _, _, .cstr _ _ => by
    intro p _ hrest
    obtain ⟨hsp, _, _⟩ := List.drop_eq_cons_facts hrest.symm
    rcases Segment.isRecord_entry hrec hsp with ⟨_, h'⟩ | ⟨_, _, h'⟩ <;> cases h'
  | _, _, _, .decl ho _ => by
    intro p _ hrest
    obtain ⟨hsp, _, _⟩ := List.drop_eq_cons_facts hrest.symm
    rcases Segment.isRecord_entry hrec hsp with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> cases ho

/-- **β for records:** a field of an element of a record is its argument,
at the type of the field. -/
theorem DefEq.projNew_typed (M : ModelFacts) {Γ : Ctx} {i : Nat} {st : List Step} {as : List Tm}
    {fs : List Fix} {s : Segment} {k n : Nat} {A a : Tm}
    (h : HasType Γ (.new (.ref i st) as) (.recT (.ref i st) fs))
    (hr : resolve Γ i st = some (.seg .record s)) (hk : s[k]? = some (.hyp A))
    (hn : (hypPositions s)[n]? = some k) (ha : as[n]? = some a) :
    HasType Γ a (A.subst (Sb.prepend (projVals (.new (.ref i st) as) k) 0)) := by
  rcases M.newInv h with hc | ⟨_, hH⟩
  · exact hc.hasType
  obtain ⟨i', st', fs', s', _, hR, hU, hr', hsa, _⟩ := hH
  cases hR
  rw [hr] at hr'; cases hr'
  rcases recT_data M (.univ hU) with hc | ⟨_, _, _, _, hR, _, hr'', hvs, hrec, _⟩
  · exact hc.hasType
  cases hR
  rw [hr] at hr''; cases hr''
  exact projNewWalk M h hr hrec hvs hsa 0 0 (by simp) rfl (fun n => by simp)
    (fun n k hk => by simpa [hypPositions] using hk) (fun _ _ _ => .inl rfl) n k A a
    (by simpa [hypPositions] using hn) hk (by simpa using ha)

/-- **Fixed fields, the walk:** along the formation of a record type, with
the free fields so far given by the projections `vals` of an element, a
fixed field is at its type at the projections of the element. -/
theorem projFixWalk (M : ModelFacts) {Γ : Ctx} {a : Tm} {i : Nat} {st : List Step}
    {fs : List Fix} {s : Segment}
    (h : HasType Γ a (.recT (.ref i st) fs)) (hr : resolve Γ i st = some (.seg .record s))
    (hrec : Segment.isRecord s = true) (hvs : ValidContext (Γ.extend s)) :
    ∀ {Γ' : Ctx} {f : Nat} {acc : List Sv} {rest : Segment} {l : Lvl}, RecForm Γ' f acc rest fs l →
      ∀ (p : Nat) (vals : List Sv), rest = s.drop p → acc.length = p → vals.length = f →
      SbOK Γ (Sb.prepend vals 0) Γ' →
      SbEqv Γ (Sb.prepend (projVals a p) 0) (Sb.prepend (acc.map (Sv.subst (Sb.prepend vals 0))) 0)
        (Γ.extend (s.take p)) →
      ∀ k A v, p ≤ k → s[k]? = some (.hyp A) → fixedAt fs k = some v →
        HasType Γ v (A.subst (Sb.prepend (projVals a k) 0))
  | _, _, _, _, _, .nil => by
    intro p _ hrest _ _ _ _ k _ _ hpk hk _
    have : s.length ≤ p := by have := congrArg List.length hrest; simp at this; omega
    have := (List.getElem?_eq_some_iff.mp hk).1
    omega
  | _, f, acc, _, _, .fixed (v := v0) (A := A0) (s := rest') hf0 hv0 hrest0 => by
    intro p vals hrest hlen hvl hτ heq k A v hpk hk hf
    have hv := h.valid
    obtain ⟨hsp, _, hsd⟩ := List.drop_eq_cons_facts hrest.symm
    have hlt := (record_member hvs hsp).1
    have hsp' : s[p] = .hyp A0 := (List.getElem?_eq_some_iff.mp hsp).2
    have hS := recordSb h hr hrec p (Nat.le_of_lt hlt)
    have eA := M.funct hS heq (record_memberTy hvs hsp rfl)
    rw [hlen] at hf0
    have hv0' := HasType.subst hv0 _ _ hτ
    rw [Tm.shift_subst_prepend vals hvl, Tm.subst_prepend_prepend acc vals hvl] at hv0'
    by_cases hkp : k = p
    · subst hkp
      rw [hsp] at hk; cases hk
      rw [hf0] at hf; cases hf
      exact .conv hv0' (.symm eA)
    refine projFixWalk M h hr hrec hvs hrest0 (p + 1) vals hsd.symm (by simp [hlen]) hvl hτ ?_
      k A v (by omega) hk hf
    rw [projVals_succ, Ctx.extend_take_succ Γ hlt, hsp', List.map_append, List.map_singleton]
    simp only [Sv.subst]
    rw [Tm.shift_subst_prepend vals hvl]
    refine SbEqv.snoc heq (.inr (.inl ⟨A0.rename (· + 1), by rw [Entry.rename_hyp]; rfl,
      by rw [Entry.rename_hyp]; rfl, ?_⟩))
    rw [Tm.var_subst_t (prepend_snoc_zero _ _), Tm.var_subst_t (prepend_snoc_zero _ _),
      Tm.rename_subst_shift (prepend_snoc_succ _ _)]
    exact .projFix h hr hsp hf0
  | Γ', f, acc, _, _, .free (A := A0) (s := rest') hnone hA0 hrest0 => by
    intro p vals hrest hlen hvl hτ heq k A v hpk hk hf
    have hv := h.valid
    obtain ⟨hsp, _, hsd⟩ := List.drop_eq_cons_facts hrest.symm
    have hlt := (record_member hvs hsp).1
    have hsp' : s[p] = .hyp A0 := (List.getElem?_eq_some_iff.mp hsp).2
    have hS := recordSb h hr hrec p (Nat.le_of_lt hlt)
    have eA := M.funct hS heq (record_memberTy hvs hsp rfl)
    have hkp : k ≠ p := by
      rintro rfl; rw [hlen] at hnone; rw [hnone] at hf; cases hf
    have hτ' : SbOK Γ (Sb.prepend (vals ++ [.t (.proj a p)]) 0)
        (.hyp (Tm.subst (Sb.prepend acc f) A0) :: Γ') := by
      refine .base hv (SlotsOK.snoc (hτ.slots hv) (.inr (.inl ⟨_, .proj a p, Entry.rename_hyp _ _,
        prepend_snoc_zero _ _, ?_⟩)))
      rw [Tm.var_subst_t (prepend_snoc_zero _ _), Tm.rename_subst_shift (prepend_snoc_succ _ _),
        Tm.subst_prepend_prepend acc vals hvl]
      exact .conv (.proj h hr hsp rfl) eA
    refine projFixWalk M h hr hrec hvs hrest0 (p + 1) _ hsd.symm (by simp [hlen])
      (by simp [hvl]) hτ' ?_ k A v (by omega) hk hf
    rw [projVals_succ, Ctx.extend_take_succ Γ hlt, hsp', List.map_append, List.map_map,
      List.map_singleton]
    have hmap : List.map (Sv.subst (Sb.prepend (vals ++ [.t (.proj a p)]) 0) ∘ Sv.rename (· + 1)) acc
        = acc.map (Sv.subst (Sb.prepend vals 0)) :=
      List.map_congr_left fun x _ => Sv.rename_subst_shift (prepend_snoc_succ _ _) x
    rw [hmap]
    exact SbEqv.snoc heq (.inl (by simp only [Sv.subst]; rw [prepend_snoc_zero, prepend_snoc_zero,
      prepend_snoc_zero]))
  | _, f, acc, _, _, .defn (A := A0) (t := t0) (s := rest') hrest0 => by
    intro p vals hrest hlen hvl hτ heq k A v hpk hk hf
    obtain ⟨hsp, _, hsd⟩ := List.drop_eq_cons_facts hrest.symm
    obtain ⟨hlt, hvm⟩ := record_member hvs hsp
    have hsp' : s[p] = .defn A0 t0 := (List.getElem?_eq_some_iff.mp hsp).2
    have hS := recordSb h hr hrec p (Nat.le_of_lt hlt)
    have hkp : k ≠ p := by rintro rfl; rw [hsp] at hk; cases hk
    refine projFixWalk M h hr hrec hvs hrest0 (p + 1) vals hsd.symm (by simp [hlen]) hvl hτ ?_
      k A v (by omega) hk hf
    rw [projVals_succ, Ctx.extend_take_succ Γ hlt, hsp', List.map_append, List.map_singleton]
    simp only [Sv.subst]
    rw [Tm.subst_prepend_prepend acc vals hvl]
    refine SbEqv.snoc heq (.inr (.inl ⟨A0.rename (· + 1), by rw [Entry.rename_defn]; rfl,
      by rw [Entry.rename_defn]; rfl, ?_⟩))
    rw [Tm.var_subst_t (prepend_snoc_zero _ _), Tm.var_subst_t (prepend_snoc_zero _ _),
      Tm.rename_subst_shift (prepend_snoc_succ _ _)]
    cases hvm with
    | defn _ ht => exact .trans (.projDefn h hr hsp) (M.functTm hS heq ht)

/-- **Fixed fields:** the fixed value of a field of a refined record type is
at the type of the field, at the projections of an element. -/
theorem DefEq.projFix_typed (M : ModelFacts) {Γ : Ctx} {a : Tm} {i : Nat} {st : List Step}
    {fs : List Fix} {s : Segment} {k : Nat} {A v : Tm}
    (h : HasType Γ a (.recT (.ref i st) fs)) (hr : resolve Γ i st = some (.seg .record s))
    (hk : s[k]? = some (.hyp A)) (hf : fixedAt fs k = some v)
    (hT : IsType Γ (.recT (.ref i st) fs)) :
    HasType Γ v (A.subst (Sb.prepend (projVals a k) 0)) := by
  rcases recT_data M hT with hc | ⟨i', st', s', _, hR, _, hr', hvs, hrec, _, hrf, _⟩
  · exact hc.hasType
  cases hR
  rw [hr] at hr'; cases hr'
  refine projFixWalk M h hr hrec hvs hrf 0 [] (by simp) rfl rfl ?_ (fun _ _ _ => .inl rfl)
    k A v (Nat.zero_le _) hk hf
  rw [prepend_nil_id]
  exact SbOK.id h.valid

end Unit.Kernel
