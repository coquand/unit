module

public import UnitProof.Kernel.Validity

/-!
# Inversion of typing

UnitProof/Kernel/Inversion.lean -- the generation lemma: a derivation of
`HasType Γ t T` is the rule of the former of `t` (its premises,
`HeadTyped`), followed by rules that do not look at the former of the term:
conversion, cumulativity, the introduction and the elimination of a
constraint product, the fixing of fields of a record by their values, and
the collapse of the context (`Tail`).

This is all that inversion gives without a model of the kernel. To go from
`HasType Γ (.lam b) (.pi A B)` to the typing of `b` at `B` one needs, in
addition, that types with different formers are never equal and that the
formers are injective (`Π A B ≡ Π A' B'` gives `A ≡ A'` and `B ≡ B'`), also
through constraint products. These follow from the model of phase 3 of
`doc/METATHEORY-PLAN.md`, and so does presupposition (the type of a typed
term is a type; the sides of an equation are typed).

## Main definitions

* `Unit.Kernel.Collapsed`: the constraints of the context give `l+ <= l`.
* `Unit.Kernel.HeadTyped`: the premises of the rule of the former of a term.
* `Unit.Kernel.Tail`: a typing by the rule of the former of the term,
  followed by rules that do not look at the term.

## Main results

* `Unit.Kernel.HasType.gen`: every typing is a `Tail`.
* `Unit.Kernel.Tail.hasType`: every `Tail` is a typing.
-/

@[expose] public section

namespace Unit.Kernel

/-- The constraints of the (valid) context give `l+ <= l` for a level `l`:
every judgement holds in it. -/
def Collapsed (Γ : Ctx) : Prop := ∃ l, ValidContext Γ ∧ LvWF Γ l ∧ LvLe Γ (.suc l) l

/-- `t : T` by the rule of the former of `t`: the premises of that rule, and
`T` is the type it gives. A term has one such rule, except a reference to a
definition, which may also be typed by its instances. -/
def HeadTyped (Γ : Ctx) : Tm → Tm → Prop
  | .ref i st, T => ∃ e, RefOK Γ i st ∧ resolve Γ i st = some e ∧ e.typeOf = some T
  | .U l, T => ValidContext Γ ∧ LvWF Γ l ∧ T = .U (.suc l)
  | .pi A B, T => ∃ l m, HasType Γ A (.U l) ∧ HasType (.hyp A :: Γ) B (.U (Lvl.shift 1 m)) ∧
      T = .U (.max l m)
  | .lam b, T => ∃ A B, IsType Γ A ∧ HasType (.hyp A :: Γ) b B ∧ T = .pi A B
  | .app f a, T => ∃ A B, HasType Γ f (.pi A B) ∧ HasType Γ a A ∧ T = B.inst a
  | .sig A B, T => ∃ l m, HasType Γ A (.U l) ∧ HasType (.hyp A :: Γ) B (.U (Lvl.shift 1 m)) ∧
      T = .U (.max l m)
  | .pair a b, T => ∃ A B, IsType (.hyp A :: Γ) B ∧ HasType Γ a A ∧ HasType Γ b (B.inst a) ∧
      T = .sig A B
  | .fst p, T => ∃ B, HasType Γ p (.sig T B)
  | .snd p, T => ∃ A B, HasType Γ p (.sig A B) ∧ T = B.inst (.fst p)
  | .id A x y, T => ∃ l, HasType Γ A (.U l) ∧ HasType Γ x A ∧ HasType Γ y A ∧ T = .U l
  | .refl a, T => ∃ A l, HasType Γ A (.U l) ∧ HasType Γ a A ∧ T = .id A a a
  | .J A x C d y p, T => ∃ l m, HasType Γ A (.U l) ∧ HasType Γ x A ∧
      HasType Γ C (.pi A (.pi (.id (A.shift 1) (x.shift 1) (.var 0)) (.U (Lvl.shift 2 m)))) ∧
      HasType Γ d (apps C [x, .refl x]) ∧ HasType Γ y A ∧ HasType Γ p (.id A x y) ∧
      T = apps C [y, p]
  | .lpi _, _ => False
  | .llam t, T => ∃ A, HasType (.lvl :: Γ) t A ∧ T = .lpi A
  | .lapp t l, T => ∃ A, HasType Γ t (.lpi A) ∧ LvWF Γ l ∧ T = A.instL l
  | .cpi _ _, _ => False
  | .letE A t b, T => ∃ B, HasType Γ t A ∧ HasType (.defn A t :: Γ) b B ∧ T = B.inst t
  | .con n as, T => ∃ i st ps ix l cs c P, RefOK Γ i st ∧ resolve Γ i st = some (.data ps ix l cs) ∧
      cs[n]? = some c ∧ HasTypes Γ P ps ∧ HasTypes Γ as (conFieldTele (.ref i st) P c) ∧
      T = apps (.ref i st) (P ++ conTarget 0 (.ref i st) P c as)
  | .split bs, T => ∃ i st ps ix l cs P C, RefOK Γ i st ∧ resolve Γ i st = some (.data ps ix l cs) ∧
      HasTypes Γ P ps ∧ IsType (motiveCtx Γ (.ref i st) P (ixInst P ix)) C ∧
      bs.length = cs.length ∧
      (∀ (n : Nat) (c : Ctor) (nb : Nat) (b : Tm), cs[n]? = some c → bs[n]? = some (Br.mk nb b) →
        nb = c.fields.length + c.recFields.length) ∧
      (∀ (n : Nat) (c : Ctor) (nb : Nat) (b : Tm), cs[n]? = some c → bs[n]? = some (Br.mk nb b) →
        HasType (Γ.extend (hyps (conFieldTele (.ref i st) P c ++ recTele (.ref i st) P C c))) b
          (branchTy (.ref i st) P C n c)) ∧
      T = splitTy (.ref i st) P (ixInst P ix) C
  | .recT R fs, T => ∃ i st s l, R = .ref i st ∧ RefOK Γ i st ∧ resolve Γ i st = some (.seg .record s) ∧
      (∀ (k : Nat) (v : Tm), Fix.mk k v ∈ fs → k ∈ hypPositions s) ∧ LvWF Γ l ∧
      RecForm Γ 0 [] s fs l ∧ T = .U l
  | .new R as, T => ∃ i st fs s l, R = .ref i st ∧ HasType Γ (.recT (.ref i st) fs) (.U l) ∧
      resolve Γ i st = some (.seg .record s) ∧
      SegArgs Γ (fun k => .proj (.new (.ref i st) as) k) fs [] s (as.map .tm) ∧
      T = .recT (.ref i st) fs
  | .proj a k, T => ∃ i st fs s e A, HasType Γ a (.recT (.ref i st) fs) ∧
      resolve Γ i st = some (.seg .record s) ∧ s[k]? = some e ∧ e.typeOf = some A ∧
      T = A.subst (Sb.prepend (projVals a k) 0)

/-- `t : T` by the rule of the former of `t` (`head`), followed by rules that
do not look at the former of the term: the typing of a term, decomposed. -/
inductive Tail : Ctx → Tm → Tm → Prop where
  /-- the rule of the former -/
  | head : HeadTyped Γ t A → Tail Γ t A
  /-- the collapse of the context -/
  | collapse : ValidContext Γ → LvWF Γ l → LvLe Γ (.suc l) l → Tail Γ t A
  /-- conversion -/
  | conv : Tail Γ t A → TyEq Γ A B → Tail Γ t B
  /-- cumulativity -/
  | cumul : Tail Γ A (.U l) → LvLe Γ l m → LvWF Γ m → Tail Γ A (.U m)
  /-- the introduction of a constraint product -/
  | cpiIntro : CstrWF Γ c → Tail (.cstr c :: Γ) (Tm.shift 1 t) A → Tail Γ t (.cpi c A)
  /-- the elimination of a constraint product -/
  | cpiElim : Tail Γ t (.cpi c A) → Holds Γ c → Tail Γ t A.unbind
  /-- the fixing of fields of a record by their values -/
  | fixVal : Tail Γ a (.recT (.ref i st) fs) → HasType Γ (.recT (.ref i st) fs') (.U l) →
      resolve Γ i st = some (.seg .record s) →
      (∀ (k : Nat), (fixedAt fs k).isSome → (fixedAt fs' k).isSome) →
      (∀ (k : Nat) (A v : Tm), s[k]? = some (.hyp A) → fixedAt fs' k = some v →
        DefEq Γ (.proj a k) v (A.subst (Sb.prepend (projVals a k) 0))) →
      Tail Γ a (.recT (.ref i st) fs')

/-- The generation lemma: every typing is the rule of the former of the term,
followed by rules that do not look at the term. -/
theorem HasType.gen {Γ : Ctx} {t T : Tm} : HasType Γ t T → Tail Γ t T
  | .ref h1 h2 h3 => .head ⟨_, h1, h2, h3⟩
  | .univ h1 h2 => .head ⟨h1, h2, rfl⟩
  | .collapse h1 h2 h3 => .collapse h1 h2 h3
  | .pi h1 h2 => .head ⟨_, _, h1, h2, rfl⟩
  | .lam h1 h2 => .head ⟨_, _, h1, h2, rfl⟩
  | .app h1 h2 => .head ⟨_, _, h1, h2, rfl⟩
  | .sig h1 h2 => .head ⟨_, _, h1, h2, rfl⟩
  | .pair h1 h2 h3 => .head ⟨_, _, h1, h2, h3, rfl⟩
  | .fst h => .head ⟨_, h⟩
  | .snd h => .head ⟨_, _, h, rfl⟩
  | .id h1 h2 h3 => .head ⟨_, h1, h2, h3, rfl⟩
  | .refl h1 h2 => .head ⟨_, _, h1, h2, rfl⟩
  | .J h1 h2 h3 h4 h5 h6 => .head ⟨_, _, h1, h2, h3, h4, h5, h6, rfl⟩
  | .llam h => .head ⟨_, h, rfl⟩
  | .lapp h1 h2 => .head ⟨_, h1, h2, rfl⟩
  | .cpiIntro h1 h2 => .cpiIntro h1 (HasType.gen h2)
  | .cpiElim h1 h2 => .cpiElim (HasType.gen h1) h2
  | .letE h1 h2 => .head ⟨_, h1, h2, rfl⟩
  | .con h1 h2 h3 h4 h5 => .head ⟨_, _, _, _, _, _, _, _, h1, h2, h3, h4, h5, rfl⟩
  | .split h1 h2 h3 h4 h5 h6 h7 => .head ⟨_, _, _, _, _, _, _, _, h1, h2, h3, h4, h5, h6, h7, rfl⟩
  | .recT h1 h2 h3 h4 h5 => .head ⟨_, _, _, _, rfl, h1, h2, h3, h4, h5, rfl⟩
  | .new h1 h2 h3 => .head ⟨_, _, _, _, _, rfl, h1, h2, h3, rfl⟩
  | .proj h1 h2 h3 h4 => .head ⟨_, _, _, _, _, _, h1, h2, h3, h4, rfl⟩
  | .fixVal h1 h2 h3 h4 h5 => .fixVal (HasType.gen h1) h2 h3 h4 h5
  | .cumul h1 h2 h3 => .cumul (HasType.gen h1) h2 h3
  | .conv h1 h2 => .conv (HasType.gen h1) h2

/-- the premises of the rule of the former give the typing -/
theorem HeadTyped.hasType {Γ : Ctx} : ∀ {t T : Tm}, HeadTyped Γ t T → HasType Γ t T
  | .ref _ _, _, ⟨_, h1, h2, h3⟩ => .ref h1 h2 h3
  | .U _, _, ⟨h1, h2, e⟩ => e ▸ .univ h1 h2
  | .pi _ _, _, ⟨_, _, h1, h2, e⟩ => e ▸ .pi h1 h2
  | .lam _, _, ⟨_, _, h1, h2, e⟩ => e ▸ .lam h1 h2
  | .app _ _, _, ⟨_, _, h1, h2, e⟩ => e ▸ .app h1 h2
  | .sig _ _, _, ⟨_, _, h1, h2, e⟩ => e ▸ .sig h1 h2
  | .pair _ _, _, ⟨_, _, h1, h2, h3, e⟩ => e ▸ .pair h1 h2 h3
  | .fst _, _, ⟨_, h⟩ => .fst h
  | .snd _, _, ⟨_, _, h, e⟩ => e ▸ .snd h
  | .id _ _ _, _, ⟨_, h1, h2, h3, e⟩ => e ▸ .id h1 h2 h3
  | .refl _, _, ⟨_, _, h1, h2, e⟩ => e ▸ .refl h1 h2
  | .J _ _ _ _ _ _, _, ⟨_, _, h1, h2, h3, h4, h5, h6, e⟩ => e ▸ .J h1 h2 h3 h4 h5 h6
  | .llam _, _, ⟨_, h, e⟩ => e ▸ .llam h
  | .lapp _ _, _, ⟨_, h1, h2, e⟩ => e ▸ .lapp h1 h2
  | .letE _ _ _, _, ⟨_, h1, h2, e⟩ => e ▸ .letE h1 h2
  | .con _ _, _, ⟨_, _, _, _, _, _, _, _, h1, h2, h3, h4, h5, e⟩ => e ▸ .con h1 h2 h3 h4 h5
  | .split _, _, ⟨_, _, _, _, _, _, _, _, h1, h2, h3, h4, h5, h6, h7, e⟩ =>
    e ▸ .split h1 h2 h3 h4 h5 h6 h7
  | .recT _ _, _, ⟨_, _, _, _, eR, h1, h2, h3, h4, h5, e⟩ => by subst eR e; exact .recT h1 h2 h3 h4 h5
  | .new _ _, _, ⟨_, _, _, _, _, eR, h1, h2, h3, e⟩ => by subst eR e; exact .new h1 h2 h3
  | .proj _ _, _, ⟨_, _, _, _, _, _, h1, h2, h3, h4, e⟩ => e ▸ .proj h1 h2 h3 h4

/-- every decomposed typing is a typing -/
theorem Tail.hasType {Γ : Ctx} {t T : Tm} : Tail Γ t T → HasType Γ t T
  | .head h => h.hasType
  | .collapse h1 h2 h3 => .collapse h1 h2 h3
  | .conv h e => .conv h.hasType e
  | .cumul h h1 h2 => .cumul h.hasType h1 h2
  | .cpiIntro hc h => .cpiIntro hc h.hasType
  | .cpiElim h hc => .cpiElim h.hasType hc
  | .fixVal h h1 h2 h3 h4 => .fixVal h.hasType h1 h2 h3 h4

/-- a typing is a decomposed typing -/
theorem hasType_iff_tail {Γ : Ctx} {t T : Tm} : HasType Γ t T ↔ Tail Γ t T :=
  ⟨HasType.gen, Tail.hasType⟩

/-! ## Inversion at each former

Each former's typing is a `Tail` whose head is the rule of that former. The
following name the cases: a former that has no typing rule of its own (the
level and constraint products, which are large types) is typed only through
the collapse of the context. -/

/-- A level product is typed only in a collapsed context: it has no typing
rule (it is a large type). -/
theorem Tail.lpi_collapsed {Γ : Ctx} {t T : Tm} (h : Tail Γ t T) :
    (∃ A, t = .lpi A) → ∃ Γ', Collapsed Γ' := by
  induction h with
  | head h => rintro ⟨A, rfl⟩; exact h.elim
  | collapse h1 h2 h3 => exact fun _ => ⟨_, _, h1, h2, h3⟩
  | conv _ _ ih => exact ih
  | cumul _ _ _ ih => exact ih
  | cpiIntro _ _ ih => rintro ⟨A, rfl⟩; exact ih ⟨_, rfl⟩
  | cpiElim _ _ ih => exact ih
  | fixVal _ _ _ _ _ ih => exact ih

/-- A constraint product is typed only in a collapsed context: it has no
typing rule (it is a large type). -/
theorem Tail.cpi_collapsed {Γ : Ctx} {t T : Tm} (h : Tail Γ t T) :
    (∃ c A, t = .cpi c A) → ∃ Γ', Collapsed Γ' := by
  induction h with
  | head h => rintro ⟨c, A, rfl⟩; exact h.elim
  | collapse h1 h2 h3 => exact fun _ => ⟨_, _, h1, h2, h3⟩
  | conv _ _ ih => exact ih
  | cumul _ _ _ ih => exact ih
  | cpiIntro _ _ ih => rintro ⟨c, A, rfl⟩; exact ih ⟨_, _, rfl⟩
  | cpiElim _ _ ih => exact ih
  | fixVal _ _ _ _ _ ih => exact ih

end Unit.Kernel
