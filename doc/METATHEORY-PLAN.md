# Plan: the checker is correct against the kernel, by a metatheory

The goal is a Lean proof that every program the checker (`Unit/`) accepts is
valid in the kernel (`UnitKernel/`), proved directly about the checker: no
certificates, and no data written by the checker only for a proof. (The
earlier route by certificates, with a translation, an untrusted certificate
writer and a verified replayer, is kept on the branch `certified`; what it
found about the kernel is in `UnitKernel.lean`, "Corrections found by the certificates".)

## Which side changes when they disagree

The paper's semantics and the models of HoTT are the models of the theory.
When the checker and the kernel disagree on a judgement, the one that is
valid in these models is kept and the other is changed. A side that is
merely incomplete (rejects a judgement valid in the models) need not change:
the theorem is soundness, so the kernel may derive more than the checker
accepts, never less.

### The element `sub1` (resolved: the kernel changed)

In `examples/segtypes.seg`:

```
NM   : Mon[a]    = new Mon[a, N, plus, zero, refl zero] ;
sub1 : Mon[a, N] = NM ;
```

The checker accepts `sub1` by `fixedByValue` (`Unit/Check.lean`): the type
inferred for `NM` is `Mon[a]`; the field `A`, fixed in the expected type
`Mon[a, N]` and not in the inferred one, is compared with the element's own
value, `NM.A`, which unfolds to `N`. Every field fixed in the inferred type
must be fixed in the expected one (no subtyping, `doc/RECORDS.md` §11).

The kernel had no such passage. `NM` is a definition of type `Mon[a]`;
`NM ≡ new Mon[a, N, …] : Mon[a]` by δ, and `new Mon[a, N, …] : Mon[a, N]`,
but a term that is equal to an element of a type is not thereby an element
of it, and record types with different fixed fields are related only by
`DefEq.recT`, with the same fields fixed.

In the models, `R[F]` is read as the elements `u` of `R` with `u.x = e_x` for
each `x := e_x` in `F` (`doc/RECORDS.md` §14). `NM` is interpreted by the
element `new Mon[a, N, …]`, whose field `A` is `N`, so it is in `Mon[a, N]`:
the checker is right and the kernel was incomplete. The kernel now has the
rule (`HasType.fixVal`, `UnitKernel/Rules.lean`):

> if `a : R[fs]`, `R[fs'] : U l`, every field fixed in `fs` is fixed in
> `fs'`, and `a.k ≡ v` for each field `k := v` of `fs'`, then `a : R[fs']`.

It adds fixed fields and never forgets one, as the checker does, so the
kernel still has no subtyping between record types. Weakening, substitution
and validity of contexts are proved for it.

### Collapsed contexts (resolved: the kernel changed)

When the level constraints in scope give `l+ ≤ l` (`a < b, b < a`), the
checker warns that everything collapses and accepts any judgement there
(`refl zero : Id N zero (suc zero)`, `U a : U a`). In the models levels are
natural numbers, so such a context has no instance and every judgement in it
holds vacuously: the checker is right. The kernel now has a rule `collapse`
in each of `IsType`, `HasType`, `TyEq` and `DefEq`: in a valid context, if
`LvLe Γ (l+) l` for a well-formed `l`, the judgement holds. `LvLe` itself is
unchanged (it is read in every semilattice with an inflationary successor;
the judgements that use it are covered by the rules above). Consistency is
not affected: a pure context has no constraints, and a constraint product
`[ψ]A` is eliminated only where `ψ` holds, which in an empty context it
does not for a collapsing `ψ`. Weakening, substitution and validity are
proved for the new rules. The model of phase 3 must interpret them by
emptiness of the context.

## The theorem

> If `checkUnitsF` accepts every declaration of a program `P`, there is a
> kernel program
> `prog` with `TrProgram P prog` and `ValidContext (Ctx.extend [] prog)`.

* **Filling needs no proof.** `checkUnitsF` runs the core `check` and
  `checkType` on the filled terms (`Unit/Units.lean`), so the theorem is
  about `check` and `infer`; `Fill` is outside what is trusted.
* **The translation is a relation.** `Tr Γ e t` relates a checker term to a
  kernel term; it is not a function. A member `a.l` is related to `proj k t`
  when the kernel types `t` at a record in which `l` is at position `k`: the
  existential of the theorem chooses the record, so the checker need not
  write it in the term. Constructor positions and records with level
  parameters (as a module of the levels holding the record) are encoded as on
  the branch `certified`.

## Phases

1. **Specification.** *Done* (`UnitProof/Spec/`). `TrE`, `TrUnits` and
   `TrProgram` (`Translate.lean`) relate the checker's expressions and units
   to kernel terms and segments; `CheckerCorrect` (`Statement.lean`) is the
   statement above; `Examples.lean` checks readings of small programs,
   including a member of a record found through the kernel type of its
   element. The relation has no case for what the core never sees or the
   earlier translation did not cover: holes and `projU` (removed by the
   filling pass), a sum outside the body of a data type, and a local group
   with units other than definitions (modules, instances or level
   variables in a `let`). If the checker accepts such a program, the
   statement as written is false for it; these cases are to be added to the
   relation (or the statement restricted) when the checking proof reaches
   them.

2. **Syntactic metatheory of the kernel.** *Done.* Weakening,
   substitution, instantiation, conversion of a hypothesis, validity of
   contexts, the shapes of data types, and the level solver against `LvLe`
   (`UnitProof/Kernel/`, `UnitProof/Level*`); and now:

   * the generation lemma (`Kernel/Inversion.lean`): every derivation of
     `HasType Γ t T` is the rule of the former of `t` (`HeadTyped`, its
     premises) followed by rules that do not look at the term (conversion,
     cumulativity, introduction and elimination of a constraint product,
     fixing fields by value, collapse: `Tail`); level and constraint
     products are typed only in a collapsed context;
   * the types of hypotheses and definitions of a valid context are types,
     and the bodies of definitions have them (`Kernel/EntryTypes.lean`), so
     the type of a variable is a type.

   * **presupposition, from the facts the models give**
     (`Kernel/Presupposition.lean`, with `Kernel/Records.lean`,
     `Kernel/Data.lean` and `Kernel/Split.lean`): the type of a typed term
     is a type, and the sides of an equation are typed. It is proved from
     the hypotheses collected in `ModelFacts` (`Kernel/ModelFacts.lean`):
     functionality for types and terms (`funct`, `functTm`); inversion of
     universes, products, sums, level and constraint products (`univInv`,
     `piInv`, `sigInv`, `lpiInv`, `cpiInv`); inversion of pairs, record
     types and record elements (`pairInv`, `recTInv`, `newInv`); instances
     (`instFunct`); inversion of a constructor at a data type (`conInv`);
     and inversion of a split at the types of its branches (`splitInv`).
     Each fact may also conclude that the context is collapsed. Phase 3
     discharges `ModelFacts`.

   Presupposition takes these facts as hypotheses because the remaining
   cases cannot be proved by induction on derivations, whatever the order
   of the lemmas:

   * `fstBeta` needs `a : A` from `pair a b : Σ A B`. The generation lemma
     gives `a : A'` with `Σ A' B'` reaching `Σ A B` by conversions:
     injectivity of `Σ` is needed.
   * `app` needs `B` to be a type under `A` from `Π A B` being a type. The
     typing `Π A B : U l` may go through `cpiIntro` (`Π A B : [c] U l'`) and
     a conversion `[c] U l' ≡ U l`; excluding it needs the discrimination of
     type formers (no constraint product equals a universe).
   * the congruences (`app`, `snd`, `lapp`, `proj`, `refArgs`, `con`) need
     functionality: substituting equal terms gives equal types.

   Injectivity and discrimination are false in a collapsed context and hold
   in the models, so only a model (or a confluence argument for reduction,
   which the typed η rules and fixed fields make doubtful) gives them. As
   in Abel, Öhman and Vezzosi, presupposition (their syntactic validity),
   functionality and injectivity are corollaries of the fundamental lemma of
   the logical relation.

3. **A model of the kernel (the main work).** A Kripke logical relation on
   the kernel, after Abel, Öhman and Vezzosi, *Decidability of conversion for
   type theory in type theory*: reducible types and terms over weak head
   reduction, and the fundamental lemma. Its corollaries are the fields of
   `ModelFacts` (and so presupposition, through phase 2): functionality, injectivity of the type formers (`Π`, `Σ`, `Id`,
   data types, record and segment types), their discrimination (also
   through constraint products), and canonical forms; a collapsed context
   is interpreted as empty. It must cover levels as a
   semilattice with hypotheses, cumulativity at the top, data types and
   splits, records with η and fixed fields (including `fixVal`), and module
   instances. The same model proves the second goal of the kernel,
   `Unit.Kernel.Consistent`, by canonicity at the empty type. Build it in
   layers: `Π`, `Σ`, `U`, `Id` and levels first; then data types; then
   records and segments.

4. **Values against terms.** A relation `v ~ t : A` between the checker's
   `Val`, `Env` and `Mod` (closures, lazy accesses to definitions, instances)
   and kernel terms, through read-back at fresh variables and kernel `DefEq`.
   `eval` is sound (related environments and substitutions give related
   results); so are the eliminators (`vapp` with splits, `vfst`, `vsnd`,
   `vproj`, `vlapp`, `vidj`), `memberAt` and `selfEnvFixed`. Fuel enters only
   as "if a value is returned"; `Val.err` is related to nothing.

5. **Reduction and conversion.** `whnfC` preserves the relation for any
   unfolding predicate, so locks are covered by the same proof (a lock only
   unfolds less). `conv`, `convNames`, `sameDef`, `conv'` and `convRest`:
   on related values at a type, `true` gives `DefEq`. η and the steps on
   records use the injectivity of phase 3. (`eqVal` is structural; the
   `unsafe` counters are the identity to the logic.)

6. **Checking.** By the termination measure of the checker, mutually for
   `check`, `infer`, `inferD`, `checkInfer` (with `fixedByValue`, now
   `fixVal`), `checkType`, `inferSort`, `sub`, `checkSplit`, `checkSplitI`,
   `recordBranch`, `checkSegT`, `checkMod`, `checkInst` and `checkLocal`:
   each `.ok` gives kernel derivations for the terms related by `Tr`. Levels
   are done (`checkLv` against `LvLe`).

7. **Programs.** `checkUnitsF` gives `ValidContext` by induction on the
   units: parameters, levels and constraints, groups, modules, instances.
   Locks and directives are skipped.

## Order and risks

* Carry the fragment `Π`, `Σ`, `U`, `Id`, levels and definitions through
  phases 1 to 7 first, so the whole chain is proved early; then widen each
  phase to data types, then to records and segments.
* The largest risk is the size of the logical relation for records and
  segments, where the certificates found most of the differences between the
  checker and the kernel.
* The checker's large mutual blocks with fuel may make functional induction
  slow. Refactoring them for proofs is allowed when the behaviour is the
  same; the test suite (`./run-tests-lean.sh`) checks it.
* What the translation on `certified` did not cover (some local groups,
  mutual definitions) must become cases of `Tr` or explicit exclusions of
  the theorem.
* Foundations: a new disagreement between the checker and the kernel is
  settled by the models, as above; anything the models do not settle is a
  question for the owner of the project, and is assumed meanwhile.
