module

public import UnitKernel.Rules
public import UnitKernel.Examples

/-!
# UnitKernel: the rules of Unit as inductive judgements

A small kernel for the foundations of Unit, independent of the checker in
`Unit/`. It is the specification for two verification goals:

1. **Correctness of the checker.** Every judgement the checker accepts is
   derivable here. The kernel may derive more (it has no locks, and compares
   data types, splits and records structurally), never less of what the
   checker accepts.
2. **Consistency.** In the pure theory, with no assumptions, the empty data
   type has no element (`Unit.Kernel.Consistent`). Later, the same with
   univalence, replacement and other principles as segment parameters.

## Known gaps between the checker and the kernel

An attempt to verify the checker by certificates (translation to the kernel,
an untrusted certificate writer and a verified replayer; kept on the branch
`certified`) found these. The corrections to the kernel it led to are part of
the rules: the scope of the sort of a data type, the premises of `split` and
`splitBeta`, a definition in the arguments of a segment having the value of
its body, and the typing of an element at a record type with more fields
fixed, by the values of its fields (`HasType.fixVal`; `NM : Mon[a]`, then
`sub1 : Mon[a, N] = NM`, valid in the reading of `R[F]` of
`doc/RECORDS.md` §14). One difference remains, where the checker accepts
judgements not derivable here:

* Collapsed contexts. When the level constraints in scope have no model
  (`a < b, b < a`), the checker warns that everything collapses and accepts
  anything there (`refl zero : Id N zero (suc zero)`). The kernel has no rule
  for an inconsistent context. This is deliberate: the collapse is a
  convenience of the checker for contexts that can never be instantiated.

`doc/METATHEORY-PLAN.md` plans the proof of the checker against these rules.

The kernel also differs from the surface language in ways a translation must
bridge: it projects members of records and names constructors by position,
so a translation needs the record type of each projected element (the
checker does not record it), and records whose first parameters are levels
are expressed as a module of those levels holding the record.

## Modules

The library has these modules:

* `UnitKernel.Syntax`: levels, terms (de Bruijn), context entries, renaming
  and substitution.
* `UnitKernel.Context`: contexts, references through module instances, and
  the types of constructors, splits and record members.
* `UnitKernel.Rules`: the judgements `ValidContext`, `ValidSegment`,
  `IsType`, `HasType`, `TyEq` and `DefEq`, with their auxiliaries, and the
  statement `Consistent`.
* `UnitKernel.Examples`: derivations that check the rules and helpers on
  small examples.
-/
