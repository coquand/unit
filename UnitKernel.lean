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
