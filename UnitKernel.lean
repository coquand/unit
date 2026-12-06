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
`splitBeta`, and a definition in the arguments of a segment having the value
of its body. Two differences remain, where the checker accepts judgements not
derivable here:

* Collapsed contexts. When the level constraints in scope have no model
  (`a < b, b < a`), the checker warns that everything collapses and accepts
  anything there (`refl zero : Id N zero (suc zero)`). The kernel has no rule
  for an inconsistent context. This is deliberate: the collapse is a
  convenience of the checker for contexts that can never be instantiated.
* An element at a record type that fixes more fields than its own type
  (`NM : Mon[a]`, then `sub1 : Mon[a, N] = NM`). The checker accepts it by
  unfolding `NM` to an element whose field is `N`; here `NM` has only the
  type it was declared at, and record types with different fixed fields are
  not related.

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
