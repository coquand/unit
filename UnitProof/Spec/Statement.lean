module

public import UnitProof.Spec.Translate

/-!
# The correctness of the checker, stated

UnitProof/Spec/Statement.lean -- the statement that the checker is correct
against the kernel: every program it accepts has a reading in the kernel
(`TrProgram`) that is a valid context.

The checker runs the filling pass on each unit, then checks the filled unit
(`checkUnitsF`); the statement is about the filled units, so the filling
pass is not part of what is proved correct: whatever it writes is checked.

The proof is planned in `doc/METATHEORY-PLAN.md`.

## Main definitions

* `Unit.Spec.allOk`: the checker accepted every declaration.
* `Unit.Spec.filledUnits`: the units after the filling pass.
* `Unit.Spec.CheckerCorrect`: the statement.
-/

@[expose] public section

namespace Unit.Spec

open Unit.Kernel

/-- whether every declaration of a checked program was accepted -/
def allOk (evs : List Event) : Bool :=
  evs.all fun e => match e.result.get with
    | .ok _ => true
    | .error _ => false

/-- the units of a program after the filling pass -/
def filledUnits (us : List Decl) : List Decl :=
  (checkUnitsF defaultFuel (programCx us) us).2.2

/-- **The correctness of the checker.** If the checker accepts every
declaration of the program `us` (the units of the resolver), the filled
units have a reading in the kernel that is a valid context: each of its
declarations is derivable in `UnitKernel` after the ones before it. -/
def CheckerCorrect : Prop :=
  ∀ us : List Decl, allOk (checkUnitsF defaultFuel (programCx us) us).2.1 = true →
    ∃ prog, TrProgram (filledUnits us) prog ∧ ValidContext (Ctx.extend [] prog)

end Unit.Spec
