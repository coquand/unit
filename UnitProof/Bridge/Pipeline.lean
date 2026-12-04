module

public import UnitProof.Bridge.Emit

/-!
# The verified pipeline

UnitProof/Bridge/Pipeline.lean -- the checker, followed by the translation
of the checked program to the kernel, the writing of its certificate and the
replay of the certificate. The pipeline accepts a program only if the checker
accepts it and the certificate of its translation replays.

## Main results

* `Unit.Bridge.verifyUnits`: translate, write the certificate, replay.
* `Unit.Bridge.checkVerified`: the checker, then `verifyUnits` on the units it
  filled.
* `Unit.Bridge.checkVerified_sound`: a program accepted by the pipeline
  translates to a valid context of the kernel: each of its declarations is
  derivable in `UnitKernel`, after the ones before it.

## What is trusted

The theorem is about the translation of the program; that the translation
says what the source says is not proved (`trProgram` is the specification of
the meaning of a program in the kernel). Neither the checker nor the writer
of certificates is trusted: the theorem holds whatever they do.

## Where the checker accepts more than the kernel

The pipeline is sound, not complete: some programs the checker accepts are
rejected by it, on purpose. (The other way round, the kernel has no locks: a
lock only makes the checker reject more, which does not matter here.)

* Collapsed contexts. When the level constraints in scope have no model
  (`a < b, b < a`), the checker warns that everything collapses and accepts
  anything there (`refl zero : Id N zero (suc zero)`). `UnitKernel` has no
  rule for an inconsistent context, so such declarations are not derivable
  in it, and the pipeline rejects the programs that contain them. This is a
  deliberate difference: the checker's collapse is a convenience for
  contexts that can never be instantiated, not part of the kernel.
* An element at a record type that fixes more fields than its own type
  (`NM : Mon[a]`, then `sub1 : Mon[a, N] = NM`). The checker accepts it by
  unfolding `NM` to an element whose field is `N`; in the kernel `NM` has
  only the type it was declared at, and record types with different fixed
  fields are not related, so the declaration is not derivable.

(Records whose first parameters are levels are translated as a module of
those levels holding the record, so their levels are module arguments; a
record type must then fix all of them.)
-/

@[expose] public section

namespace Unit.Bridge

open Unit.Kernel

/-- whether every declaration of a checked program was accepted -/
def allOk (evs : List Event) : Bool :=
  evs.all fun e => match e.result.get with
    | .ok _ => true
    | .error _ => false

/-- translate the units, write the certificate and replay it -/
def verifyUnits (us : List Decl) : Bool :=
  match trProgram us with
  | some prog =>
    match Emit.progCert [] prog with
    | some c => replayProgram c prog
    | none => false
  | none => false

/-- the units of a program after the checker has filled their holes -/
def filledUnits (us : List Decl) : List Decl :=
  (checkUnitsF defaultFuel (programCx us) us).2.2

/-- the checker, then the verification of the units it filled -/
def checkVerified (us : List Decl) : Bool :=
  allOk (checkUnitsF defaultFuel (programCx us) us).2.1 && verifyUnits (filledUnits us)

/-- the verification is sound: a verified list of units translates to a
valid context of the kernel -/
theorem verifyUnits_sound {us : List Decl} (h : verifyUnits us = true) :
    ∃ prog, trProgram us = some prog ∧ ValidContext (Ctx.extend [] prog) := by
  unfold verifyUnits at h
  split at h
  · rename_i prog htr
    split at h
    · exact ⟨prog, htr, replayProgram_sound h⟩
    · cases h
  · cases h

/-- Soundness of the verified pipeline: if it accepts a program, the
program (with the holes the checker filled) translates to the kernel, and
every declaration of the translation is derivable in `UnitKernel` after the
declarations before it. -/
theorem checkVerified_sound {us : List Decl} (h : checkVerified us = true) :
    ∃ prog, trProgram (filledUnits us) = some prog ∧ ValidContext (Ctx.extend [] prog) := by
  unfold checkVerified at h
  exact verifyUnits_sound (Bool.and_eq_true _ _ ▸ h).2

end Unit.Bridge
