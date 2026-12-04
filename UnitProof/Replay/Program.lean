module

public import UnitProof.Replay.Core

/-!
# Replaying a program

UnitProof/Replay/Program.lean -- a program, translated to the kernel, is a
list of declarations: a segment after the empty context. Its certificate
gives one certificate for each declaration. The replayer accepts the program
only if every declaration is valid in the kernel.

## Main results

* `Unit.Kernel.replayProgram`: replay the certificate of a program.
* `Unit.Kernel.replayProgram_sound`: an accepted program is a valid context.
-/

@[expose] public section

namespace Unit.Kernel

/-- replay the certificate of a program, given as its declarations in order -/
def replayProgram (c : Cert) (prog : Segment) : Bool :=
  (c.replayExt [] .nil prog).isSome

/-- Soundness of the replayer: every declaration of an accepted program is
valid in the kernel, in the context of the declarations before it. -/
theorem replayProgram_sound {c : Cert} {prog : Segment} (h : replayProgram c prog = true) :
    ValidContext (Ctx.extend [] prog) := by
  unfold replayProgram at h
  match hr : c.replayExt [] .nil prog, h with
  | some p, _ => exact p.down

end Unit.Kernel
