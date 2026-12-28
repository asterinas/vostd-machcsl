import M0.Runtime.TailBoot
import M0.Runtime.Resume
import M0.Runtime.ResetGprs

/-! Only GPRs flow from the representative handoff file into the
executable state. The machine proof still uses the actual reset CSRs. -/

namespace M0.Runtime.Input
open MachCSL LeanRV64D

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (k : Fin i.config.harts)

def replayStart (img : Image) : Early.State :=
  let hid := bootHid (i.hart k)
  i.resume k img (Reset.landAt hid pa bootSeed)

theorem replayStart_eq (img : Image) :
    i.replayStart k img = i.tailStart k img (i.handoffFile k) := by
  let g := Reset.landAt (bootHid (i.hart k)) pa bootSeed
  have h : hartGprs (i.handoffFile k) = hartGprs g := bootGprs _ _ _
  have ra : i.handoffFile k .x1 = g .x1 := List.cons.inj h |>.1
  have regs : handoffRegs (i.handoffFile k) = handoffRegs g := by
    unfold handoffRegs
    rw [h]
  unfold replayStart tailStart
  dsimp only
  rw [resume_eq]
  unfold tailMem atChosen atOnce firstRegs
  rw [regs, ra]

end M0.Runtime.Input
