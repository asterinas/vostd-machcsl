import M0.Code.FormatImage
import M0.Runtime.Extend
import M0.Runtime.Early.Within
import M0.Runtime.Metadata.Boot

/-! Instructions from the linked Rust formatter. The snapshot is only
used to decode the sites. Every row is checked against the loaded ELF
when the new dispatcher is linked. -/
namespace M0.Runtime.Format
open MachCSL LeanRV64D M0.Early M0.Mapped FrameMeta

set_option maxHeartbeats 5200000
set_option maxRecDepth 65536

def inlinePC := rv_pc% KA.fmtWrite [132]
def tagPC := rv_pc% KA.fmtWrite [17]
def entrySites : List Site := rv_sites% KA.formatSnapshot [KA.fmtWrite,tagPC]
def entry : Replay.Piece := Replay.basic KA.fmtWrite entrySites
def extended := program.insert entry

theorem fresh : program.lookup entry.pc = none := terminal
theorem entryCount : entry.rows.length = 17 := by kernel_rfl
theorem available : Input.fresh entry.rows = true := by decide +kernel
theorem below : (pcs entry.rows).all (fun a =>
    decide (a.toNat + 4 ≤ Bss.startPA.toNat + Bss.size)) = true := by decide +kernel
theorem covered : (pcs entry.rows).all (fun a =>
    decide (kernelWindow.contains a 4)) = true := by decide +kernel

theorem entry_step (bank : RamBank) (s : State) :
    extended.step bank KA.fmtWrite s = Early.run KA.fmtWrite s entrySites bank :=
  Replay.Program.step_insert program entry bank s

end M0.Runtime.Format
