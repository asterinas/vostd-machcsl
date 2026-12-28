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

def snapshot : Binary.Snapshot :=
  [⟨KA.fmtWrite.toNat, 144, 0xfb8a0de3056a0a63bff199d210051c639a82865285ce854a00054a6300160993038a1513120a0663864e0009ca030b8512051e639602858ae866e426e04a6590618800a405b3004b9513a02502050c930c000c136000053708000b130184ba834b81160a056300064a0314059663892a0016f59384ae8436ec66f062f45ef85afc56e0d2e4cee8caeca6f0a2f4867159⟩]

def tagPC := KA.fmtWrite + 0x26
def entrySites : List Site := rv_sites% snapshot [KA.fmtWrite,tagPC]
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
