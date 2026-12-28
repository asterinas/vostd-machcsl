import M0.Runtime.Metadata.Inputs
import M0.Runtime.Segments

/-! Exact four-block transition from the logger CSR read through the
AMO on the second byte of the serial word and the call to fmt::write. -/
namespace M0.Runtime.Metadata
open MachCSL LeanRV64D M0.Early M0.FrameMeta M0.Runtime.Report

set_option maxHeartbeats 1800000
set_option maxRecDepth 32768

def acquire (m : Memory) := Allocation.put Rust.serialPA 4 0x102 m

private theorem csr (bank : RamBank) (r : RegMap) (m : Memory) :
    M0.Runtime.program.step bank csrPC ⟨r,m⟩ = some (setupPC,⟨r.set 9 0,m⟩) := by
  kernel_rfl

private theorem setupLock (bank : RamBank) (r : RegMap) (m : Memory)
    (ha : r.get 8 = KA.serialPort) :
    M0.Runtime.program.step bank setupPC ⟨r,m⟩ = some (shiftPC,⟨prepared r,m⟩) := by
  have h : M0.Runtime.program.step bank setupPC ⟨r.set 8 KA.serialPort,m⟩ =
      some (shiftPC,⟨prepared (r.set 8 KA.serialPort),m⟩) := by kernel_rfl
  rw [set_known r _ _ ha] at h
  exact h

private theorem acquireLock (bank : RamBank) (r : RegMap) (m : Memory)
    (serial : Word m Rust.serialPA 4 2) :
    M0.Runtime.program.step bank shiftPC ⟨prepared r,m⟩ =
      some (formatPC,⟨locked (prepared r),acquire m⟩) := by
  have effect : M0.Runtime.program.step bank shiftPC ⟨prepared r,m⟩ =
      (Early.access Rust.serialPA 4 (some 0x102) m).bind fun (x,t) =>
        if x == 2 then some (formatPC,⟨locked (prepared r),t⟩) else none := by kernel_rfl
  rw [effect,Allocation.write_ok serial]
  rfl

private theorem callFormat (bank : RamBank) (r : RegMap) (m : Memory) :
    M0.Runtime.program.step bank formatPC ⟨acquired r,m⟩ =
      some (KA.fmtWrite,⟨fmtRegs r,m⟩) := by kernel_rfl

theorem logCall (b : BootConfig) (r : RegMap) (m : Memory) (ha : r.get 8 = KA.serialPort)
    (sp : r.get 2 = logSP) (gp : bootGP r) (hi : r.get 18 = b.limit)
    (serial : Word m Rust.serialPA 4 2) :
    M0.Runtime.program.run b.ram csrPC ⟨r,m⟩ 4 =
      some (KA.fmtWrite,⟨fmtRegs r,acquire m⟩) ∧ arguments (fmtRegs r) b := by
  refine ⟨?_,(FrameMeta.format b r ha sp gp hi).2⟩
  rw [Replay.Program.run,csr,Option.bind_some]
  have hs : (r.set 9 0).get 8 = KA.serialPort := ha
  rw [Replay.Program.run,setupLock _ _ _ hs,Option.bind_some,
    Replay.Program.run,acquireLock _ _ _ serial,Option.bind_some]
  change M0.Runtime.program.run b.ram formatPC ⟨acquired r,acquire m⟩ 1 = _
  rw [Replay.Program.run,callFormat,Option.bind_some]
  rfl

end M0.Runtime.Metadata
