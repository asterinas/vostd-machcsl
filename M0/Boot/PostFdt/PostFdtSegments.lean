import M0.Boot.Executor
import M0.Boot.PostFdt.PostFdtCopy
import M0.Boot.PostFdt.PostFdtOnce
import MachCSL.URunRW

/-! The doubleword and control instructions around both Once loops.
The first return slot overlaps the later frame for EarlyBootInfo. Track
it as one of the nine saved stack words throughout both calls. -/

namespace M0.Rust.PostFdt
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

abbrev WordArray := Nat → Addr

def initialOuter (s0 s1 : Addr) : WordArray := fun i => if i = 0 then s1 else s0

def firstOuter (r : RegMap) : WordArray :=
  fun i => if i = 0 then r.get 8 else (KA.riscv_boot + 0x170)

def firstSaved (save : WordArray) : WordArray :=
  fun i => if i = 8 then (KA.fdtOnce + 0x20) else save i

def outer (r : RegMap) : WordArray :=
  fun i => if i = 0 then r.get 8 else (KA.riscv_boot + 0x182)

def saved (r : RegMap) : WordArray
  | 8 => (KA.infoOnce + 0x26)
  | 7 => KA.earlyInfo
  | 6 => r.get 9
  | 5 => r.get 18
  | 4 => r.get 19
  | 3 => r.get 20
  | 2 => r.get 21
  | 1 => r.get 22
  | _ => r.get 23

def frameSlots (blob : Addr) (save spill copy glob : WordArray) : Block.Slots :=
  series savePA 9 save ++ series (savePA + 72) 2 spill ++
  [((KA.stackTop - 0x80), blob)] ++ series copyPA 7 copy ++ series globalPA 7 glob

def fastRegs (r : RegMap) (w : WordArray) : RegMap :=
  ((copyRegs r w).set 12 0).set 13 2

def enterRegs (r : RegMap) (w : WordArray) : RegMap :=
  let q := ((fastRegs r w).set 2 (KA.sp - 0x90)).set 8 KA.deviceTree
  let q := ((q.set 1 (KA.fdtOnce + 0x18)).set 1 (KA.fdtOnce + 0x20)).set 2 (KA.sp - 0xa0)
  ((q.set 12 255).set 13 (KA.deviceTree + 0x38)).set 14 1

def acquired (r : RegMap) (w : WordArray) : RegMap :=
  ((enterRegs r w).set 15 0).set 16 0

def publishRegs (r : RegMap) (w : WordArray) : RegMap :=
  let q := (((acquired r w).set 16 0).set 12 (w 4)).set 13 (w 5)
  let q := ((q.set 14 (w 6)).set 15 (w 0)).set 16 (w 1)
  (q.set 17 (w 2)).set 11 (w 3)

def releaseRegs (r : RegMap) (w : WordArray) : RegMap :=
  (publishRegs r w).set 11 2

def earlyRegs (r : RegMap) (w : WordArray) : RegMap :=
  let q := ((releaseRegs r w).set 1 (KA.fdtOnce + 0x20)).set 2 (KA.sp - 0x90)
  let q := ((q.set 10 KA.deviceTree).set 1 (KA.riscv_boot + 0x170)).set 8 (r.get 8)
  let q := ((q.set 2 stackVA).set 10 (PcRel.upper (KA.riscv_boot + 0x170) KA.earlyInfo)).set 10 KA.earlyInfo
  ((q.set 11 stackVA).set 1 (PcRel.upper (KA.riscv_boot + 0x17a) KA.infoOnce)).set 1 (KA.riscv_boot + 0x182)

def fast2Regs (r : RegMap) (w : WordArray) : RegMap :=
  let q := ((earlyRegs r w).set 12 0x3000).set 12 (KA.earlyInfo + 0x3000)
  (q.set 12 0).set 13 2

def enter2Regs (blob : Addr) (r : RegMap) (w : WordArray) : RegMap :=
  let q := (((fast2Regs r w).set 2 (KA.sp - 0x90)).set 11 blob).set 8 KA.earlyInfo
  let q := ((q.set 1 (KA.infoOnce + 0x1e)).set 1 (KA.infoOnce + 0x26)).set 2 (KA.sp - 0x280)
  let q := ((q.set 12 0x3000).set 12 0x2f10).set 2 (KA.sp - 0x3190)
  let q := ((q.set 8 KA.earlyInfo).set 18 0x3000).set 9 0x3070
  ((q.set 9 (KA.earlyInfo + 0x3070)).set 10 255).set 12 1

def acquired2 (blob : Addr) (r : RegMap) (w : WordArray) : RegMap :=
  ((enter2Regs blob r w).set 13 0).set 14 0

def exitRegs (blob : Addr) (r : RegMap) (w : WordArray) : RegMap := (acquired2 blob r w).set 14 0

variable [platform : Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
  (cpu : CPU) (c : MConf) (hc : Config (GF := GF) c) (blob : Addr)

theorem checkEnter (r : RegMap) (w save g : WordArray) (s0 s1 : Addr) :
    (executor cpu c hc).Proves (KA.fdtOnce + 0x10) ⟨fastRegs r w, frameSlots blob save (initialOuter s0 s1) w g⟩
      (enterRows ++ startRows)
      (KA.fdtSlow + 0xe) ⟨enterRegs r w, frameSlots blob (firstSaved save) (firstOuter r) w g⟩ := by
  symexec_until (KA.fdtSlow + 0xe)

theorem checkPublish (r : RegMap) (w save g : WordArray) :
    (executor cpu c hc).Proves (KA.fdtSlow + 0x2e) ⟨acquired r w, frameSlots blob (firstSaved save) (firstOuter r) w g⟩
      (testRows ++ publishRows)
      (KA.fdtSlow + 0x8e) ⟨publishRegs r w, frameSlots blob (firstSaved save) (firstOuter r) w w⟩ := by
  symexec_until (KA.fdtSlow + 0x8e)

theorem checkLeave (r : RegMap) (w save : WordArray) :
    (executor cpu c hc).Proves (KA.fdtSlow + 0x98) ⟨releaseRegs r w, frameSlots blob (firstSaved save) (firstOuter r) w w⟩
      (leaveRows ++ returnRows ++ earlyRows)
      KA.infoOnce ⟨earlyRegs r w, frameSlots blob (firstSaved save) (firstOuter r) w w⟩ := by
  symexec_until KA.infoOnce

theorem checkEnter2 (r : RegMap) (w save : WordArray) :
    (executor cpu c hc).Proves (KA.infoOnce + 0x14) ⟨fast2Regs r w, frameSlots blob (firstSaved save) (firstOuter r) w w⟩
      (enter2Rows ++ start2Rows)
      (KA.infoSlow + 0x2e) ⟨enter2Regs blob r w, frameSlots blob (saved r) (outer r) w w⟩ := by
  symexec_until (KA.infoSlow + 0x2e)

theorem checkExit (r : RegMap) (w : WordArray) :
    (executor cpu c hc).Proves (KA.infoSlow + 0x46) ⟨acquired2 blob r w, frameSlots blob (saved r) (outer r) w w⟩ test2Rows
      (KA.infoSlow + 0x96) ⟨exitRegs blob r w, frameSlots blob (saved r) (outer r) w w⟩ := by
  symexec_until (KA.infoSlow + 0x96)

end M0.Rust.PostFdt
