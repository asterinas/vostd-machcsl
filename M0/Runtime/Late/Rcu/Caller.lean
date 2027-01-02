import M0.Runtime.Late.Rcu.Link
import M0.Runtime.Late.Probe.Installed

/-! Recover the two spill slots from the actual returned state. The
guard release, activation frame and reference increment preserve their
availability. The LR operand is the same word as before the call. -/
namespace M0.Runtime.Late.Rcu
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode
open Kspace.Table.Boot

set_option maxHeartbeats 1200000
set_option maxRecDepth 65536

open KernelStart

variable {b : BootConfig} {s z : State} {r : FreeRAM} {img : Image}
    {x w : BitVec 32} {a word parent : PAddr}

/-- These slots are above the generic stack window. Their ownership
comes from the spills saved by the page-table constructor. -/
theorem callerSlot (h : Returned img b s z r a x word parent) (yes : prepared b = true)
    (slot : Binary.Reg × BitVec 12) (saved : slot ∈ KernelExit.slots) :
    Has z.mem (physical (Stack.addr cursorDepth + slot.2.signExtend 64)) 8 := by
  obtain ⟨u,done,eq⟩ := h.trace
  obtain ⟨_,prior,out⟩ := done.active yes
  obtain ⟨_,_,resumed⟩ := (prior.done yes).1
  obtain ⟨_,released,post⟩ := resumed.trace
  obtain ⟨_,_,_,_,input,leave⟩ := released.trace
  rw [eq,ite_eq_left yes]
  exact out.writes.has (post.writes.has (leave.writes.has ⟨_,(input.saved.2 slot saved).2⟩))

theorem callerReady (h : Returned img b s z r a x word parent) (yes : prepared b = true) :
    Ready (Probe.entered z 0) KernelExit.callerSP := by
  have ra := callerSlot h yes (1,408) (by decide +kernel)
  have s0 := callerSlot h yes (8,400) (by decide +kernel)
  obtain ⟨_,_,eq⟩ := h.trace
  refine ⟨?_,?_,?_,by decide +kernel⟩
  · rw [eq,ite_eq_left yes]
    rfl
  · exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,ra⟩
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,s0⟩

def atLR (z : State) := result (Probe.entered z 0) KernelExit.callerSP
def coldRows := Probe.rcuRows ++ rows

theorem beforeLR (h : Returned img b s z r a x word parent) (yes : prepared b = true)
    (flagWord : Report.Word z.mem (phys Probe.rcu.flag) 4 w) :
    Post (Probe.entered z 0) (atLR z) KernelExit.callerSP ∧
    (atLR z).regs.get 11 = Probe.rcu.flag ∧ Report.Word (atLR z).mem (phys Probe.rcu.flag) 4 w := by
  have post := (callerReady h yes).post
  refine ⟨post,post.flag,?_⟩
  obtain ⟨_,first,second⟩ := post.writes
  exact second.keep (first.keep flagWord (by decide +kernel)) (by decide +kernel)

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cpu : CPU} {c : MConf} {K : IProp GF} {root : BitVec 44}

theorem toLR (hc : KernelResume.Switch.Configured (GF := GF) c root)
    (access : Access cpu c K) (h : Returned img b s z r a x word parent)
    (yes : prepared b = true) (flagWord : Report.Word z.mem (phys Probe.rcu.flag) 4 w)
    (cold : nthByte (n := 4) w 0 = 0) :
    Binary.path phys K cpu c KernelResume.backPC (z.own cpu) coldRows lrPC ((atLR z).own cpu) := by
  have prologue := valid hc access (callerReady h yes)
  simp only [Binary.Contract.Valid,contract] at prologue
  exact (Probe.enterZero hc access.toAccess flagWord cold).append prologue

end M0.Runtime.Late.Rcu
