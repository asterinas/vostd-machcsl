import M0.Runtime.Kspace.Table.Boot.KernelExit.Link
import M0.Runtime.Kspace.Table.Boot.KernelResume.Link

/-! The epilogue returns to the call site in ostd::init. The next
function reuses the same link slot, reads the ready flag and recovers
the root descriptor just published by the constructor. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelExit
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Report (Word)
open Iris Iris.BI Iris.ProofMode

set_option maxHeartbeats 3000000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t z : State} {inv : Cached.Inventory} {a : PAddr}

def callerSP := Stack.addr cursorDepth + 416
def resumeRows := Early.code KernelResume.ret ++ KernelResume.rows
def completeRows := finishRows ++ resumeRows

structure Resumed (s z : State) (a : PAddr) : Prop where
  trace : ∃ t, Released s t ∧ KernelResume.Post t z callerSP (Slot.va a 0)

theorem Released.next (h : Released s t) (root : s.regs.get 8 = Slot.va a 0) :
    KernelResume.Ready t callerSP (Slot.va a 0) := by
  obtain ⟨data,flag⟩ := h.fields
  obtain ⟨_,_,_,_,input,post⟩ := h.trace
  rw [root] at data
  have ra := input.saved.2 (1,408) (by decide +kernel)
  exact KernelResume.readyAt post.stack (post.writes.has ⟨_,ra.2⟩) data flag

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF}

theorem complete (cpu : CPU) (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (unlocked : KernelMap.Unlocked b s inv a) :
    Binary.path phys K cpu cfg KernelMap.nextPC (s.own cpu) completeRows KernelResume.refPC
      iprop(∃ z : State, ⌜Resumed s z a⌝ ∗ z.own cpu) := by
  refine Binary.path.bind (post := Released s) (own := fun t : State => t.own cpu)
    (finish cpu hc image access unlocked) ?_
  intro t out
  have ret := KernelResume.returnToCaller cpu hc image access (out.returnAddress unlocked.caller)
  have call := KernelResume.run cpu hc image access (out.next unlocked.root)
  apply (ret.append call).consequence .rfl
  iintro ⟨%z,%post,Hz⟩
  iexists z
  iframe Hz
  ipureintro
  exact ⟨t,out,post⟩

end M0.Runtime.Kspace.Table.Boot.KernelExit
