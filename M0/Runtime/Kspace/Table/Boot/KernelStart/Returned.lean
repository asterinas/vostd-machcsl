import M0.Runtime.Kspace.Table.Boot.KernelStart.Switch
import M0.Runtime.Kspace.Table.Boot.KernelResume.Return.Link

/-! Recover the return slot from the actual caller. Only completed
constructors resume in ostd::init. Other layouts keep their checkpoint. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelStart
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open KernelResume (backPC)

set_option maxRecDepth 65536

variable {b : BootConfig} {img : Image} {s u z : State} {r : FreeRAM}
    {a word parent : PAddr} {x : BitVec 32}

theorem Completed.returnReady (h : Completed img b s u r a x word parent) (yes : prepared b = true) :
    KernelResume.Return.Ready u KernelExit.callerSP backPC := by
  obtain ⟨_,prior,out⟩ := h.active yes
  obtain ⟨_,_,resumed⟩ := (prior.done yes).1
  obtain ⟨_,_,post⟩ := resumed.trace
  exact ⟨(out.keeps 2 (by decide)).trans post.stack,out.saved⟩

def resumePC (b : BootConfig) := if prepared b then backPC else invokePC b

structure Returned (img : Image) (b : BootConfig) (s z : State) (r : FreeRAM)
    (a : PAddr) (x : BitVec 32) (word parent : PAddr) : Prop where
  trace : ∃ u, Completed img b s u r a x word parent ∧
    z = if prepared b then KernelResume.Return.restored u KernelExit.callerSP backPC else u

theorem Returned.pending (h : Returned img b s z r a x word parent) (no : prepared b = false) :
    Reached img b s z r a x word parent := by
  obtain ⟨u,done,eq⟩ := h.trace
  rw [no,ite_eq_right (by decide : ¬ false = true)] at eq
  exact eq.symm ▸ done.pending no

theorem Returned.installed (h : Returned img b s z r a x word parent) (yes : prepared b = true)
    (cfg : MConf) :
    resumePC b = backPC ∧ z.regs.get 1 = backPC ∧ z.regs.get 2 = KernelExit.callerSP ∧
    (finalConfig b a cfg).satp = PagingMode.sv48.satp (Tree.ppn a) ∧
    Report.Word z.mem (Slot.pa b a 5) 8 2 ∧ KernelResume.Fields z.mem (Slot.va a 0) := by
  obtain ⟨u,done,eq⟩ := h.trace
  rw [eq,resumePC,ite_eq_left yes,ite_eq_left yes]
  exact ⟨rfl,rfl,rfl,done.installed yes cfg⟩

end M0.Runtime.Kspace.Table.Boot.KernelStart
