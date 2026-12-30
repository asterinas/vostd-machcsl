import M0.Runtime.Kspace.Table.DirectMap.Release.Finish.Spec
import M0.Runtime.Kspace.Table.Unlock.Proof

/-! The one-byte store cannot overlap any of the thirteen saved words. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Release.Finish
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

variable {b : BootConfig} {s u t : State} {a : PAddr} {d : Nat}

def returned (s u : State) (pa : PAddr) : State :=
  ⟨Callee.Frame.restored Enter.bytes s.regs u.regs,(Unlock.released u pa).mem⟩

theorem saved (p : Plan b) (h : Ready b s u a d) :
    Callee.Frame.Saved Enter.bytes (Enter.sp d) s.regs (Unlock.released u (Unlock.flag b a)).mem := by
  have high := Nat.le_trans Cursor.Dfs.Root.stackBelow (Unlock.flag_high h.unlock.frame p)
  refine h.saved.keep (Unlock.post (s := u) h.unlock.byte).writes ?_
  apply List.all_eq_true.mpr
  intro c hit
  have slot := (of_decide_eq_true (List.all_eq_true.mp h.layout.ready _
    (List.mem_map_of_mem hit))).2
  simp only [Span.covers,Bool.and_eq_true,decide_eq_true_eq] at slot
  exact decide_eq_true (.inr (Nat.le_trans slot.2 high))

theorem pop (p : Plan b) (h : Ready b s u a d) :
    Early.run restorePC (Unlock.released u (Unlock.flag b a)) restore imageBank =
      some (jumpPc (s.regs.get 1),returned s u (Unlock.flag b a)) :=
  Callee.Frame.restore (q := u.regs) (xs := restore) (pc := restorePC)
    (by kernel_rfl) (saved p h) h.ptr h.origin rfl

theorem post (h : Ready b s u a d) : Post b s u (returned s u (Unlock.flag b a)) a := by
  have out := Unlock.post (s := u) h.unlock.byte
  exact ⟨⟨Callee.Frame.restored_regs _ _ _,h.gp,h.tp⟩,out.word,out.writes⟩

end M0.Runtime.Kspace.Table.DirectMap.Release.Finish
