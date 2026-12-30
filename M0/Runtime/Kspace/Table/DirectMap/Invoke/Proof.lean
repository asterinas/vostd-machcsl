import M0.Runtime.Kspace.Table.DirectMap.Invoke.Spec
import M0.Runtime.Kspace.Table.DirectMap.Invoke.Next.Link

/-! Specialize the loop call at the first physical page. The range
proof establishes that neither increment wraps and the page fits. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Invoke
open MachCSL M0.Early Allocation
open Cursor.Dfs.Start (Depth)

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

variable {s t : State} {d : Nat} {limit : PAddr} {l : Depth}

theorem Ready.next (h : Ready s d limit l) :
    Next.Ready s d 0 (direct 0) limit (.large l) :=
  ⟨h.room,h.space,h.stack,h.address,h.level,h.width,h.size,h.target,
    h.flags,h.kind,h.present,h.stride⟩

theorem Post.exactSize (out : Post s t d limit l) (h : Ready s d limit l) :
    (t.regs.get 19).toNat + l.width = limit.toNat ∧
    (t.regs.get 20).toNat = (direct 0).toNat + l.width ∧
    (t.regs.get 25).toNat = l.width := by
  have inside : l.width ≤ limit.toNat := by rw [h.chosen]; exact fits h.range
  have high := h.range.high
  have low : (0 : PAddr).toNat + l.width < 2^64 := by
    change 0 + l.width < 2^64
    omega
  have top : (direct 0).toNat + l.width < 2^64 := by
    rw [show (direct 0).toNat = 0xffff800000000000 from rfl]; omega
  obtain ⟨a,b,c⟩ := Next.Post.exactSize out inside low top
  change (t.regs.get 25).toNat = 0 + l.width at c
  rw [Nat.zero_add] at c
  exact ⟨a,b,c⟩

end M0.Runtime.Kspace.Table.DirectMap.Invoke
