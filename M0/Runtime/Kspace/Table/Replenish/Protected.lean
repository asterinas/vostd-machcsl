import M0.Runtime.Kspace.Table.Replenish.Recovered
import M0.Runtime.Kspace.Table.Replenish.Response

/-! Across a cache miss, protect the complete live part of the
constructor's caller, the parent descriptor and the preemption word.
The user's order and the allocator's choice of pool do not matter. -/
namespace M0.Runtime.Kspace.Table.Replenish
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {img : Image} {b : BootConfig} {s t u v w : State} {r : FreeRAM} {xs : List PAddr}
    {a z old : PAddr} {x : BitVec 32} {m n : Memory} {d : Nat}
open Iris.BI Iris.ProofMode
variable {root : PAddr} {real : BootImage} {l : BitVec 8} {used : List PAddr} {i : Nat}
open Pool.Transfer.Pools (View)
variable {y : View} {f : Bytes} {regs : RegMap} {cnt : BitVec 16}
open Pool
variable {r₀ q : RegMap}
variable {history : Refill.History} {inv : Cached.Inventory} {y' : View}
    {prev : State} {value : PAddr}

theorem Prior.protected {page : PAddr} (p : Plan b) (frame : Slot.Frame b page) (room : AllocEntry.Room d)
    (h : Prior img b s t root d old y r₀ q) :
    AllocEntry.Success.Preserved b page d s.mem t.mem := by
  obtain ⟨_,enter,scan⟩ := h.post.trace
  rw [scan.mem]
  refine ⟨enter.shape h.input.ready,?_⟩
  intro addr len val word held
  rcases held with stack | data | ⟨rfl,rfl⟩
  · apply enter.keepAt h.input.ready word
    · rw [room.base] at stack; omega
    · exact .inr (Nat.le_trans stack.2 (by decide +kernel))
    · exact .inr (Nat.le_trans stack.2 (by decide +kernel))
  · have bound := Nat.le_trans (frame.afterDataAt p 0 (by decide)) data.1
    exact enter.keep h.input.ready word (Nat.le_trans (by decide +kernel) bound)
      (.inl (Nat.le_trans (by decide +kernel) bound)) (.inl (Nat.le_trans (by decide +kernel) bound))
  exact enter.keep h.input.ready word (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem returning {hit : Bool} (p : Plan b) (frame : Slot.Frame b root)
    (post : Cache.Refill.Resume.Post s w u old a hit) :
    AllocEntry.Success.Preserved b root d w.mem u.mem := by
  refine ⟨post.shape,?_⟩
  intro addr len val word held
  rcases held with stack | data | ⟨rfl,rfl⟩
  · exact post.keep word (.inr (Nat.le_trans stack.2 (by decide +kernel)))
      ⟨.inr (Nat.le_trans stack.2 (by decide +kernel)),
        .inr (Nat.le_trans stack.2 (by decide +kernel))⟩
  · exact post.high word (Nat.le_trans (frame.afterDataAt p 0 (by decide)) data.1)
  exact post.fixed word (by decide +kernel) (by unfold Cache.Complete.Outside; decide +kernel)

theorem chain {o : Memory} (first : AllocEntry.Success.Preserved b root d m n)
    (second : AllocEntry.Success.Preserved b root d n o) :
    AllocEntry.Success.Preserved b root d m o :=
  ⟨first.toShape.trans second.toShape,fun w held => second.keep (first.keep w held) held⟩

end M0.Runtime.Kspace.Table.Replenish
