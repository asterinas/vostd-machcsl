import M0.Runtime.Kspace.Table.Cached.Protect
import M0.Runtime.Kspace.Table.DirectMap.PTE.Encode.ISA

/-! Preservation of the two extension cells during a root constructor
iteration. Both cached pages and pages delivered from either pool use
the same publication and child unlock. -/
namespace M0.Runtime.Kspace.Table
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open DirectMap.PTE.Encode (ISA)

set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

variable {img : Image} {b : BootConfig} {s t u v : State} {m n : Memory} {f : Bytes}
    {root a old word : PAddr} {d i : Nat} {l : BitVec 8} {xs : List PAddr}

theorem DirectMap.PTE.Encode.ISA.stack {q k} (cell : ISA m word) (edit : Writes m n q k)
    (low : q.toNat + k ≤ initRoPA.toNat) : ISA n word :=
  ⟨edit.keep cell.armed (.inl (Nat.le_trans low (by decide +kernel))),
   edit.keep cell.mask (.inl (Nat.le_trans low (by decide +kernel)))⟩

theorem Loop.Requested.isa (out : Requested b s t root d i f l)
    (cell : ISA s.mem word) : ISA t.mem word := by
  obtain ⟨_,enter,ready,call⟩ := out.trace
  exact ISA.stack (ISA.stack cell enter.writes (Boot.rootBelow ready.room.frame))
    call.writes ready.room.below

theorem Served.isa (out : Served b s t d xs a old l) (lo : 48 ≤ d)
    (cell : ISA s.mem word) : ISA t.mem word :=
  ⟨out.post.keep cell.armed ⟨.inl (Nat.le_trans (out.enough lo).below (by decide +kernel)),
      by unfold Cache.Hit.Outside; decide +kernel⟩,
   out.post.keep cell.mask ⟨.inl (Nat.le_trans (out.enough lo).below (by decide +kernel)),
      by unfold Cache.Hit.Outside; decide +kernel⟩⟩

theorem AllocEntry.Success.Effect.isa (out : Effect b root a d m n) (p : Plan b)
    (room : AllocEntry.Room d) (low : 16 ≤ d) (parent : Slot.Frame b root)
    (child : Slot.Frame b a) (cell : ISA m word) : ISA n word := by
  refine out.preserve (P := fun mem => ISA mem word) p room low parent child cell
    (fun prev edit hi => ISA.stack prev edit hi) ?_
  intro m n z q k prev frame _ edit lo _
  have high := Nat.le_trans (frame.afterDataAt p 0 (by decide)) lo
  exact ⟨edit.keep prev.armed (.inr (Nat.le_trans (by decide +kernel) high)),
    edit.keep prev.mask (.inr (Nat.le_trans (by decide +kernel) high))⟩

theorem DirectMap.PTE.Encode.ISA.release (cell : ISA m word) (p : Plan b)
    (child : Slot.Frame b a) (edit : Writes m n (Unlock.flag b a) 1) : ISA n word := by
  have high := Unlock.flag_high child p
  exact ⟨edit.keep cell.armed (.inr (Nat.le_trans (by decide +kernel) high)),
    edit.keep cell.mask (.inr (Nat.le_trans (by decide +kernel) high))⟩

theorem Advance.Post.isa {sp} (out : Post b s t root sp i a) (p : Plan b)
    (child : Slot.Frame b a) (cell : ISA s.mem word) : ISA t.mem word :=
  cell.release p child out.writes

end M0.Runtime.Kspace.Table
