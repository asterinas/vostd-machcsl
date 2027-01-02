import M0.Runtime.Kspace.Table.Cached.Protect
import M0.Runtime.Kspace.Table.DirectMap.PTE.Encode.ISA

/-! Preservation of the kernel mapping inputs during a root constructor
iteration. Both cached pages and pages delivered from either pool use
the same publication and child unlock. -/
namespace M0.Runtime.Kspace.Table
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open DirectMap.PTE.Encode (ISA)

set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

variable {img : Image} {b : BootConfig} {s t u v : State} {m n : Memory} {f : Bytes}
    {root a old word : PAddr} {d i : Nat} {l : BitVec 8} {xs : List PAddr}

theorem DirectMap.PTE.Encode.ISA.stack {q k harts} (cell : ISA m word harts) (edit : Writes m n q k)
    (low : q.toNat + k ≤ initStackPA.toNat + initStackSize) : ISA n word harts :=
  cell.preserve fun old lower _ => edit.keep old (.inl (Nat.le_trans low lower))

theorem Loop.Requested.isa (out : Requested b s t root d i f l)
    (cell : ISA s.mem word b.harts) : ISA t.mem word b.harts := by
  obtain ⟨_,enter,ready,call⟩ := out.trace
  exact ISA.stack (ISA.stack cell enter.writes (AllocEntry.Success.stackBound ready.room))
    call.writes ready.room.endBound

theorem Served.isa (out : Served b s t d xs a old l) (lo : 48 ≤ d)
    (cell : ISA s.mem word b.harts) : ISA t.mem word b.harts :=
  cell.move fun c old => out.post.keep old ⟨.inl (Nat.le_trans (by
    have room := out.enough lo
    rw [room.endAt]
    have := room.upper
    omega) c.bounds.1),
    by
      cases c with
      | field h => cases h <;> unfold Cache.Hit.Outside <;> decide +kernel
      | _ => unfold Cache.Hit.Outside; decide +kernel⟩

theorem AllocEntry.Success.Effect.isa (out : Effect b root a d m n) (p : Plan b)
    (room : AllocEntry.Room d) (low : 16 ≤ d) (parent : Slot.Frame b root)
    (child : Slot.Frame b a) (cell : ISA m word b.harts) : ISA n word b.harts := by
  refine out.preserve (P := fun mem => ISA mem word b.harts) p room low parent child cell
    (fun prev edit hi => ISA.stack prev edit hi) ?_
  intro m n z q k prev frame _ edit lo _
  have high := Nat.le_trans (frame.afterDataAt p 0 (by decide)) lo
  exact prev.high edit high

theorem DirectMap.PTE.Encode.ISA.release (cell : ISA m word b.harts) (p : Plan b)
    (child : Slot.Frame b a) (edit : Writes m n (Unlock.flag b a) 1) : ISA n word b.harts := by
  have high := Unlock.flag_high child p
  exact cell.high edit high

theorem Advance.Post.isa {sp} (out : Post b s t root sp i a) (p : Plan b)
    (child : Slot.Frame b a) (cell : ISA s.mem word b.harts) : ISA t.mem word b.harts :=
  cell.release p child out.writes

end M0.Runtime.Kspace.Table
