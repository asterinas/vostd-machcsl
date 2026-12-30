import M0.Runtime.Kspace.Table.Loop.Entries
import M0.Runtime.Kspace.Table.AllocEntry.Link
import M0.Runtime.Kspace.Table.AllocEntry.Skip
import M0.Runtime.Kspace.Table.Enter.Link
import M0.Runtime.Kspace.Table.Advance.Link

/-! A single trip through the root loop up to the allocation request
or the failed unwrap. Both options depend on the level byte and the
PTE loaded from the same page that stays in the caller's ownership. -/
namespace M0.Runtime.Kspace.Table.Loop
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Report (Word)
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

variable {b : BootConfig} {img : Image} {root child : PAddr} {s u t : State}
    {f : Bytes} {d i j : Nat} {l : BitVec 8}

structure Point (b : BootConfig) (s : State) (root : PAddr) (d i : Nat) (l : BitVec 8) : Prop where
  live : Enter.Live s root (AllocEntry.top d) i
  room : AllocEntry.Room d
  slot : Slot.Frame b root
  region : Memset.Region b.ram root 4096
  level : Word s.mem (Slot.pa b root 0 + 3) 1 l

def requestRows := Enter.body ++ AllocEntry.startRows
def rejectRows (l : BitVec 8) := (Enter.body ++ AllocEntry.skipRows l) ++ Advance.failed

structure Requested (b : BootConfig) (s t : State) (root : PAddr) (d i : Nat) (f : Bytes)
    (l : BitVec 8) : Prop where
  trace : ∃ u, Enter.Post s u root (AllocEntry.top d) i (Enter.selected f i) ∧
    AllocEntry.Ready b u root d i (Enter.selected f i) l ∧ AllocEntry.Called u t d l

structure Rejected (s t : State) (root : PAddr) (d i : Nat) (f : Bytes) : Prop where
  trace : ∃ u v, Enter.Post s u root (AllocEntry.top d) i (Enter.selected f i) ∧
    AllocEntry.Unchanged u v d ∧ Advance.Failed v t

theorem Point.endAt (h : Point b s root d i l) :
    (physical (AllocEntry.top d)).toNat + 32 ≤ initStackPA.toNat + initStackSize := by
  rw [← h.room.pastSpills,h.room.base]
  have := h.room.upper
  omega

theorem Point.below (h : Point b s root d i l) :
    (physical (AllocEntry.top d)).toNat + 32 ≤ initRoPA.toNat :=
  Nat.le_trans h.endAt (by decide +kernel)

theorem Point.ready (h : Point b s root d i l) (p : Plan b) {x : PAddr}
    (call : Enter.Post s u root (AllocEntry.top d) i x) : AllocEntry.Ready b u root d i x l := by
  apply AllocEntry.ready call.args call.live.space h.room h.slot
  apply call.writes.keep h.level
  apply Or.inl
  rw [show (Slot.pa b root 0 + 3).toNat = (Slot.pa b root 0).toNat + 3 from
    Slot.fieldNat (i := 3) (h.slot.paAligned p 0 (by decide)) (by decide)]
  exact Nat.le_trans h.endAt (Nat.le_trans (by decide +kernel)
    (Nat.le_trans (h.slot.afterDataAt p 0 (by decide)) (Nat.le_add_right _ _)))

theorem Requested.levelWord (h : Requested b s t root d i f l) (p : Plan b) :
    Word t.mem (Slot.pa b root 0 + 3) 1 l := by
  obtain ⟨_,_,input,out⟩ := h.trace
  exact out.levelWord p input

theorem Requested.ro (h : Requested b s t root d i f l) (pt : Point b s root d i l)
    (ro : ReadOnly img s.mem) : ReadOnly img t.mem := by
  obtain ⟨_,enter,input,out⟩ := h.trace
  exact out.ro input.room (Next.keepReadOnly enter.writes ro pt.below)

end M0.Runtime.Kspace.Table.Loop
