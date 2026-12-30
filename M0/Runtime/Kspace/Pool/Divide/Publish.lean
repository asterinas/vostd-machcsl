import M0.Runtime.Kspace.Pool.Divide.Assigned

/-! The split uses the same head, tail, links and count edits as
an initial insertion. Its byte total stays unchanged and the ID
counter can already be ahead of the inserted list ID. -/
namespace M0.Runtime.Kspace.Pool.Divide.Publish
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open PushFront (withTag links linksEdit)
open Insertion (field)
open Identity (assign Assigned identity successor)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1700000

def withTail (base : PAddr) (b : BootConfig) (x : PAddr) (i : Nat) (id : PAddr) (m : Memory) :=
  Attach.pushed base (withTag b x id m) x i

def finish (base : PAddr) (b : BootConfig) (m : Memory) (x : PAddr) (i : Nat) (id : PAddr) :=
  put (field base i 16) 8 1 (links b x (withTail base b x i id m))

structure Effect (base : PAddr) (b : BootConfig) (x : PAddr) (i : Nat) (m n : Memory) : Prop extends Shape m n where
  keep : ∀ {q len v}, Word m q len v → apart ListId.counter 8 q len →
    apart (Insertion.header base i) 32 q len → apart (Slot.pa b x 0) 64 q len → Word n q len v

variable {base : PAddr} {cap : Nat} {b : BootConfig} {m : Memory} {x old source id : PAddr} {i : Nat}

theorem publishEdit (l : Place b x i base cap) (m : Memory) (id : PAddr) :
    Writes (withTag b x id m) (withTail base b x i id m) (Insertion.header base i) 16 := by
  have a : (field base i 0).toNat = (Insertion.header base i).toNat := by
    rw [l.table.position i l.valid 0]; rfl
  have z : (field base i 8).toNat = (Insertion.header base i).toNat + 8 :=
    l.table.position i l.valid 8
  exact ((Writes.store _ (field base i 0) 8 (Unused.cursor x)).widen (by omega) (by omega)).trans
    ((Writes.store _ (field base i 8) 8 (Unused.cursor x)).widen (by omega) (by omega))

theorem effect (l : Place b x i base cap) (h : Assigned base b m x i old source) :
    Effect base b x i m (finish base b (assign base i old source m) x i (identity old source)) := by
  obtain ⟨_,counter,init⟩ := h.trace
  let u := assign base i old source m
  let tag := identity old source
  have stamp := Writes.store u (Slot.pa b x 7) 8 tag
  have publish := publishEdit l u tag
  have pointers := linksEdit l.descriptor (withTail base b x i tag u)
  have count := Writes.store (links b x (withTail base b x i tag u)) (field base i 16) 8 1
  refine ⟨counter.toShape.trans (init.toShape.trans (stamp.toShape.trans
    (publish.toShape.trans (pointers.toShape.trans count.toShape)))),?_⟩
  intro q len v w away list desc
  apply (count.widen (l.table.slot l.valid 16).1 (l.table.slot l.valid 16).2).keep _ list
  apply (pointers.widen (Nat.le_refl _) (by omega)).keep _ desc
  apply (publish.widen (Nat.le_refl _) (by omega)).keep _ list
  have pos := l.descriptor.position 7
  apply (stamp.widen (by omega) (by omega)).keep _ desc
  exact (init.widen (l.table.slot l.valid 24).1 (l.table.slot l.valid 24).2).keep (counter.keep w away) list

theorem countWord (l : Place b x i base cap) {v : PAddr}
    (count : Word m ListId.counter 8 v) :
    Word (finish base b m x i id) ListId.counter 8 v := by
  exact other ((linksEdit l.descriptor _).keep ((publishEdit l _ id).keep
    (other count (.inr (l.counter 7)) _) l.separate) (.inr (l.counter 0)))
    (l.table.counterField l.valid 16) _

theorem bucket (l : Place b x i base cap) (frame : Slot.Frame b x)
    (aligned : x.toNat % Buddy.chunkBytes i = 0)
    (empty : Identity.Header base m i id) (owned : Enlist.Owned b m x i) :
    Insertion.Bucket b (finish base b m x i id) base i id [x] := by
  have shape := (Shape.put m (Slot.pa b x 7) 8 id).trans (publishEdit l m id).toShape
  have stamp := Shape.put m (Slot.pa b x 7) 8 id
  have pointers := linksEdit l.descriptor (withTail base b x i id m)
  have front := Shape.put (withTag b x id m) (field base i 0) 8 (Unused.cursor x)
  have header {off v : PAddr} (ok : off ∈ [0,8,16,24]) (sep : apart 16 8 off 8)
      (word : Word (withTail base b x i id m) (field base i off) 8 v) :
      Word (finish base b m x i id) (field base i off) 8 v :=
    other (pointers.keep word (.inr (l.before off 0 ok))) (l.table.pair l.valid 16 off (by decide) ok sep) _
  have slotAt {j : Nat} {v : PAddr} (ok : j < 8)
      (word : Word (links b x (withTail base b x i id m)) (Slot.pa b x j) 8 v) :
      Word (finish base b m x i id) (Slot.pa b x j) 8 v :=
    other word (.inl (l.before 16 j (by decide) ok)) _
  have upper {j : Nat} {v : PAddr} (lo : 2 ≤ j) (hi : j < 8)
      (w : Word (withTag b x id m) (Slot.pa b x j) 8 v) :
      Word (finish base b m x i id) (Slot.pa b x j) 8 v := by
    have pos := l.descriptor.position j hi
    have low := l.upper
    have high := l.below
    exact slotAt hi (pointers.keep ((publishEdit l _ id).keep w (.inl (by omega))) (.inl (by omega)))
  refine ⟨header (by decide) (by decide) ?_,header (by decide) (by decide) ?_,
    same (pointers.has (shape.has ⟨_,empty.length⟩)) _,header (by decide) (by decide) ?_,by simp,
    ⟨⟨frame,aligned,slotAt (by decide) ?_,slotAt (by decide) ?_,
      upper (by decide) (by decide) (other owned.order (l.descriptor.cells 7 2) id),
      upper (by decide) (by decide) (other owned.ref (l.descriptor.cells 7 5) id),
      upper (by decide) (by decide) (other owned.vtable (l.descriptor.cells 7 6) id),
      upper (by decide) (by decide) (same ⟨_,owned.tag⟩ id)⟩,True.intro⟩⟩
  · exact other (same (stamp.has ⟨_,empty.head⟩) (Unused.cursor x)) (l.table.pair l.valid 8 0) _
  · exact same (front.has (stamp.has ⟨_,empty.tail⟩)) _
  · have pos : (field base i 24).toNat = (Insertion.header base i).toNat + 24 := l.table.position i l.valid 24
    exact (publishEdit l _ id).keep (other empty.label (.inr (l.before 24 7)) id) (.inl (by omega))
  · exact other (same (shape.has ⟨_,owned.first⟩) _) (l.descriptor.cells 1 0) 0
  exact same ((shape.has ⟨_,owned.second⟩).put _ _ _) _

end M0.Runtime.Kspace.Pool.Divide.Publish
