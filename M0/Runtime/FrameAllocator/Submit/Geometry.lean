import M0.Runtime.FrameAllocator.Submit.Spec
import M0.Runtime.FrameAllocator.Find.Link

/-! The first published usable row is exactly the RAM below the
kernel. Even if an allocator pool is empty or exhausted, neither
of the two consumed prefixes intersects that row. -/
namespace M0.Runtime.FrameAllocator.Submit
open MachCSL M0.Early M0.Regions.Normalize Metadata Metadata.Borrow Allocation Pools
open Scan (Interval)
open FrameMeta (endpoints)

set_option maxHeartbeats 120000
set_option maxRecDepth 65536

variable {b : BootConfig} {c : Cursors} {r : FreeRAM}

private theorem skip {rs : List Region} (i : Nat) (lt : i < rs.length) (h : rs[i].tag ≠ 8) :
    Find.findFrom rs i = Find.findFrom rs (i+1) := by
  rw [Find.findFrom, dite_eq_left lt, ite_eq_right h]

private theorem hit {rs : List Region} (i : Nat) (lt : i < rs.length) (h : rs[i].tag = 8) :
    Find.findFrom rs i = some i := by
  rw [Find.findFrom, dite_eq_left lt, ite_eq_left h]

theorem location (b : BootConfig) : Find.findFrom (layoutFor b).regions 0 = some 1 :=
  have h : 0 < (layoutFor b).regions.length := Nat.succ_pos 5
  have h' : 1 < (layoutFor b).regions.length := (by decide : 1 < 6)
  (skip 0 h (by decide : 1#8 ≠ 8#8)).trans (hit 1 h' rfl)

theorem source_eq (p : Plan b) :
    source ((layoutFor b).regions[1]'(show 1 < 6 by decide)) = initial b := by
  have lo := Nat.le_of_lt p.layout.before
  change (⟨b.base,b.base + BitVec.ofNat 64 ((layoutFor b).kernelStart -
      (layoutFor b).ram.base)⟩ : Interval) = initial b
  unfold initial
  congr 1
  change BitVec.ofNat 64 (layoutFor b).ram.base + _ = _
  rw [← BitVec.ofNat_add,Nat.add_sub_of_le lo]
  rfl

theorem ordered (p : Plan b) : b.base < KA.linked.physBase := by
  rw [BitVec.lt_def,(endpoints p.valid).1]
  exact p.layout.before

theorem positive (p : Plan b) : (initial b).nonempty = true := decide_eq_true (ordered p)

theorem intact {x d : Interval} (before : d.nonempty = true → x.hi < d.lo) :
    (cut x d).left = x := by
  unfold cut
  split
  · rename_i used
    simp only [Interval.before,ite_eq_left (show x.hi.ult d.lo = true from decide_eq_true (before used))]
  rfl

theorem left (p : Plan b) (c : Cursors) : (outer b c).left = initial b := by
  apply intact
  intro _
  change KA.linked.physBase < Allocation.table b
  rw [BitVec.lt_def,p.base]
  exact p.layout.kernel

private theorem choose {a : Pair} {d x : Interval}
    (h : a.left = x) (earlier : d.nonempty = true → x.hi < d.lo)
    (pos : x.nonempty = true) :
    Iterator.piece a d firstItem = x ∧ Iterator.seek a d none = some firstItem := by
  have ok : (a.get .left).nonempty = true := by rw [Pair.get,h,pos]
  have exactLeft : (Iterator.nested a d .left).left = x := by
    rw [Iterator.nested,Pair.get,h,intact earlier]
  have found : (Iterator.nested a d .left).select = some .left := by
    rw [Pair.select,exactLeft,ite_eq_left pos]
  exact ⟨exactLeft,by rw [Iterator.seek,Iterator.row,ite_eq_left ok,found]; rfl⟩

theorem chosen (p : Plan b) (supply : Captured.Supply b c r) :
    Iterator.piece (outer b c) (inner b c) firstItem = initial b ∧
    Iterator.seek (outer b c) (inner b c) none = some firstItem := by
  apply choose (left p c) _ (positive p)
  intro used
  have low := (Scan.highActive p supply used).1
  rw [BitVec.lt_def]
  exact Nat.lt_of_lt_of_le (by decide +kernel : KA.linked.physBase.toNat < 2^32) low

end M0.Runtime.FrameAllocator.Submit
