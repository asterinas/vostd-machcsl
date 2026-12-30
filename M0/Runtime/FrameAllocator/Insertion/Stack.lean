import M0.Runtime.FrameAllocator.Insertion.PoolSet
import M0.Runtime.FrameAllocator.Resolve.Link
import M0.Runtime.Metadata.Callee.Pop
import M0.Runtime.Metadata.Borrow.Segment.Subword

/-! Both specializations of BuddySet::insert_chunk save the same
registers in a 192-byte frame. The allocation head can be fresh
or released by an earlier allocation, so its old order is arbitrary. -/
namespace M0.Runtime.FrameAllocator.Insertion
open MachCSL M0.Early Allocation Metadata Metadata.Borrow
open Report (Word)

def frame (top : PAddr) := top + (-192)
def dst (sp : PAddr) := sp + 16
def first (sp : PAddr) := physical (sp+88)

structure Stack (sp : PAddr) : Prop where
  layout : Callee.Frame.Layout 192 sp
  tag : legal (dst sp) 1 imageBank = true
  err : legal (dst sp+1) 1 imageBank = true
  value : legal (dst sp+8) 8 imageBank = true
  mask : legal (dst sp) 8 imageBank = true
  covered : [dst sp,dst sp+1,dst sp+8].all (fun v =>
    (Span.mk initStackPA initStackSize (fun _ => 0)).covers (physical v) 8) = true
  second : (physical (dst sp+1)).toNat = (physical (dst sp)).toNat + 1
  last : (physical (dst sp+8)).toNat = (physical (dst sp)).toNat + 8
  start : (first sp).toNat = (physical (dst sp)).toNat + 72
  below : (first sp).toNat + 104 ≤ initRoPA.toNat
  above : initStackPA.toNat ≤ (physical (dst sp)).toNat

structure Released (b : BootConfig) (m : Memory) (a : PAddr) : Prop where
  unused : Word m (Slot.pa b a 5) 8 (-1)
  unlinked : Word m (Slot.pa b a 7) 8 0
  has (j : Nat) (ok : j ∈ [0,1,2,6] := by decide) : Has m (Slot.pa b a j) 8

variable {b : BootConfig} {m n : Memory} {sp a : PAddr}

theorem Released.ofCell (cell : Slot.Cell b m a) : Released b m a := by
  refine ⟨cell.unused,cell.side.zero 7,?_⟩
  intro j ok
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ok
  rcases ok with rfl|rfl|rfl|rfl
  · exact cell.side.has 0
  · exact cell.side.has 1
  · exact cell.side.has 2
  exact cell.vtable

theorem Released.ofHead {i : Nat} {id p q : PAddr} (node : Lists.Node b m i id a p q)
    (shape : Shape m n) (unused : Word n (Slot.pa b a 5) 8 (-1))
    (tag : Word n (Slot.pa b a 7) 8 0) : Released b n a := by
  refine ⟨unused,tag,?_⟩
  intro j ok
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ok
  rcases ok with rfl|rfl|rfl|rfl
  · exact shape.has ⟨_,node.first⟩
  · exact shape.has ⟨_,node.second⟩
  · exact shape.has ⟨_,node.order⟩
  exact shape.has ⟨_,node.vtable⟩

theorem Released.keep (h : Released b m a) (shape : Shape m n)
    (copy : Lists.Copy b m n a) : Released b n a :=
  ⟨copy h.unused (by decide),copy h.unlinked (by decide),fun j ok => shape.has (h.has j ok)⟩

namespace Stack
variable (l : Stack sp)
include l

theorem scratch : (physical (dst sp)).toNat + 16 ≤ initRoPA.toNat := by
  have bound := l.below
  have start := l.start
  omega

theorem place (space : Walk.StackSpace m) (v : PAddr)
    (inside : v ∈ [dst sp,dst sp+1,dst sp+8] := by simp) :
    Has m (physical v) 8 :=
  space (List.all_eq_true.mp l.covered v inside)

theorem output (space : Walk.StackSpace m) : Resolve.Output (dst sp) m :=
  ⟨l.tag,l.err,l.value,Segment.narrow (l.place space (dst sp)) (by decide),
    Segment.narrow (l.place space (dst sp+1)) (by decide),l.place space (dst sp+8),
    l.second,l.last⟩

theorem bounds {c} (inside : c ∈ Callee.Frame.slots 192) :
    (first sp).toNat ≤ (physical (sp+c.2.signExtend 64)).toNat ∧
    (physical (sp+c.2.signExtend 64)).toNat + 8 ≤ (first sp).toNat + 104 :=
  of_decide_eq_true (List.all_eq_true.mp l.layout.bounds _ (List.mem_map_of_mem inside))

theorem separated : (Callee.Frame.slots 192).all (fun c =>
    decide (apart (physical (dst sp)) 16 (physical (sp+c.2.signExtend 64)) 8)) = true := by
  refine List.all_eq_true.mpr ?_
  intro c inside
  have bound := l.bounds inside
  have lo := l.start
  exact decide_eq_true (.inl (by omega))

end Stack
end M0.Runtime.FrameAllocator.Insertion
