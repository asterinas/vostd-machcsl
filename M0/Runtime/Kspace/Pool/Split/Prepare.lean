import M0.Runtime.Kspace.Pool.Split.Spec
import M0.Runtime.Metadata.Borrow.Segment.Subword

/-! The saved pool pointer and get_slot output occupy adjacent,
disjoint parts of the caller's scratch area. -/
namespace M0.Runtime.Kspace.Pool.Split
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

variable {b : BootConfig} {s t : State} {m n : Memory} {a sp : PAddr}
    {req k : Nat} {model : Model}

theorem Layout.place (l : Layout sp) (space : Walk.StackSpace m)
    (v : PAddr) (inside : v ∈ [sp+8,dst sp,dst sp+1,dst sp+8] := by simp) :
    Has m (physical v) 8 :=
  space (List.all_eq_true.mp l.covered v inside)

theorem Layout.output (l : Layout sp) (space : Walk.StackSpace m) :
    Resolve.Output (dst sp) m :=
  ⟨l.tag,l.err,l.value,Segment.narrow (l.place space (dst sp)) (by decide),
    Segment.narrow (l.place space (dst sp+1)) (by decide),l.place space (dst sp+8),
    l.second,l.last⟩

theorem Layout.above (l : Layout sp) :
    (physical (dst sp)).toNat + 16 ≤ initRoPA.toNat := by
  rw [l.start]; exact l.below

theorem copyOwned (copy : Lists.Copy b m n a) (old : Enlist.Owned b m a k) :
    Enlist.Owned b n a k :=
  ⟨copy old.first (by decide),copy old.second (by decide),copy old.order (by decide),
    copy old.tag (by decide),copy old.ref (by decide),copy old.vtable (by decide)⟩

theorem predecessor (i : Nat) : BitVec.ofNat 64 (i+1) + (-1) = BitVec.ofNat 64 i := by
  rw [BitVec.ofNat_add,BitVec.add_assoc]
  exact BitVec.add_zero _

end M0.Runtime.Kspace.Pool.Split
