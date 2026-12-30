import M0.Runtime.Kspace.Pool.Remove.Spec

/-! The global table supplies the bucket chosen by the count scan. -/
namespace M0.Runtime.Kspace.Pool.Remove
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open PadIntegral (Read move branch)
open Lists (front)

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

variable {b : BootConfig} {s : State} {req k : Nat} {a id : PAddr} {xs : List PAddr}

theorem fromStored {m : Lists.Model} (stored : Lists.Stored b s.mem m)
    (requested : s.regs.get 9 = BitVec.ofNat 64 req)
    (selected : s.regs.get 18 = BitVec.ofNat 64 k)
    (set : s.regs.get 10 = Buddy.set) (le : req ≤ k) (small : k < 32)
    (head : m.heads k = a :: xs) : Ready b s req k a xs (m.tag k) :=
  ⟨requested,selected,set,le,small,head ▸ stored.bucket k small⟩

end M0.Runtime.Kspace.Pool.Remove
