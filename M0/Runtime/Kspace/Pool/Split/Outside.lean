import M0.Runtime.Kspace.Pool.Split.Proof
import M0.Runtime.Kspace.Pool.Divide.Outside

/-! Splitting preserves every unrelated descriptor, including nodes
belonging to another pool. The single-pool invariant that nonmembers
are unlinked follows by restricting this fact to zero tags. -/
namespace M0.Runtime.Kspace.Pool.Split
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

variable {b : BootConfig} {m : Model} {a sp y : PAddr} {req i k : Nat} {s t : State}

namespace Post
variable (post : Post b s t a sp req k m) (p : Plan b)
    (h : Ready b s a sp req k m)
include post p h

theorem copy (frame : Slot.Frame b y) (diff : a ≠ y)
    (away : ∀ i, req ≤ i → i < k → right a i ≠ y) : Lists.Copy b s.mem t.mem y :=
  post.atGlobal.copy p h.atGlobal frame diff away

theorem outside (frame : Slot.Frame b y) (clear : Word s.mem (Slot.pa b y 7) 8 0)
    (out : ∀ i, i < 32 → y ∉ (distribute a req k m).heads i) :
    Word t.mem (Slot.pa b y 7) 8 0 :=
  post.atGlobal.outside p h.atGlobal frame clear out

theorem single (old : Stock.Stored b s.mem m) :
    Stock.Stored b t.mem (distribute a req k m) :=
  ⟨post.stored,fun frame out => post.outside p h frame
    (old.outside frame (fun i hi hit => out i hi (retained _ _ _ hit))) out⟩

end Post
end M0.Runtime.Kspace.Pool.Split
