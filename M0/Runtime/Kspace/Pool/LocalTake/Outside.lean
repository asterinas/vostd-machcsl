import M0.Runtime.Kspace.Pool.LocalTake.Effects

/-! Specialize descriptor protection for the per-CPU pool. -/
namespace M0.Runtime.Kspace.Pool.LocalTake.Ready
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model Block)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2300000

variable {b : BootConfig} {s t u : State} {a y z q base : PAddr} {d req k len : Nat}
    {xs : List PAddr} {r : RegMap} {g l : Model} {split : Bool}

variable (h : Ready b s r d req k a xs base g l)
include h

theorem detachOutside (p : Plan b) (post : Detach.Post b s u req k a xs (l.tag k) base) :
    PreservesOutside b l s.mem u.mem :=
  Success.detachOutside p h.detach h.head post

theorem divideOutside (p : Plan b) (post : Detach.Post b s u req k a xs (l.tag k) base)
    (step : Divide.Post b u t a (Stack.addr d) req k (Stock.pop l k) base 18) :
    PreservesOutside b l s.mem t.mem :=
  Success.divideOutside p h.detach.table h.detach.small (h.head.symm ▸ List.mem_cons_self)
    (post.interior p h.detach h.held h.head h.interior) (h.detachOutside p post) step

theorem finishOutside {total} (p : Plan b) (before : PreservesOutside b l s.mem u.mem)
    (post : Finish.Post b u t req a (Stack.addr d) total base 18) :
    PreservesOutside b l s.mem t.mem :=
  Success.finishOutside p h.detach.table h.detach.bound (l := l)
    (h.head.symm ▸ List.mem_cons_self) h.interior.frame h.drop before post

end M0.Runtime.Kspace.Pool.LocalTake.Ready
