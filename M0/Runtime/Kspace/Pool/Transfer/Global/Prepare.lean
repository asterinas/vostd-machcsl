import M0.Runtime.Kspace.Pool.Transfer.Global.Stack
import M0.Runtime.Kspace.Pool.Transfer.Global.Model

/-! Preserve all descriptors owned by another pool across removal,
splitting and drop. A new half initially had a zero tag. Thus it
cannot be an existing member of any other pool. -/
namespace M0.Runtime.Kspace.Pool.Transfer.Global
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model)
open GlobalSearch (selected)
open Serve (block current granted)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

structure Popped (b : BootConfig) (m : Model) (d req k : Nat) (a : PAddr) (s u v : State) :
    Prop extends Success.Detached b m req k a u v (ptr d) where
  scan : Selected s u d req k
  dispatch : Finish.Dispatch u.mem
  protect : Success.PreservesOutside b m s.mem v.mem

structure Prepared (b : BootConfig) (m : Model) (d req k : Nat) (a : PAddr)
    (s u t : State) (split : Bool) : Prop
    extends Success.Prepared b m req k a u t split (ptr d) where
  scan : Selected s u d req k
  protect : Success.PreservesOutside b m s.mem t.mem

variable {b : BootConfig} {m : Model} {s u v t : State} {d req k : Nat} {a : PAddr}
    {xs : List PAddr}

theorem Ready.remove (h : Ready b m d req s) (p : Plan b)
    (hit : granted m req) (scan : Selected s u d req (selected m req))
    (head : m.heads (selected m req) = block m req :: xs) :
    Remove.Ready b u req (selected m req) (block m req) xs (m.tag (selected m req)) := by
  refine ⟨scan.order,scan.selected hit,scan.set,(GlobalSearch.selected_spec m h.small).lower,hit,?_⟩
  exact head ▸ (stackBuckets p h.lists scan.writes).bucket _ hit

theorem Ready.popped (h : Ready b m d req s) (p : Plan b)
    (hit : granted m req) (scan : Selected s u d req (selected m req))
    (head : m.heads (selected m req) = block m req :: xs)
    (post : Remove.Post b u v req (selected m req) (block m req) xs (m.tag (selected m req))) :
    Popped b m d req (selected m req) (block m req) s u v := by
  have remove := h.remove p hit scan head
  have dispatch : Finish.Dispatch u.mem :=
    ⟨early scan.writes h.dispatch.destructor,early scan.writes h.dispatch.callback⟩
  have track : Track.Published (Track.region b) u.mem :=
    ⟨early scan.writes h.pub.beginAt,early scan.writes h.pub.endAt⟩
  refine ⟨.ofRemove p (stackBuckets p h.lists scan.writes) head remove post scan.sp h.layout
      (stackInterior p (h.interior hit) scan.writes) track (scan.effect.space h.space)
      (fun _ lo hi => GlobalSearch.skipped_of_buckets h.lists.bucket h.small lo hi)
      (h.room hit),scan,dispatch,?_⟩
  intro z q len x frame out word lo hi
  exact Success.detachOutside p remove.generic head post.generic frame out
    (early scan.writes word (Nat.le_trans (by decide +kernel)
      (Nat.le_trans (frame.afterDataAt p 0 (by decide)) lo))) lo hi

theorem Popped.direct (d₀ : Popped b m d req req a s u v) :
    Prepared b m d req req a s u v false :=
  ⟨.direct d₀.toDetached d₀.dispatch,d₀.scan,d₀.protect⟩

theorem Popped.afterSplit (d₀ : Popped b m d req k a s u v) (p : Plan b)
    (lt : req < k) (post : Split.Post b v t a (ptr d) req k (Stock.pop m k))
    : Prepared b m d req k a s u t true :=
  ⟨.afterSplit p d₀.toDetached lt d₀.dispatch post,d₀.scan,
    Success.divideOutside p Detach.globalTable d₀.small d₀.member d₀.interior
      d₀.protect post.atGlobal⟩

theorem Prepared.keep {split} (d₀ : Prepared b m d req k a s u t split) (p : Plan b) :
    Success.Preserves b m (Success.result m req k a) s.mem t.mem := by
  intro y frame out other j x word idx
  have earlier : Lists.Copy b s.mem u.mem y := Lists.Copy.via p frame d₀.scan.writes
  refine d₀.copy frame out ?_ (earlier word idx) idx
  rcases other with ⟨tag,nz,old⟩ | later
  · exact .inl ⟨tag,nz,earlier old (by decide)⟩
  exact .inr later

end M0.Runtime.Kspace.Pool.Transfer.Global
