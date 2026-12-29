import M0.Runtime.FrameAllocator.Lists.Spec
import M0.Runtime.FrameAllocator.Lists.Probe
import M0.Runtime.FrameAllocator.Lists.More

/-! The same list invariant supplies both paths. An ID is allocated
only for a vacant bucket. Otherwise a different neighbour suffices. -/
namespace M0.Runtime.FrameAllocator.Lists
open MachCSL M0.Early Allocation Metadata Metadata.Borrow
open Report (Word)
open PushFront (field totalPA)

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

variable {b : BootConfig} {s t : State} {k : Nat} {lo prev : PAddr}
    {xs : List PAddr} {model : Model}

theorem Post.published (h : Post b s t lo k model)
    (pub : Track.Published (Track.region b) s.mem) : Track.Published (Track.region b) t.mem :=
  ⟨h.returned.keep pub.beginAt,h.returned.keep pub.endAt⟩

namespace Ready
variable (h : Ready b s lo k model)
include h

theorem vacant (empty : model.heads k = []) :
    PushChunk.Ready b s lo k model.source model.amount := by
  have safe := h.lists.issued.source.2
  exact ⟨h.insert,h.published,h.frame,h.cell,h.lists.fresh _ _,h.lists.vacant h.insert.small empty,
    h.lists.source,h.lists.issued.nonzero,by omega⟩

theorem occupied (head : model.heads k = prev :: xs) :
    PushChunk.More.Ready b s lo k prev (model.tag k) (BitVec.ofNat 64 (xs.length+1))
      model.amount (back (prev :: xs)) := by
  have small := h.insert.small
  have member : prev ∈ model.heads k := head.symm ▸ List.mem_cons_self
  have used : model.heads k ≠ [] := fun eq => List.not_mem_nil (eq ▸ member)
  exact ⟨h.insert,h.published,h.frame,h.cell,h.lists.other small used h.miss,h.lists.frame small member,
    fun eq => h.lists.free h.cell k small (eq.symm ▸ member),h.lists.occupied small head,
    h.lists.tag small member⟩

theorem afterInsert (p : Plan b) (empty : model.heads k = [])
    (post : PushChunk.Post b s t lo k model.source model.amount) :
    Post b s t lo k model := by
  have small := h.insert.small
  exact ⟨post.returned p h.frame small,h.lists.insert p h.frame small h.insert.aligned
    (h.lists.free h.cell) empty post,fun {_} frame ne _ {_ _} w ok =>
      post.descriptor p h.frame small frame ne w ok⟩

theorem afterMore (p : Plan b) (head : model.heads k = prev :: xs)
    (post : PushChunk.More.Post b s t lo k prev (model.tag k) (BitVec.ofNat 64 (xs.length+1))
      model.amount (back (prev::xs))) : Post b s t lo k model := by
  have small := h.insert.small
  have prior := (h.occupied head).prior
  refine ⟨post.returned p h.frame small prior,h.lists.more p h.frame small h.insert.aligned
    (h.lists.free h.cell) head post,?_⟩
  intro a f ne clear j x old ok
  have diff : prev ≠ a := by
    intro eq
    subst a
    have mem : prev ∈ model.heads k := head.symm ▸ List.mem_cons_self
    have same := (h.lists.descriptor small mem).symm.trans clear
    exact h.lists.tag small mem (congrArg Prod.fst (Option.some.inj same))
  exact post.descriptor p h.frame small prior f ne diff old ok

end Ready
end M0.Runtime.FrameAllocator.Lists
