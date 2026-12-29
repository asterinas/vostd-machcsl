import M0.Runtime.FrameAllocator.Iterator.Link
import M0.Runtime.FrameAllocator.Submit.Code

/-! After any successful table search, subtract both consumed
ranges. A fully covered row can return directly to the table scan. -/
namespace M0.Runtime.FrameAllocator.Submit
open MachCSL M0.Early M0.Regions.Normalize Metadata Metadata.Borrow Allocation Pools

set_option maxHeartbeats 1100000
set_option maxRecDepth 65536

variable {rs : List Region} {a : Arena} {low high : PAddr}
    {s t : State} {j i : Nat}

theorem handle (input : Inputs rs a low high s.mem)
    (search : Route Find.sites Find.entry s Find.hit t) (found : Find.Post rs j s t)
    (selected : Find.findFrom rs j = some i) (lt : i < rs.length) :
    let p := cut (source rs[i]) (lower a low)
    let d := upper a high
    let x := Iterator.seek p d none
    ∃ u, Route sites entry s (Iterator.dest x) u ∧ Iterator.Post rs.length i p d x s u := by
  obtain ⟨v,first,split⟩ := Low.run (Low.ready input found selected lt)
  have old := Iterator.noChange found.mem
  have retained := old.inputs input
  obtain ⟨u,rest,done⟩ := Iterator.run (Iterator.ready retained split)
  exact ⟨u,(search.append first).append rest,done.prepend
    (old.trans (.scratch split.scratch)) (split.gp.trans found.gp)⟩

end M0.Runtime.FrameAllocator.Submit
