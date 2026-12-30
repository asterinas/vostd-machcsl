import M0.Runtime.FrameAllocator.Drain.Result

/-! The first charge executes before the drain trace starts. Every
later charge executes between two completed jobs. The local free-byte
counter includes all submitted bytes exactly once, independently of
the order in which the allocator splits their intervals. -/
namespace M0.Runtime.FrameAllocator
open MachCSL M0.Early Allocation Metadata Metadata.Borrow Pools M0.Regions.Normalize
open Report (Word)
open Schedule (Job)
open Advance (value schedule)

set_option maxRecDepth 65536
set_option maxHeartbeats 1300000

variable {img : Image} {q s t : State} {old lo hi : PAddr} {fresh : Bool}
    {b : BootConfig} {c : Cursors} {r : RegMap} {g : Lists.Model} {ram : FreeRAM}
    {x : Job} {xs : List Job}

theorem Account.Post.credit (charge : Account.Post img q s t lo hi fresh)
    (word : Word s.mem Feed.counter 8 old) :
    Word t.mem Feed.counter 8 (old + (hi-lo)) := by
  obtain ⟨z,prior,nextWord⟩ := charge.counted
  have same : z = old := congrArg Prod.fst (Option.some.inj (prior.symm.trans word))
  rw [same,BitVec.add_comm] at nextWord
  exact nextWord

theorem Account.Post.creditFromEntry (charge : Account.Post img q s t lo hi fresh)
    (word : Word q.mem Feed.counter 8 old) :
    Word t.mem Feed.counter 8 (old + (hi-lo)) := by
  obtain ⟨_,_,_,_,_,_,_,_,feed,log,_⟩ := charge.trace
  exact charge.credit (log.footprint.keep (feed.keep word
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))

namespace Drain

theorem Trace.counter (run : Trace b img c r x xs g s t)
    (word : Word s.mem Feed.counter 8 (old + Step.bytes b c x)) :
    Word t.mem Feed.counter 8 (old + BitVec.ofNat 64 (size b c (x::xs))) := by
  induction run generalizing old with
  | last step =>
    simp only [size,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
      BitVec.ofNat_toNat]
    exact step.keep word
  | @more x y ys g s t u v a step charge tail ih =>
    have charged := charge.creditFromEntry (step.keep word)
    have done := ih (old := old + Step.bytes b c x) charged
    rw [BitVec.add_assoc] at done
    simpa only [size,List.map_cons,List.sum_cons,BitVec.ofNat_add,BitVec.ofNat_toNat,
      BitVec.setWidth_eq] using done

theorem counter (plan : Plan b) (supply : Captured.Supply b c ram)
    (run : Complete b img c r s t)
    (word : Word s.mem Feed.counter 8 (old + (KA.linked.physBase - b.base))) :
    Word t.mem Feed.counter 8 (old + BitVec.ofNat 64 (availableBytes b c)) := by
  have first : Step.bytes b c (Advance.first b) = KA.linked.physBase - b.base := by
    rw [Step.bytes,value,Advance.firstValue plan supply]
    rfl
  rw [← first] at word
  have done := run.counter (old := old) word
  rw [schedule_eq plan supply] at done
  exact done

end Drain
end M0.Runtime.FrameAllocator
