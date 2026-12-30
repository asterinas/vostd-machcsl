import M0.Runtime.Kspace.Cache.Refill.Resume.Spec
import M0.Runtime.Kspace.Cache.Batch.Link

namespace M0.Runtime.Kspace.Cache.Refill.Resume
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

variable {s u v t : State} {r : RegMap} {d : Nat} {old a : PAddr} {hit : Bool}
    (h : Ready s u r d old a hit)
include h

theorem Ready.poolReady : Pool.Return.Ready r u KA.localPool := by
  refine ⟨by rw [h.sp,h.caller.sp,h.room.poolStep],h.pool,⟨by decide +kernel,h.saved.held⟩,?_,?_⟩
  · rw [h.sp]
    exact h.saved.saved
  intro i hi
  rw [h.sp]
  have upper : (Request.first d).toNat ≤ initRoPA.toNat := by have := h.room.below; omega
  exact .inr (Nat.le_trans (h.room.boundsPool hi).2
    (Nat.le_trans h.room.bound.2.1 (Nat.le_trans upper (by decide +kernel))))

theorem Ready.complete (step : Pool.Return.Post r u v KA.localPool) :
    Complete.Ready s.regs v (v.regs.get 11) old hit := by
  have sp := (step.regs 2 (by decide)).trans h.caller.sp
  have batch := Batch.ready ((step.regs 18 (by decide)).trans h.caller.cache)
    ((step.regs 19 (by decide)).trans h.caller.page) (step.tag.trans h.tag)
    (step.writes.keep h.saved.cache (by decide +kernel))
    (step.writes.keep h.empty (by decide +kernel))
    (fun yes i => step.writes.has (h.slots yes i))
  refine ⟨batch,step.gp.trans h.gp,(step.regs 8 (by decide)).trans h.caller.size,
    (step.regs 9 (by decide)).trans h.caller.sie,?_,?_,?_,
    step.writes.keep h.current (by decide +kernel),step.writes.keep h.count (by decide +kernel)⟩
  · rw [sp,h.stack]
    exact (Stack.plus (d-48) 48).trans (congrArg Stack.addr (Nat.sub_add_cancel h.room.lower))
  · rw [sp]
    intro i hi
    have below := Nat.le_trans (h.room.boundsFrame hi).2 h.room.below
    exact ⟨(h.saved.frame i hi).1,step.writes.keep (h.saved.frame i hi).2
      (.inr (Nat.le_trans below (by decide +kernel)))⟩
  rw [sp]
  intro i hi
  have below := Nat.le_trans (h.room.boundsFrame hi).2 h.room.below
  exact ⟨.inr (Nat.le_trans below (by decide +kernel)),.inr (Nat.le_trans below (by decide +kernel))⟩

theorem Ready.finish (step : Pool.Return.Post r u v KA.localPool)
    (done : Complete.Post s.regs v t (v.regs.get 11) old hit) :
    Post s u t old a hit := by
  refine ⟨done.tag,fun yes => done.payload.trans (step.addr.trans (h.payload yes)),
    done.gp.trans (step.gp.trans h.gp),?_,step.writes.toShape.trans done.shape,
    fun word away outside => done.keep (step.writes.keep word away) outside,
    done.keep step.released (by unfold Complete.Outside; decide +kernel),
    done.borrow,done.size,done.count,?_,r,v,step,done⟩
  · intro i hi
    rcases List.mem_append.mp (show i ∈ [1,2,8,9,18,19] ++ [20,21,22,23,24,25,26,27] from hi)
      with lo|up
    · exact done.restored i lo
    refine (done.other i up).trans (Eq.trans ?_ (h.caller.upper i up))
    rcases List.mem_append.mp (show i ∈ [20,21,22] ++ [23,24,25,26,27] from up) with saved|other
    · exact step.regs i (List.mem_append_right [1,2,8,9,18,19] saved)
    exact (step.keeps i (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at other
      rcases other with e|e|e|e|e <;> subst i <;> decide)).trans (h.upper i other)
  intro yes i
  have slots := done.slots yes i
  rwa [step.addr,h.payload yes] at slots

end M0.Runtime.Kspace.Cache.Refill.Resume
