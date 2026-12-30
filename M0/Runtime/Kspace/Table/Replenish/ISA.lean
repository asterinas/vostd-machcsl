import M0.Runtime.Kspace.Table.Replenish.Collect
import M0.Runtime.Kspace.Table.Loop.ISA

/-! The ISA extension cells are outside both free lists and their
lock. A transfer request keeps the same mask as the return path. -/
namespace M0.Runtime.Kspace.Table.Replenish
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open DirectMap.PTE.Encode (ISA)
open Pool.Transfer.Pools (View)

set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

variable {img : Image} {b : BootConfig} {s t u : State}
    {root old word : PAddr} {d : Nat} {y : View}

theorem Prior.isa {r q} (h : Prior img b s t root d old y r q)
    (cell : ISA s.mem word) : ISA t.mem word := by
  obtain ⟨_,enter,scan⟩ := h.post.trace
  rw [scan.mem]
  exact ⟨enter.keep h.input.ready cell.armed (by decide +kernel) (by decide +kernel)
    (by decide +kernel),enter.keep h.input.ready cell.mask (by decide +kernel)
    (by decide +kernel) (by decide +kernel)⟩

private theorem relockISA {cpus dir} (room : Cache.Refill.Room d)
    (got : Pool.Balance.Reacquire.Post s t (localBalance y d cpus) dir)
    (cell : ISA s.mem word) : ISA t.mem word := by
  obtain ⟨_,_,lock,guard,tag⟩ := got.writes
  have locked := show ISA _ word from
    ⟨lock.keep cell.armed (by decide +kernel),lock.keep cell.mask (by decide +kernel)⟩
  obtain ⟨lo,mid,hi⟩ := room.bound
  have first := (Pool.Transfer.Slots.slot (d-192) (by have := room.align; omega)
    (by have := room.low; have := room.upper; omega)).2
  have low : (physical (Cache.Refill.poolSP d)).toNat + 8 ≤ initRoPA.toNat := by
    have := room.tag.2.2
    change (physical (Cache.Refill.poolSP d)).toNat = _ at first
    omega
  have last : (Cache.Refill.stamp d).toNat + 1 ≤ initRoPA.toNat := by omega
  exact ISA.stack (ISA.stack locked guard low) tag last

theorem Balanced.isa (out : Balanced img b s u root d old y)
    (cell : ISA s.mem word) : ISA u.mem word := by
  obtain ⟨t,v,r,q,h,branch⟩ := out
  have saved := h.isa cell
  by_cases hit : order y < 18
  · rw [ite_eq_left hit] at branch
    obtain ⟨⟨_,_,_,ready,done,call⟩,exit⟩ := branch
    have found : ISA v.mem word := by
      rw [call.mem]
      exact ⟨LocalHit.fixed ready done saved.armed,LocalHit.fixed ready done saved.mask⟩
    cases move : (localBalance y d b.harts).move with
    | none => rw [(exit.stay move).1.mem]; exact found
    | some dir => exact relockISA h.input.ready.room (exit.send dir move) found
  rw [ite_eq_right hit] at branch
  obtain ⟨fallback,exit⟩ := branch
  have memory := Locked.memory h fallback
  have found : ISA v.mem word :=
    ⟨memory.keep saved.armed (by unfold Pool.Transfer.Global.Shared; decide +kernel),
     memory.keep saved.mask (by unfold Pool.Transfer.Global.Shared; decide +kernel)⟩
  cases move : (globalBalance y d b.harts).move with
  | some dir =>
    rw [Locked.Outcome,move] at exit
    change Locked.Balanced v u y d b.harts at exit
    rw [exit.mem]
    exact found
  | none =>
    rw [Locked.Outcome,move] at exit
    obtain ⟨_,step,drop,_⟩ := exit
    rw [← step.mem] at found
    exact ⟨drop.keep found.armed,drop.keep found.mask⟩

theorem Response.isa (out : Response img b s u root d old y)
    (cell : ISA s.mem word) : ISA u.mem word := by
  obtain ⟨v,prior,resume⟩ := out
  have before := prior.isa cell
  cases move : (balance y d b.harts).move with
  | some dir =>
    rw [move] at resume
    change u = v at resume
    exact resume.symm ▸ before
  | none =>
    rw [move] at resume
    dsimp only [Option.elim] at resume
    exact ⟨resume.fixed before.armed (by decide +kernel) (by unfold Cache.Complete.Outside; decide +kernel),
      resume.fixed before.mask (by decide +kernel) (by unfold Cache.Complete.Outside; decide +kernel)⟩

end M0.Runtime.Kspace.Table.Replenish
