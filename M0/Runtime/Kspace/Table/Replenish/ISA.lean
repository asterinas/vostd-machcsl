import M0.Runtime.Kspace.Table.Replenish.Collect
import M0.Runtime.Kspace.Table.Loop.ISA

/-! The kernel mapping inputs are outside both free lists and their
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
    (cell : ISA s.mem word b.harts) : ISA t.mem word b.harts := by
  obtain ⟨_,enter,scan⟩ := h.post.trace
  rw [scan.mem]
  apply cell.move
  intro addr len value c old
  cases c
  case' field f => cases f
  all_goals
    exact enter.keep h.input.ready old (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem relockISA {cpus dir} (room : Cache.Refill.Room d)
    (got : Pool.Balance.Reacquire.Post s t (localBalance y d cpus) dir)
    (cell : ISA s.mem word cpus) : ISA t.mem word cpus := by
  obtain ⟨_,_,lock,guard,tag⟩ := got.writes
  have locked := show ISA _ word cpus from
    cell.move fun c old => lock.keep old (by
      cases c
      case' field f => cases f
      all_goals decide +kernel)
  have lower := room.low
  have upper := room.upper
  have stamp := room.tag.2.2
  have first := (Pool.Transfer.Slots.slot (d-192) (by have := room.align; omega)
    (by have := room.low; have := room.upper; omega)).2
  have low : (physical (Cache.Refill.poolSP d)).toNat + 8 ≤ initStackPA.toNat + initStackSize := by
    change (physical (Cache.Refill.poolSP d)).toNat = _ at first
    omega
  have last : (Cache.Refill.stamp d).toNat + 1 ≤ initStackPA.toNat + initStackSize := by omega
  exact ISA.stack (ISA.stack locked guard low) tag last

theorem Balanced.isa (out : Balanced img b s u root d old y)
    (cell : ISA s.mem word b.harts) : ISA u.mem word b.harts := by
  obtain ⟨t,v,r,q,h,branch⟩ := out
  have saved := h.isa cell
  by_cases hit : order y < 18
  · rw [ite_eq_left hit] at branch
    obtain ⟨⟨_,_,_,ready,done,call⟩,exit⟩ := branch
    have found : ISA v.mem word b.harts := by
      rw [call.mem]
      apply saved.move
      intro addr len value c old
      cases c
      case' field f => cases f
      all_goals exact LocalHit.fixed ready done old
    cases move : (localBalance y d b.harts).move with
    | none => rw [(exit.stay move).1.mem]; exact found
    | some dir => exact relockISA h.input.ready.room (exit.send dir move) found
  rw [ite_eq_right hit] at branch
  obtain ⟨fallback,exit⟩ := branch
  have memory := Locked.memory h fallback
  have found : ISA v.mem word b.harts := by
    apply saved.move
    intro addr len value c old
    cases c
    case' field f => cases f
    all_goals exact memory.keep old (by unfold Pool.Transfer.Global.Shared; decide +kernel)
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
    apply found.move
    intro addr len value c old
    cases c
    case' field f => cases f
    all_goals exact drop.keep old

theorem Response.isa (out : Response img b s u root d old y)
    (cell : ISA s.mem word b.harts) : ISA u.mem word b.harts := by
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
    apply before.move
    intro addr len value c old
    cases c
    case' field f => cases f
    all_goals
      exact resume.fixed old (by decide +kernel)
        (by unfold Cache.Complete.Outside; decide +kernel)

end M0.Runtime.Kspace.Table.Replenish
