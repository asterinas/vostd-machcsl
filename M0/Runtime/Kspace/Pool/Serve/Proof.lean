import M0.Runtime.Kspace.Pool.Serve.Spec
import M0.Runtime.Kspace.Pool.Success.Boot
import M0.Runtime.Kspace.Pool.Success.Client
import M0.Runtime.Kspace.Pool.Success.Proof
import M0.Runtime.Kspace.Pool.Success.Inventory

/-! Build the success premises from the initial partition. Cover the
empty branch without an assumption about which free lists are populated. -/
namespace M0.Runtime.Kspace.Pool.Serve
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator Pools
open FrameAllocator.Lists (Model)
open GlobalSearch (selected)
open Drain (finalModel)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

variable {b : BootConfig} {c : Cursors} {pool : FreeRAM} {s t u : State} {r : RegMap}
    {req : Nat} {m : Model}

theorem ready (p : Plan b) (supply : Captured.Supply b c pool) (cov : Descriptor.covered b)
    (choice : Choose.Ready b (finalModel b c) req s r) (stack : r.get 2 = Pool.stack)
    (framed : Framed s.mem) (pub : Drain.Published b c s.mem 1)
    (track : Track.Published (Track.region b) s.mem) (dispatch : Finish.Dispatch s.mem)
    (pick : Choose.Post b (finalModel b c) req s r u) :
    Ready b (finalModel b c) req s r u := by
  refine ⟨choice,stack,pick,?_⟩
  intro hit
  cases pick with
  | hit small head detach =>
    rw [block,head,List.headD_cons]
    exact Success.ready p supply cov choice stack framed pub track dispatch small head detach
  | empty none =>
    unfold granted at hit
    omega

theorem current_amount : (current m req).amount = amount m req := by
  unfold current amount
  split
  · exact Success.amount ..
  · rfl

theorem success (h : Ready b m req s r u) (hit : granted m req)
    (post : Success.Post b m req (selected m req) (block m req) s r t) : Post b m req s r t := by
  refine ⟨post.tag.trans (ite_eq_left hit).symm,fun _ => post.addr,fun _ => post.released (h.hit hit),
    fun _ => post.interior,post.sp,post.gp,post.lists,post.guard,post.ra,post.regs,post.shape,
    post.keep,?_,?_,?_,?_,?_⟩
  · rw [current,ite_eq_left hit]; exact post.stored
  · rw [amount,ite_eq_left hit]; exact post.amount
  · rw [← current_amount,current,consumed,ite_eq_left hit,ite_eq_left hit]; exact post.bytes
  · rw [current,ite_eq_left hit]; exact post.inventory (h.hit hit)
  · intro unique
    have cover := (h.hit hit).coverage unique
    rw [current,ite_eq_left hit]
    refine ⟨cover.unique,fun _ i => cover.inside i.2,?_⟩
    intro pos
    simpa only [allocated,hit,true_and] using cover.remaining pos

theorem empty (h : Ready b m req s r u) (miss : ¬ granted m req) : Post b m req s r u := by
  cases h.pick with
  | hit small => exact False.elim (miss small)
  | empty none ret call =>
    have mem := call.mem.trans ret.mem
    have sp := (ret.regs 2 (by decide)).trans h.stack
    refine ⟨call.tag.trans (ret.a0.trans (ite_eq_right miss).symm),fun g => (miss g).elim,
      fun g => (miss g).elim,fun g => (miss g).elim,(call.keeps 2 (by decide)).trans sp,
      (call.keeps 3 (by decide)).trans ret.gp,call.lists.trans (ret.regs 18 (by decide)),
      call.guard.trans sp,call.ra,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · exact call.restored ret
    · rw [mem]; exact Shape.refl _
    · intro q n x old _; rw [mem]; exact old
    · rw [mem,current,ite_eq_right miss]; exact .ofLists h.choice.stored
    · rw [mem,amount,ite_eq_right miss]; exact h.choice.stored.amount
    · rw [amount,consumed,ite_eq_right miss,ite_eq_right miss,Nat.add_zero]
    · rw [mem,current,ite_eq_right miss]; exact fun _ old => old
    · intro unique
      rw [current,ite_eq_right miss]
      exact ⟨unique,fun _ g => (miss g.1).elim,fun _ => ⟨fun a => ⟨a,fun g => miss g.1⟩,And.left⟩⟩

end M0.Runtime.Kspace.Pool.Serve
