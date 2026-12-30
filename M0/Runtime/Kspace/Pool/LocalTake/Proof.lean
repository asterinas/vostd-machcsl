import M0.Runtime.Kspace.Pool.LocalTake.Prepare

/-! Restore registers after the drop callback, preserving both free
lists, the returned block's interior and the caller's stack frame. -/
namespace M0.Runtime.Kspace.Pool.LocalTake
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

variable {b : BootConfig} {s t u v : State} {a base : PAddr} {d req k : Nat} {split : Bool}
    {xs : List PAddr} {r : RegMap} {g l : Model} (p : Plan b)
    (h : Ready b s r d req k a xs base g l)
    (prep : Prepared b s u d req k a base g l split)
    (done : Finish.Post b u v req a (Stack.addr d) (pending l req k a).amount base 18)
include p h prep done

theorem completed : Effect base d s.mem v.mem :=
  prep.effect.trans (debitEffect p h.detach.table prep.args done)

theorem restore : LocalReturn.Ready v r :=
  ⟨done.spAt.trans h.stack.symm,h.savedAfter (completed p h prep done)⟩

theorem returned (ret : LocalReturn.Post true v r t) : Post b s t r d req k a base g l := by
  have edit := completed p h prep done
  have table := h.detach.table
  refine ⟨ret.a0,ret.a1.trans done.address,ret.gp.trans (done.gp.trans prep.gp),ret.regs,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals rw [ret.mem]
  · exact edit
  · exact done.storedLocal p table prep.args prep.stored prep.tag h.separate.shared
  · exact done.interior p table prep.args prep.interior
  · exact done.unused
  · exact done.descriptor p prep.args prep.interior.frame prep.tag (by decide) (.inr (by decide)) table
  · intro y f outside later j x word idx
    exact done.unaffectedAt p prep.args f (h.different outside) table
      (prep.copy f outside later word idx) idx
  exact h.finishOutside p prep.outside done

end M0.Runtime.Kspace.Pool.LocalTake
