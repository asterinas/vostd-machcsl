import M0.Runtime.Kspace.Refill.Return
import M0.Runtime.Kspace.Pool.Transfer.Eval.Result

/-! Determine the two free lists from the original boot configuration.
The caller never has to supply the selected bucket for a subsequent
allocation. The projection applies after an ordinary return. -/
namespace M0.Runtime.Kspace.Refill
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Pool.Transfer (ord)
open Pool.Transfer.Pools (View Heap initial execute result)

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

def view (b : BootConfig) : View :=
  if (inputs b).move = some true then execute (initial (current b)) (order b) else initial (current b)

theorem Returned.view_eq {img : Image} {b : BootConfig} {s u t : State} {y : View} {old : PAddr}
    (h : Returned b u t y old) (p : Plan b) (cov : Descriptor.covered b)
    (src : Source img b s) (prior : Result img b s u) (ordinary : ¬ recursive b) : y = view b := by
  obtain ⟨_,_,_,step,_⟩ := h.trace
  unfold Settlement at step
  unfold view
  split at step
  · next move =>
      rw [ite_eq_left move]
      have actual := transferReady prior p src cov ordinary move
      obtain ⟨k,eq,small,eval⟩ := step.trace
      have orderEq := congrArg BitVec.toNat (actual.order.symm.trans eq)
      have bound := actual.small
      simp only [ord,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show k < 2^64 by omega),
        Nat.mod_eq_of_lt (show order b < 2^64 by omega)] at orderEq
      rw [orderEq]
      exact result (eval ⟨fun _ _ => True,fun _ _ => trivial⟩)
  · next no =>
      rw [ite_eq_right no]
      exact step.2

end M0.Runtime.Kspace.Refill
