import M0.Runtime.Kspace.Pool.Detach.Count
import M0.Runtime.Kspace.Pool.Detach.Bucket

/-! Both branches leave the caller's order, set and stack in place.
The shifted pointer and bias recombine to exactly the removed frame,
independently of the placement of the physical descriptor array. -/
namespace M0.Runtime.Kspace.Pool.Detach
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

variable {b : BootConfig} {s : State} {req k cap : Nat} {a id base : PAddr} {xs : List PAddr}

theorem unchanged (base : PAddr) (b : BootConfig) (s : State) (k : Nat) (a : PAddr) (xs : List PAddr)
    (i : BitVec 5) (hi : i ∉ [11,12,13,14,15,16,17,19,20,21]) :
    (result base b s k a xs).regs.get i = s.regs.get i := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hi
  obtain ⟨q11,q12,q13,q14,q15,q16,q17,q19,q20,q21⟩ := hi
  cases xs <;>
    simp only [result,untagged,counted,afterCount,shifted,pointed,peeked,loaded,State.set,
      RegMap.get,RegMap.set,ite_eq_right q11,ite_eq_right q12,ite_eq_right q13,ite_eq_right q14,
      ite_eq_right q15,ite_eq_right q16,ite_eq_right q17,ite_eq_right q19,ite_eq_right q20,
      ite_eq_right q21]

theorem postOf (p : Plan b) (h : Ready b s req k a xs id base cap) :
    Post b s (result base b s k a xs) req k a xs id base := by
  have l := bounds p h
  have node := h.bucket.chain.1
  have keeps := unchanged base b s k a xs
  refine ⟨(keeps 9 (by decide)).trans h.requested,(keeps 18 (by decide)).trans h.selected,
    (keeps 10 (by decide)).trans h.set,?_,rfl,rfl,rfl,address node.frame.aligned,rfl,keeps,
    node.frame,node.aligned,detached l h,bucket p l h,effect l s.mem⟩
  cases xs <;> rfl

end M0.Runtime.Kspace.Pool.Detach
