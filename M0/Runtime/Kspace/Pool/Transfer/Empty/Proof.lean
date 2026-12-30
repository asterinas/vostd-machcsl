import M0.Runtime.Kspace.Pool.Transfer.Empty.Spec
import M0.Runtime.Kspace.Pool.Transfer.Global.Entry

/-! An ordinary failed alloc_chunk checks every eligible count in
memory, restores its own stack and returns zero. The return address
and both pool states remain parameters of this proof. -/
namespace M0.Runtime.Kspace.Pool.Transfer.Empty
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

variable {s : State} {d k : Nat}

theorem proof (m : Memory) (dst : PAddr) (positive : 0 < k) (small : k < 32)
    (lo : 192 ≤ d) (hi : d ≤ initStackSize) (al : d % 8 = 0)
    (live : (model m dst).holds () s.mem) (space : Walk.StackSpace s.mem)
    (stack : s.regs.get 2 = Stack.addr d) (src : s.regs.get 10 = Buddy.set)
    (req : s.regs.get 11 = ord k) :
    ∃ t, Route allocSites KA.globalAllocChunk s (jumpPc (s.regs.get 1)) t ∧
      Caller.Allocated (model m dst) () d none s t := by
  have h : Global.Input s d k := ⟨stack,src,req,small,lo,hi,al,space⟩
  have first : Search.First (fun _ => 0) k 32 32 :=
    ⟨Nat.le_of_lt small,Nat.le_refl _,fun _ _ _ => rfl,fun bad => False.elim (by omega)⟩
  obtain ⟨u,start,scan⟩ := Global.select h (fun i lower top => live.1 i (by omega) top) first
  rw [Global.inspectFor,ite_eq_right (Nat.ne_of_gt positive)] at start
  obtain ⟨t,pop,regs,tag,mem⟩ := scan.miss h
  exact ⟨t,start.append (.exactRun pop),⟨regs,mem.symm ▸ scan.effect,
    mem.symm ▸ (model m dst).stack live scan.writes⟩,tag,fun eq => nomatch eq⟩

end M0.Runtime.Kspace.Pool.Transfer.Empty
