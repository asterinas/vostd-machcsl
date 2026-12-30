import M0.Runtime.Kspace.Table.DirectMap.PTE.Return.Spec

/-! Apply the compressed restore rule with a 48-byte stack frame.
The return PC and the register bank belong to the original caller. -/
namespace M0.Runtime.Kspace.Table.DirectMap.PTE.Return
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

open PadIntegral (Read)
open Cursor.Dfs.Start (Depth)

variable {b : BootConfig} {s t u v : State} {m m' : Memory} {a limit old : PAddr}
    {d k : Nat} {n : BitVec 16}

variable {w x : State} {r : RegMap} {word : PAddr} {i : Nat}
open Setup (sp parent slots)

def result (s : State) (r : RegMap) : State :=
  ⟨Callee.Epilogue.result slots r s.regs,s.mem⟩

theorem execute (h : Ready s r d) :
    Early.run entry s sites imageBank = some (jumpPc (r.get 1),result s r) := by
  have ptr : s.regs.get 2 + (48#12).signExtend 64 = r.get 2 := by
    rw [h.stack,h.caller,← h.layout.ptr,BitVec.add_assoc]
    exact BitVec.add_zero _
  apply Callee.Epilogue.run (size := 48) (slots := slots) (r := r) (q := s.regs)
    (by kernel_rfl) _ ptr rfl
  rw [h.stack]
  exact h.saved

theorem post (s : State) (r : RegMap) : Post s (result s r) r := by
  refine ⟨rfl,fun k => ?_⟩
  rw [result,Callee.Epilogue.regs]
  simp only [slots,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false]
  by_cases h : k = 2 <;> simp only [h,true_or,or_true,false_or,ite_true]

end M0.Runtime.Kspace.Table.DirectMap.PTE.Return
