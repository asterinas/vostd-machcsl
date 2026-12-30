import M0.Runtime.Kspace.Pool.Transfer.Global.Code
import M0.Runtime.Kspace.Pool.Transfer.Reject
import M0.Runtime.Kspace.Pool.GlobalSearch.Link
import M0.Code.Project

/-! The zero-order case of the branch after saving the callee's
registers. It uses the same list search as every positive request
once the initial count has been read. -/
namespace M0.Runtime.Kspace.Pool.Transfer.Global
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

variable {s : State} {sp : PAddr} {k : Nat} {counts : Nat → PAddr}

theorem pushZero (stack : s.regs.get 2 + Miss.frameShift = sp)
    (layout : Callee.Frame.Layout Miss.Frame.frameSize sp)
    (space : Walk.StackSpace s.mem) (eq : s.regs.get 11 = 0) :
    ∃ t, Early.run KA.globalAllocChunk s push imageBank = some (zeroPC,t) ∧
      Miss.Frame.Post s t sp := by
  refine ⟨(Callee.Frame.pushed Miss.Frame.frameSize sp s).set 9 0,?_,rfl,eq.symm,?_,
    Callee.Frame.saved space layout,Callee.Frame.footprint s layout⟩
  · apply Early.run_chain (Callee.Frame.run (xs := GlobalCall.prologue)
      (size := Miss.Frame.frameSize) (pc := KA.globalAllocChunk) (by kernel_rfl) stack space layout)
    apply Instruction.link (ops := rv_ops% GlobalCall.check) (by kernel_rfl)
    erw [PadIntegral.move 0 (by exact eq),
      PadIntegral.branch (dest := GlobalCall.exitPC) false (by decide +kernel)
        (by change bcond .BNE (s.regs.get 11) 0 = false; rw [eq]; rfl) (by kernel_rfl)]
    rfl
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hi
  simp only [State.set,Callee.Frame.pushed,RegMap.get,RegMap.set,
    ite_eq_right hi.1,ite_eq_right hi.2]

private def loaded (s : State) (n : PAddr) :=
  (((s.set 13 0).set 12 Buddy.set).set 11 n).set 18 0

theorem zeroStep (h : Search.Ready imageBank Buddy.set counts 0 32 s) :
    Early.run zeroPC s zero imageBank =
      some ((if counts 0 ≠ 0 then Search.foundPC KA.globalAllocChunk
        else KA.globalAllocChunk + 0x19e),loaded s (counts 0)) ∧
      Search.Start s (loaded s (counts 0)) Buddy.set 0 := by
  refine ⟨?_,⟨rfl,?_⟩,rfl,by kernel_rfl,rfl⟩
  · have read : PadIntegral.Read imageBank s.mem (Buddy.set + 16) 8 (counts 0) :=
      h.read 0 (by decide) (by decide)
    have test : bcond .BEQ (counts 0) 0 = decide (counts 0 = 0) := by
      rw [Bool.eq_iff_iff,bcond,beq_iff_eq,decide_eq_true_eq]
    apply Instruction.link (ops := rv_ops% zero) (by kernel_rfl)
    erw [PadIntegral.literal 0,PadIntegral.move Buddy.set (by exact h.pool),
      PadIntegral.load (op := .ld) (x := counts 0) read (by exact congrArg (· + 16) h.pool),
      PadIntegral.move 0 (by exact h.order),
      PadIntegral.branch (dest := KA.globalAllocChunk + 0x19e)
        (decide (counts 0 = 0)) (by decide +kernel) (by exact test) (by kernel_rfl)]
    simp only [decide_eq_true_eq,ite_not]
    rfl
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hi
  obtain ⟨a,b,c,_,e⟩ := hi
  simp only [loaded,State.set,RegMap.get,RegMap.set,ite_eq_right a,ite_eq_right b,
    ite_eq_right c,ite_eq_right e]

theorem zeroRun (h : Search.Ready imageBank Buddy.set counts 0 32 s)
    (first : Search.First counts 0 32 k) :
    ∃ t, Route inspect zeroPC s (exitSearch k) t ∧ Search.Post 32 k s t := by
  obtain ⟨read,start⟩ := zeroStep h
  obtain ⟨t,ys,sub,run,done⟩ :=
    Search.runWithFirst GlobalSearch.linked GlobalSearch.accept h first read start
  exact ⟨t,⟨ys,sub,run⟩,done⟩

end M0.Runtime.Kspace.Pool.Transfer.Global
