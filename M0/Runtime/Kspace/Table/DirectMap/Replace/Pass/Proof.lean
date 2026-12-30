import M0.Runtime.Kspace.Table.DirectMap.Replace.Pass.Spec
import M0.Runtime.Metadata.Borrow.Segment.Stores
import M0.Runtime.Metadata.Steps

/-! Store the three entry fields in program order and resolve the
ELF's AUIPC/JALR pair for Entry::replace. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Replace.Pass
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 1950000

variable {s t u v : State} {d n : Nat} {a limit guard pte idx : PAddr} {m : Memory}

def positions : Saves := [(10,24),(11,32),(13,40)]

def values (n : Nat) (guard pte idx : PAddr) : Stores :=
  [(Stack.addr n + 24,guard + 8),(Stack.addr n + 32,pte),(Stack.addr n + 40,idx)]

def placed (s : State) (n : Nat) (guard pte idx : PAddr) : State :=
  ⟨s.regs.set 10 (guard + 8),install s.mem (values n guard pte idx)⟩

def called (s : State) (n : Nat) : State :=
  let t := (s.set 10 (Stack.addr n + 8)).set 11 (Stack.addr n + 24)
  (t.set 1 (PcRel.upper callPC KA.pteReplace)).set 1 returnPC

theorem area (room : Room n) : Slots.Area n 24 24 positions :=
  Slots.area _ _ _ _ room.aligned (by have := room.upper; omega) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

theorem cells (h : Ready s n guard pte idx) : CanStore s.mem (values n guard pte idx) :=
  StackStores.ready _ h.space (area h.room).ready

theorem placeRun (h : Ready s n guard pte idx) :
    Early.run fieldPC s fields imageBank = some (argsPC,placed s n guard pte idx) := by
  have w := cells h
  apply Instruction.link (ops := rv_ops% fields) (by kernel_rfl)
  erw [Steps.addi (guard + 8) (by exact congrArg (· + 8) h.guard),
    Segment.save w (by exact congrArg (· + 24) h.stack),
    Segment.save w.tail (by exact congrArg (· + 32) h.stack) (by exact h.pte),
    Segment.save w.tail.tail (by exact congrArg (· + 40) h.stack) (by exact h.slot)]
  rfl

theorem callRun (stack : s.regs.get 2 = Stack.addr n) :
    Early.run argsPC s args imageBank = some (exitPC,called s n) := by
  apply Instruction.link (ops := rv_ops% args) (by kernel_rfl)
  erw [Steps.addi (Stack.addr n + 8) (by exact congrArg (· + 8) stack),
    Steps.addi (Stack.addr n + 24) (by exact congrArg (· + 24) stack),
    PadIntegral.core 1 (PcRel.upper callPC KA.pteReplace)]
  kernel_rfl

theorem execute (h : Ready s n guard pte idx) :
    Early.run fieldPC s pass imageBank =
      some (exitPC,called (placed s n guard pte idx) n) :=
  Early.run_chain (placeRun h) (callRun (s := placed s n guard pte idx) h.stack)

theorem post (h : Ready s n guard pte idx) :
    Post s (called (placed s n guard pte idx) n) n guard pte idx := by
  have w := cells h
  have sep : ((values n guard pte idx).map Prod.fst).Pairwise Borrow.disjoint :=
    (area h.room).apart
  have writes : Writes s.mem (placed s n guard pte idx).mem (base n) 24 :=
    StackStores.footprint _ (values n guard pte idx) _ _ (area h.room).bounds
  refine ⟨rfl,rfl,rfl,?_,⟨StackStores.read w sep 0 _ _,StackStores.read w sep 1 _ _,
    StackStores.read w sep 2 _ _⟩,fun ok => writes.has (h.space ok),writes⟩
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  simp only [called,placed,State.set,RegMap.get,RegMap.set,ite_eq_right hk.1,
    ite_eq_right hk.2.1,ite_eq_right hk.2.2]

end M0.Runtime.Kspace.Table.DirectMap.Replace.Pass
