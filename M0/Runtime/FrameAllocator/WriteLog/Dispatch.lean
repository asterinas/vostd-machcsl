import M0.Code.Project
import M0.Layout.PcRel
import M0.Runtime.FrameAllocator.WriteLog.Spec
import M0.Runtime.Metadata.StackStores
import M0.Runtime.Metadata.Steps

/-! The dispatch byte is still zero. The logger saves s0/s1 and its
return address before selecting the built-in serial path. -/
namespace M0.Runtime.FrameAllocator.WriteLog
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open FrameMeta (csrPC setupPC shiftPC formatPC)
open Report (Word)
open PadIntegral (Read)
open M0.Early.Instruction (execute)

set_option maxRecDepth 65536
set_option maxHeartbeats 1300000

def dispatchOps : List Instruction := rv_ops% FrameMeta.Sites.dispatch

theorem dispatchDecoded : FrameMeta.Sites.dispatch.map Site.instruction = dispatchOps := by kernel_rfl

def spills (d : Place) (r : RegMap) : Stores :=
  [(d.stack+104,r.get 1),(d.stack+96,r.get 8),(d.stack+88,r.get 9)]

def setup (d : Place) (r : RegMap) :=
  let q := ((r.set 2 d.stack).set 11 d.record).set 12 (PcRel.upper (rv_pc% KA.writeLog [5]) Logger.dispatchBase)
  ((q.set 12 Logger.dispatchBase).set 13 0).set 10 2

structure Dispatched (d : Place) (s : State) (m : Memory) : Prop where
  saved : Saved m s.regs d
  writes : Writes s.mem m (physical (d.stack+88)) 24

variable {d : Place} {s : State} {m : Memory} {lo hi : PAddr}

theorem dispatch (h : Ready s lo hi d) : ∃ m,
    Early.run KA.writeLog s FrameMeta.Sites.dispatch imageBank = some (fallbackPC,⟨setup d s.regs,m⟩) ∧
    Dispatched d s m := by
  let xs := spills d s.regs
  have slots := StackStores.ready (spills d s.regs) h.space (by cases d <;> kernel_rfl)
  have disjoint : (xs.map Prod.fst).Pairwise Borrow.disjoint := by
    simp only [xs,spills,List.map_cons,List.map_nil]
    cases d <;> decide +kernel
  have saved := StackStores.footprint s.mem (spills d s.regs) (physical (d.stack+88)) 24
    (by cases d <;> kernel_rfl)
  have custom : Read imageBank (install s.mem xs) Logger.customVA 1 0 :=
    ⟨by cases d <;> decide +kernel,saved.keep h.custom (by cases d <;> decide +kernel)⟩
  refine ⟨_,?_,⟨(StackStores.read slots disjoint 0 _ _).2,(StackStores.read slots disjoint 1 _ _).2,
    (StackStores.read slots disjoint 2 _ _).2⟩,saved⟩
  apply Instruction.link dispatchDecoded
  unfold dispatchOps
  unfold spills at slots
  erw [PadIntegral.adjust d.stack (by rw [h.sp]; cases d <;> decide +kernel),
    Segment.save slots,Segment.save slots.tail,Segment.save slots.tail.tail,
    PadIntegral.move d.record (by exact h.ptr),
    PadIntegral.core 12 (PcRel.upper (rv_pc% KA.writeLog [5]) Logger.dispatchBase),
    Steps.addi Logger.dispatchBase
      (by change PcRel.upper (rv_pc% KA.writeLog [5]) Logger.dispatchBase +
        BitVec.signExtend 64 (PcRel.lo12 (rv_pc% KA.writeLog [5]) Logger.dispatchBase) = _; decide +kernel),
    PadIntegral.load (op := .lb) custom,PadIntegral.literal 2]
  rw [execute,ite_eq_left rfl]
  rfl

end M0.Runtime.FrameAllocator.WriteLog
