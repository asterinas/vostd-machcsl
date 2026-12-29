import M0.Runtime.Metadata.Scan.Frame

/-! The iterator materializes both candidate intervals at three program
points, using the same four stores. A single instruction lemma accounts
for the memory writes even when neither candidate is returned. -/
namespace M0.Runtime.Metadata.Scan
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Borrow
open FrameMeta (metaSP)
open M0.Early.Instruction (execute)

set_option maxRecDepth 65536
set_option maxHeartbeats 1100000

def stageOps (p : PAddr) : List Instruction :=
  [⟨p,p+2,.store .sd 2 17 0x70⟩,
   ⟨p+2,p+4,.store .sd 2 15 0x78⟩,
   ⟨p+4,p+6,.store .sd 2 13 0x80⟩,
   ⟨p+6,p+8,.store .sd 2 10 0x88⟩]

variable {m : Model} {k : Pool} {s : State}

theorem stage (p : PAddr) (h : Inputs m s.mem) (sp : s.regs.get 2 = metaSP)
    (firstStart : s.regs.get 17 = (m.left k).lo)
    (firstStop : s.regs.get 15 = (m.left k).hi)
    (lastStart : s.regs.get 13 = (m.right k).lo)
    (lastStop : s.regs.get 10 = (m.right k).hi) (ops : List Instruction) :
    execute imageBank p s (stageOps p ++ ops) =
      execute imageBank (p+8) ⟨s.regs,install s.mem (locals m k)⟩ ops := by
  have slots := StackStores.ready (locals m k) h.space
  unfold locals at slots
  simp only [stageOps,List.cons_append,List.nil_append]
  erw [Segment.save slots (congrArg (·+112) sp) (by exact firstStart),
    Segment.save slots.tail (congrArg (·+120) sp) (by exact firstStop),
    Segment.save slots.tail.tail (congrArg (·+128) sp) (by exact lastStart),
    Segment.save slots.tail.tail.tail (congrArg (·+136) sp) (by exact lastStop)]
  rfl

theorem Pair.stageAt (h : Pair m k s) (p : PAddr) (inputs : Inputs m s.mem)
    (ops : List Instruction) :
    execute imageBank p s (stageOps p ++ ops) =
      execute imageBank (p+8) ⟨s.regs,install s.mem (locals m k)⟩ ops :=
  stage p inputs h.sp h.firstStart h.firstStop h.lastStart h.lastStop ops

theorem staged (k : Pool) {mem : Memory} (inputs : Inputs m mem) :
    Pending m k (install mem (locals m k)) := by
  have slots := StackStores.ready (locals m k) inputs.space
  have sep : ((locals m k).map Prod.fst).Pairwise Borrow.disjoint := by
    change [metaSP+112,metaSP+120,metaSP+128,metaSP+136].Pairwise Borrow.disjoint
    decide +kernel
  exact ⟨StackStores.read slots sep 2 _ _,StackStores.read slots sep 3 _ _⟩

end M0.Runtime.Metadata.Scan
