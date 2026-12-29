import M0.Runtime.Metadata.SegmentKind
import M0.Runtime.Metadata.Steps

/-! All segment calls pass a stack result buffer in a0 and use
AUIPC/JALR through ra. The checked decoded triplet determines both
the buffer displacement and the linked constructor address. -/
namespace M0.Runtime.Metadata.SegmentCall
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation
open FrameMeta (metaSP)

def ops (pc : PAddr) (off : BitVec 12) (q : SegmentKind) :
    List Instruction :=
  [⟨pc,pc+2,.core (.simple (.addi 10 2 off))⟩,
   ⟨pc+2,pc+6,.core (.simple (.auipc 1 (PcRel.hi20 (pc+2) q.base)))⟩,
   ⟨pc+6,pc+10,.core (.jalr 1 1 (PcRel.lo12 (pc+2) q.base))⟩]

def invoked (dst ra : PAddr) (s : State) : State :=
  ⟨(s.regs.set 10 dst).set 1 ra,s.mem⟩

theorem step (pc dst ra : PAddr) (q : SegmentKind)
    (off : BitVec 12) {s : State}
    (sp : s.regs.get 2 = metaSP)
    (dest : metaSP + off.signExtend 64 = dst := by kernel_rfl)
    (target : jumpPc (PcRel.upper (pc+2) q.base + (PcRel.lo12 (pc+2) q.base).signExtend 64) = q.base := by kernel_rfl)
    (ret : pc + 10 = ra := by kernel_rfl) :
    Instruction.execute imageBank pc s (ops pc off q) = some (q.base,invoked dst ra s) := by
  unfold ops
  erw [Steps.addi dst (by rw [sp,dest]),PadIntegral.core 1 (PcRel.upper (pc+2) q.base) (by rfl)]
  simp only [Instruction.execute,ite_true,Act.run,Action.compute,withWord_eq]
  change some (jumpPc (PcRel.upper (pc+2) q.base + (PcRel.lo12 (pc+2) q.base).signExtend 64),
    State.mk (((s.regs.set 10 dst).set 1 (PcRel.upper (pc+2) q.base)).set 1 (pc+10)) s.mem) = _
  rw [target,ret,RegMap.set_set_same]
  rfl

theorem run (pc dst ra : PAddr) (q : SegmentKind)
    (off : BitVec 12) {s : State} {sites : List Site}
    (sp : s.regs.get 2 = metaSP)
    (decoded : sites.map Site.instruction = ops pc off q := by kernel_rfl)
    (dest : metaSP + off.signExtend 64 = dst := by kernel_rfl)
    (target : jumpPc (PcRel.upper (pc+2) q.base + (PcRel.lo12 (pc+2) q.base).signExtend 64) = q.base := by kernel_rfl)
    (ret : pc + 10 = ra := by kernel_rfl) :
    Early.run pc s sites imageBank = some (q.base,invoked dst ra s) :=
  Instruction.link decoded (step pc dst ra q off sp dest target ret)

end M0.Runtime.Metadata.SegmentCall
