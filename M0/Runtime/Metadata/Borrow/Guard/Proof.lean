import M0.Code.Advance
import M0.Runtime.Metadata.Borrow.Guard.Spec
import M0.Runtime.Metadata.Borrow.Segment.Steps
import M0.Runtime.Metadata.Borrow.Segment.Arithmetic

/-! The helper computes the offset of PREEMPT_INFO relative to the image's
CPU-local template, adds it to gp, and updates exactly one word. -/
namespace M0.Runtime.Metadata.Borrow.Guard
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation
open M0.Early.Instruction (execute)
open PadIntegral (core move jump)

set_option maxHeartbeats 1200000
set_option maxRecDepth 32768

def opsAt (d : Direction) : List Instruction :=
  let p := pc d
  let fromPC : BitVec 12 := PcRel.lo12 (p+10) KA.cpuLocal
  let toPC : BitVec 12 := PcRel.lo12 (p+14) KA.preemptInfo
  [⟨p+8,p+10,.core (.simple (.add 10 0 3))⟩,
   ⟨p+10,p+14,.core (.simple (.auipc 11 (PcRel.hi20 (p+10) KA.cpuLocal)))⟩,
   ⟨p+14,p+18,.core (.simple (.auipc 12 (PcRel.hi20 (p+14) KA.preemptInfo)))⟩,
   ⟨p+18,p+22,.core (.simple (.addi 11 11 fromPC))⟩,
   ⟨p+22,p+26,.core (.simple (.addi 12 12 toPC))⟩,
   ⟨p+26,p+28,.core (.simple (.sub 12 12 11))⟩,
   ⟨p+28,p+30,.core (.simple (.add 10 10 12))⟩,
   ⟨p+30,p+32,.load .lw 11 10 0⟩,
   ⟨p+32,p+34,.core (.simple (.addi 11 11 (delta d)))⟩,
   ⟨p+34,p+36,.store .sw 10 11 0⟩,
   ⟨p+36,p+38,.core (.jalr 0 1 0)⟩]

theorem linkedAt (d : Direction) : (bodyAt d).map Site.instruction = opsAt d := by
  cases d <;> kernel_rfl

def ops := opsAt .enter
theorem linked : body.map Site.instruction = ops := linkedAt .enter

theorem lowWordAt (d : Direction) (x : BitVec 32) :
    Store.sw.value (x.signExtend 64 + (delta d).signExtend 64) = changed d x := by
  change (x.signExtend 64 + (delta d).signExtend 64).extractLsb' 0 32 = _
  rw [BitVec.extractLsb'_add (by decide),changed]
  have low : ((delta d).signExtend 64).extractLsb' 0 32 = (delta d).signExtend 32 :=
    by cases d <;> decide +kernel
  rw [low]
  congr 1
  ext i hi
  simp [BitVec.getElem_extractLsb',BitVec.getLsbD_signExtend,hi]
  omega

theorem lowWord (x : BitVec 32) : Store.sw.value (x.signExtend 64 + 1) = x+1 :=
  lowWordAt .enter x

variable {x : BitVec 32} {s : State}

private theorem executeAll (d : Direction) (h : Ready x s) :
    execute imageBank (pc d+8) (s.set 10 0) (opsAt d) =
      some (jumpPc (s.regs.get 1),
        ⟨resultAt d s.regs x, put (physical (counter s.regs)) 4 (changed d x) s.mem⟩) := by
  unfold opsAt
  erw [move (s.regs.get 3),core 11 (PcRel.upper (pc d+10) KA.cpuLocal) (by cases d <;> kernel_rfl),
    core 12 (PcRel.upper (pc d+14) KA.preemptInfo) (by cases d <;> kernel_rfl),
    core 11 KA.cpuLocal (by cases d <;> kernel_rfl),
    core 12 KA.preemptInfo (by cases d <;> kernel_rfl),core 12 (KA.preemptInfo - KA.cpuLocal),
    Segment.add (counter s.regs)]
  have addr : (addressRegsAt d s.regs).get 10 + BitVec.signExtend 64 0#12 = counter s.regs := by
    change counter s.regs + 0 = _
    exact BitVec.add_zero _
  have base : (resultAt d s.regs x).get 10 = (addressRegsAt d s.regs).get 10 := by
    simp [resultAt,RegMap.get,RegMap.set]
  have target : (resultAt d s.regs x).get 10 + BitVec.signExtend 64 0#12 = counter s.regs := by
    rw [base]; exact addr
  have val : Store.sw.value ((resultAt d s.regs x).get 11) = changed d x := lowWordAt d x
  erw [PadIntegral.load (op := .lw) (x := x) ⟨h.covered,h.word⟩ addr,
    core 11 (x.signExtend 64 + (delta d).signExtend 64)
      (by simp only [Action.compute,computeSimple,applyWord_eq]; rfl),
    Segment.store (op := .sw) (rt := 11) h.covered ⟨x,h.word⟩ (changed d x)
      target val]
  exact jump rfl

theorem runAt (d : Direction) (h : Ready x s) :
    ∃ t, Early.run (pc d+8) (s.set 10 0) (bodyAt d) imageBank =
      some (jumpPc (s.regs.get 1),t) ∧ PostAt d x s t := by
  refine ⟨_,Instruction.link (linkedAt d) (executeAll d h),rfl,rfl,?_,?_⟩
  · exact Allocation.same ⟨x,h.word⟩ (changed d x)
  exact Writes.store _ _ _ _

theorem run (h : Ready x s) :
    ∃ t, Early.run (rv_next% guardPC [3]) (s.set 10 0) body imageBank =
      some (jumpPc (s.regs.get 1),t) ∧ Post x s t :=
  runAt .enter h

end M0.Runtime.Metadata.Borrow.Guard
