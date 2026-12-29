import M0.Runtime.FrameAllocator.Feed.Spec
import M0.Runtime.Metadata.Steps

/-! The two trait-object words are reloaded after logging. The actual
vtable slot determines the indirect target. The SLTU mask computes
the range length without 32-bit truncation, including an empty range. -/
namespace M0.Runtime.FrameAllocator.Feed
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Take (stack)
open Report (Word)
open PadIntegral (Read)
open M0.Early.Instruction (execute)

set_option maxRecDepth 4096
set_option maxHeartbeats 1300000

def ops : List Instruction :=
  let p := dispatch
  [⟨entry,entry+2,.load .ld 11 2 0x170⟩,
   ⟨entry+2,p,.load .ld 16 2 0x178⟩,
   ⟨p,p+4,.core (.simple (.auipc 10 0xf))⟩,
   ⟨p+4,p+8,.core (.simple (.addi 10 10 0xe50))⟩,
   ⟨p+8,p+10,.load .ld 12 10 8⟩,
   ⟨p+10,p+12,.load .ld 10 10 0⟩,
   ⟨p+12,p+16,.core (.simple (.sub 13 16 11))⟩,
   ⟨p+16,p+18,.load .ld 14 12 0x28⟩,
   ⟨p+18,p+22,.alu 12 (.sltu 16 13)⟩,
   ⟨p+22,p+24,.core (.simple (.addi 12 12 0xfff))⟩,
   ⟨p+24,p+26,.core (.simple (.and 12 12 13))⟩,
   ⟨p+26,returnPC,.core (.jalr 1 14 0)⟩]

theorem decoded : sites.map Site.instruction = ops := by kernel_rfl

variable {s : State} {lo hi data table pc : PAddr}

private theorem jump {r : RegMap} {m : Memory} (target : jumpPc (r.get 14) = pc) :
    execute imageBank (dispatch+26) ⟨r,m⟩ [⟨dispatch+26,returnPC,.core (.jalr 1 14 0)⟩] =
      some (pc,⟨r.set 1 returnPC,m⟩) := by
  simp only [execute,ite_true,Act.run,Action.compute,withWord_eq]
  change some (jumpPc (r.get 14 + 0#64),Early.State.mk (r.set 1 returnPC) m) = _
  rw [BitVec.add_zero,target]

def result (r : RegMap) (lo hi data table pc : PAddr) : RegMap :=
  let a := (((r.set 11 lo).set 16 hi).set 10 (dispatch+0xf000)).set 10 (KA.roStart+0x30)
  let q := (((a.set 12 table).set 10 data).set 13 (hi-lo)).set 14 pc
  (((q.set 12 0).set 12 (-1)).set 12 (hi-lo)).set 1 returnPC

private theorem executeAll (h : Ready s lo hi data table pc) :
    execute imageBank entry s ops =
      some (pc,⟨result s.regs lo hi data table pc,s.mem⟩) := by
  have safe : hi.ult (hi-lo) = false := by
    simp only [BitVec.ult_eq_decide,decide_eq_false_iff_not,
      BitVec.toNat_sub_of_le h.ordered]
    omega
  have all : (-1 : PAddr) &&& (hi-lo) = hi-lo := BitVec.allOnes_and
  have low : Read imageBank s.mem (stack+0x170) 8 lo := ⟨by decide +kernel,h.range.lo⟩
  have high : Read imageBank s.mem (stack+0x178) 8 hi := ⟨by decide +kernel,h.range.hi⟩
  have word : Read imageBank s.mem (KA.roStart+0x30) 8 data := ⟨by decide +kernel,h.method.object⟩
  have vt : Read imageBank s.mem (KA.roStart+0x38) 8 table := ⟨by decide +kernel,h.method.vtable⟩
  have addr : Read imageBank s.mem (table+0x28) 8 pc := ⟨h.method.legal,h.method.slot⟩
  unfold ops
  erw [PadIntegral.load (op := .ld) low (by rw [h.sp]; rfl),
    PadIntegral.load (op := .ld) high (by change s.regs.get 2 + 0x178 = _; rw [h.sp]),
    PadIntegral.core 10 (dispatch+0xf000), Steps.addi (KA.roStart+0x30)
      (by change dispatch+0xf000+BitVec.signExtend 64 (0xe50#12) = _; decide +kernel),
    PadIntegral.load (op := .ld) vt (by change KA.roStart + 0x30 + BitVec.signExtend 64 (8#12) = _; decide +kernel),
    Segment.deref word,
    Steps.sub (hi-lo),PadIntegral.load (op := .ld) addr,
    Steps.alu 0 (by change (if hi.ult (hi-lo) then 1 else 0) = _; rw [safe]; rfl),
    Steps.addi (-1)
      (by change 0#64 + BitVec.signExtend 64 (0xfff#12) = -1; decide +kernel),Segment.mask (hi-lo) (by exact all), jump (by exact h.method.aligned)]
  rfl

theorem run (h : Ready s lo hi data table pc) :
    ∃ t, Early.run entry s sites imageBank = some (pc,t) ∧ Post s t lo hi data := by
  refine ⟨_,Instruction.link decoded (executeAll h),rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro k diff
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at diff
  obtain ⟨a,b,c,d,e,f,g⟩ := diff
  simp only [result,RegMap.get,RegMap.set,ite_eq_right a,ite_eq_right b,ite_eq_right c,
    ite_eq_right d,ite_eq_right e,ite_eq_right f,ite_eq_right g]

end M0.Runtime.FrameAllocator.Feed
