import M0.Runtime.Metadata.Borrow.Index.Spec
import M0.Runtime.Metadata.Borrow.Segment.Arithmetic
import M0.Runtime.Metadata.Borrow.Segment.Steps

namespace M0.Runtime.Metadata.Borrow.Index
open MachCSL LeanRV64D M0.Early M0.Mapped
open Allocation (imageBank)
open M0.Early.Instruction (execute)
open Setup (loopPC)

set_option maxRecDepth 32768
set_option maxHeartbeats 900000

def ops : List Instruction :=
  let p := loopPC
  [⟨p,p+2,.load .ld 10 2 64⟩,
   ⟨p+2,p+4,.load .ld 10 10 0⟩,
   ⟨p+4,p+8,.core (.simple (.slli 19 20 12))⟩,
   ⟨p+8,p+10,.core (.simple (.srli 10 10 12))⟩,
   ⟨p+10,p+12,.core (.simple (.slli 10 10 6))⟩,
   ⟨p+12,p+16,.core (.simple (.add 18 19 22))⟩,
   ⟨p+16,p+18,.core (.simple (.add 18 18 10))⟩,
   ⟨p+18,p+22,.core (.simple (.srli 10 18 36))⟩,
   ⟨p+22,p+26,.core (.simple (.and 26 10 27))⟩,
   ⟨p+26,p+28,.load .ld 10 2 56⟩,
   ⟨p+28,p+30,.core (.simple (.add 26 26 10))⟩]

theorem decoded : sites.map Site.instruction = ops := by kernel_rfl

variable {s : State} {p start root : PAddr}

private theorem executeAll (h : Ready s p start root) :
    execute imageBank loopPC s ops = some (loadPC,⟨result s.regs start root,s.mem⟩) := by
  let i := s.regs.get 20
  unfold ops
  erw [PadIntegral.load (op := .ld) (x := p) h.ptr,Segment.deref h.tracked,
    Segment.shl (delta i),Segment.shr (start >>> 12),Segment.shl ((start >>> 12) <<< 6),
    Segment.add (delta i + Setup.metaBase) (by exact congrArg (delta i + ·) h.window),
    Segment.add (target i start),Segment.shr (target i start >>> 36),
    Segment.mask (offset i start) (by exact congrArg ((target i start >>> 36) &&& ·) h.mask),
    PadIntegral.load (op := .ld) (x := root + Setup.direct) h.linear,
    Segment.add (cursor i start root)]
  simp only [execute,result,RegMap.set_set_same,
    RegMap.set_comm _ 10 19 _ _ (by decide),RegMap.set_comm _ 10 18 _ _ (by decide),
    RegMap.set_comm _ 26 10 _ _ (by decide)]
  rfl

theorem run (h : Ready s p start root) :
    ∃ t, Early.run loopPC s sites imageBank = some (loadPC,t) ∧ Post s t start root :=
  ⟨_,Instruction.link decoded (executeAll h),rfl,rfl,rfl,rfl,rfl,rfl⟩

end M0.Runtime.Metadata.Borrow.Index
