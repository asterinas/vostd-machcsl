import M0.Runtime.FrameAllocator.Difference
import M0.Runtime.Metadata.Steps

/-! Both cuts use SLTU, ADDI -1 and OR. If no pages were consumed
from a pool the result is all ones, so its input is not clipped. -/
namespace M0.Runtime.FrameAllocator
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Metadata Allocation
open Scan (Interval)
open M0.Early.Instruction (execute)

set_option maxRecDepth 65536
set_option maxHeartbeats 1100000

def maskOps (p : PAddr) (dst lo hi : Reg) : List Instruction :=
  [⟨p,p+4,.alu dst (.sltu lo hi)⟩,
   ⟨p+4,p+6,.core (.simple (.addi dst dst 0xfff))⟩,
   ⟨p+6,p+8,.core (.or dst dst lo)⟩]

private theorem mask_eq (d : Interval) :
    ((if d.nonempty then (1 : PAddr) else 0) + (-1)) ||| d.lo = boundary d := by
  unfold boundary
  split
  · exact BitVec.zero_or
  exact BitVec.allOnes_or

theorem mask {r : RegMap} {m : Memory} {xs : List Instruction} (p : PAddr)
    (dst lo hi : Reg) (d : Interval) (lower : r.get lo = d.lo) (upper : r.get hi = d.hi)
    (nz : dst ≠ 0 := by decide) (keep : lo ≠ dst := by decide) :
    execute imageBank p ⟨r,m⟩ (maskOps p dst lo hi ++ xs) =
      execute imageBank (p+8) ⟨r.set dst (boundary d),m⟩ xs := by
  let x : PAddr := if d.nonempty then 1 else 0
  have cmp : IntegerOp.value r (.sltu lo hi) = x := by
    simp only [IntegerOp.value,lower,upper,x,Interval.nonempty]
    rfl
  have neq : dst ≠ 0#5 := nz
  have read (v : PAddr) : (r.set dst v).get dst = v := by simp [RegMap.get,RegMap.set,neq]
  have preserve (v : PAddr) : (r.set dst v).get lo = d.lo := by
    rw [← lower]
    simp [RegMap.get,RegMap.set,keep]
  simp only [maskOps,List.cons_append,List.nil_append]
  erw [Steps.alu x cmp nz,Steps.addi (x + (-1)) (by rw [read]; rfl) nz]
  rw [RegMap.set_set_same r dst x]
  erw [PadIntegral.core dst (boundary d) (by
      simp only [Action.compute,checkedWrite,ite_eq_left nz,applyWord_eq,read,preserve]
      rw [← mask_eq])]
  rw [RegMap.set_set_same r dst]

end M0.Runtime.FrameAllocator
