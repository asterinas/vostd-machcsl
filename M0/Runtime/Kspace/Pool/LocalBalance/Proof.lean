import M0.Runtime.Kspace.Pool.LocalBalance.Spec
import M0.Runtime.Kspace.Pool.BalanceCall.Proof

/-! At the size comparison the two call sites have identical
register states. The caller keeps s3 equal to the returned tag. -/
namespace M0.Runtime.Kspace.Pool.LocalBalance
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata FrameAllocator Iris
open BalanceCall (saved shifted tested passed bit over splitTag nextPC)

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

variable {s t : State} {req : Nat}

theorem saveRun (h : Args s req) (bank : RamBank) :
    Early.run entry s save bank = some (shiftPC,BalanceCall.saved s) := by
  have same : s.set 19 (s.regs.get 10) = s := by
    cases s with
    | mk r m =>
      exact congrArg (fun q => State.mk q m) (set_known r 19 _ (h.one.trans h.tag.symm))
  unfold BalanceCall.saved
  rw [same]
  apply Instruction.link (ops := rv_ops% save) (by kernel_rfl)
  erw [PadIntegral.move (s.regs.get 11),PadIntegral.core 10 4096]
  rfl

theorem checkRun (h : Args s req) (bank : RamBank) :
    Early.run testPC (shifted s req) test bank =
      some (nextPC s true req,tested s true req) := by
  have mask : bit (over s req) &&& s.regs.get 10 = bit (splitTag s true req) := by
    rw [h.tag]
    change bit (over s req) &&& 1 = bit (over s req)
    cases over s req <;> decide
  have nonzero : bcond .BNE (bit (splitTag s true req)) 0 = splitTag s true req := by
    cases splitTag s true req <;> rfl
  apply Instruction.link (ops := rv_ops% test) (by kernel_rfl)
  erw [Steps.alu (bit (over s req)),Borrow.Segment.mask (bit (splitTag s true req)) (by exact mask),
    PadIntegral.branch (dest := BalanceCall.tailPC) _ (by decide +kernel)
      (by exact nonzero) (by kernel_rfl)]
  rfl

end M0.Runtime.Kspace.Pool.LocalBalance
