import Verification.M0.Request
import M0.Runtime.Format.Info

/-! The console ECALL, loop branches, return and remaining bytes of the
level string are checked against the original, loaded ELF. -/
namespace M0.Artifact
open MachCSL M0.Runtime M0.Mapped M0.Runtime.Format

set_option maxRecDepth 65536
set_option maxHeartbeats 6400000

theorem service_instructions : codeOK image Console.reservedCode = true := by decide +kernel
theorem writer_instructions (xs : List (BitVec 8)) :
    codeOK image (WriteStr.writerLayout.rows xs) = true := by
  cases xs with
  | nil => decide +kernel
  | cons =>
    change codeOK image Console.writerCode = true
    have h := service_instructions
    rw [Console.reservedCode,codeOK_append,Bool.and_eq_true] at h
    exact h.1

theorem service_layout : image.codeLayout Console.reservedCode = true := by decide +kernel
theorem service_covered : (pcs Console.reservedCode).all (fun a =>
    decide (kernelWindow.contains a 4)) = true := by decide +kernel

theorem message : Console.Message image := by
  constructor <;> unfold Literal <;> constructor <;> kernel_rfl

theorem separator : Console.Separator image := by
  constructor <;> unfold Literal <;> constructor <;> kernel_rfl

theorem logTags : Console.Tags image := by
  constructor <;> unfold Literal <;> constructor <;> kernel_rfl

theorem messageBody : Console.Body image := by
  constructor
  · unfold Literal
    constructor <;> kernel_rfl
  · decide +kernel

theorem flagBytes : Console.FlagBytes image := by
  constructor <;> unfold Literal <;> constructor <;> kernel_rfl

theorem hexBytes : Console.HexBytes image := by
  unfold Console.HexBytes Literal
  decide +kernel

theorem consoleCode [Board] [Reset.StubWindow] : Console.Linked image :=
  ⟨FileChecks.BootFile.output,⟨service_instructions,moveCode service_layout service_covered,
    by decide +kernel,by decide +kernel,service_covered⟩,message,separator,logTags,messageBody,flagBytes,hexBytes⟩

end M0.Artifact
