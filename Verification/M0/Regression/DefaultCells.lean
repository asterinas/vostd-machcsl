import Verification.M0.External
import Verification.M0.Regression.Independent

/-! Check both default root cell counts and the multibyte path of the
kernel's bootargs decoder against one complete, independently encoded DTB. -/
namespace M0.DefaultCellsChecks
open Lean MachCSL M0.Runtime M0.Regression M0.FileChecks
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

elab "default_cells_fdt%" : term =>
  return fileExpr (MachCSL.Binary.File.pack (Independent.encode 1 true (some "console=ttyS0 test.name=内核-π-𠀀")))

def tree : File := default_cells_fdt%

example : Fdt.memoryWidths tree = ⟨.two,.one⟩ := by kernel_rfl
example : Runtime.discover tree = some ⟨⟨0x80000000,0x08000000⟩,[0]⟩ := by kernel_rfl

private theorem empty : VerifiedLayouts image [] := by simp [VerifiedLayouts]

verify_input tree using [] empty as independent

example : independentPlan.any (fun p => p.supervisor.isSome && p.reset.isSome) = true := by
  kernel_rfl

end M0.DefaultCellsChecks
