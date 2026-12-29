import M0.Runtime.Format.Rules
import Verification.M0.Format.Link

/-! Check every formatter fetch window and the selected table entries
directly in the loaded M0 image. -/
namespace M0.Artifact
open MachCSL M0.Runtime M0.Mapped

set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

theorem format_symbols : image.checkSymbols KA.formatBindings = true := by decide +kernel

theorem call_instructions : codeOK image Runtime.Format.route.rows = true := by decide +kernel
theorem call_layout : image.codeLayout Runtime.Format.route.rows = true := by decide +kernel

theorem calls [Board] [BootWindow] : ExtraCode image Runtime.Format.route.rows :=
  ⟨call_instructions,moveCode call_layout Runtime.Format.routeCovered,
    Runtime.Format.routeAvailable,Runtime.Format.routeBelow,Runtime.Format.routeCovered⟩

theorem log_tables : Runtime.Format.Tables image := by
  constructor <;> unfold Runtime.Format.Literal <;> constructor <;> kernel_rfl

end M0.Artifact
