import Verification.M0.Image
import M0.Runtime.Format.Code

/-! Link the formatter's extra replay rows against the same ELF and
transfer the checked layout to every board with the boot mapping. -/
namespace M0.Artifact
open MachCSL M0.Runtime M0.Mapped

set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

theorem formatter_instructions : codeOK image Runtime.Format.entry.rows = true := by decide +kernel

theorem formatter_layout : image.codeLayout Runtime.Format.entry.rows = true := by decide +kernel

theorem formatter [Board] [BootWindow] : ExtraCode image Runtime.Format.entry.rows :=
  ⟨formatter_instructions,moveCode formatter_layout Runtime.Format.covered,
    Runtime.Format.available,Runtime.Format.below,Runtime.Format.covered⟩

end M0.Artifact
