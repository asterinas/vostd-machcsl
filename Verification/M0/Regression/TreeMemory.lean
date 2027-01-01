import Verification.M0.Regression.TreeOrdinary
import Verification.M0.Search.Memory

/-! The root contains no preceding siblings at proposal time. The same
matched call must still construct the correct memory iterator after
three long-named siblings shift the RAM node and its data. -/
namespace M0.TreeMemory
open MachCSL M0.Runtime M0.Runtime.Reloc
open M0.Artifact (image)
open M0.RelocatedSuffix (long)

set_option maxHeartbeats 64000000
set_option maxRecDepth 65536

derive_memory M0.RelocatedSuffix.long as shape

def moved : File := insert_siblings% 116, "abcdefghijklmnop x@0123456789abcdef abcdefghijklmnoprstuvwxyzab@9876543210abcdef"

theorem positions :
    Fdt.Format.Library.query long "memory" = some (.found 116) ∧
    Fdt.Format.Library.query moved "memory" = some (.found 228) := by
  constructor <;> kernel_rfl

theorem original : ∃ n, Family.discover image long n = true :=
  shape.trace (by kernel_rfl) (by kernel_rfl)

theorem relocated : ∃ n, Family.discover image moved n = true :=
  shape.trace (by kernel_rfl) (by kernel_rfl)

end M0.TreeMemory
