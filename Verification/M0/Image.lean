import M0.Runtime.Reloc.Certified
import MachCSL.Binary.Embed

/-! The ELF and its linked code are shared by the launch proofs and
the optional regressions. Lake tracks the original binary as an input. -/
namespace M0.Artifact
open MachCSL

set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

def elf : File := binary_file% ".lake/m0/m0.elf"
theorem loadable : elf.load.isSome = true := by decide +kernel
def image : Image := elf.load.get loadable
theorem loaded : elf.load = some image := (Option.some_get loadable).symm

theorem linked : Runtime.FindCode image := by
  iterate 6 constructor
  all_goals decide +kernel

set_option maxHeartbeats 40000000 in
theorem code : Runtime.Linked image :=
  Runtime.Linked.ofChecks linked (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

end M0.Artifact
