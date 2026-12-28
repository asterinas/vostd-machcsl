import Verification.M0.BootProof
import Verification.M0.Fixtures

/-! Keep the original structure and strings, update the header and
advertise a 1 TiB bank. The binary reader supplies zero for missing
chunks of the padding. These synthetic inputs test file length,
not the number of nodes or the size of a physical allocation. -/
namespace M0.LargeChecks
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family M0.ConfigChecks M0.FileChecks

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

def ram : RamBank := ⟨0x80000000,2^40⟩

def padded (bytes : Nat) (bank : RamBank := ram) : File :=
  withBank (Edit.write {dt1 with size := bytes} 4 4 bytes) bank

-- Share the evaluated chunks across the many machine byte reads.
elab "padded_tree% " exponent:num : term => do
  let f := padded (2^exponent.getNat)
  return mkApp2 (mkConst ``MachCSL.Binary.File.mk) (toExpr f.size) (toExpr f.chunks)

def extended : File := padded_tree% 22
def large : File := padded_tree% 30

example : extended = padded (4*2^20) := by kernel_rfl
example : large = padded (2^30) := by kernel_rfl

theorem read_extended : Runtime.discover extended = some ⟨ram,[0]⟩ := by kernel_rfl
theorem read_large : Runtime.discover large = some ⟨ram,[0]⟩ := by kernel_rfl

derive_boot extended as chosen, tables, initrd, extendedReady
derive_boot large as chosenBig, tablesBig, initrdBig, largeReady

end M0.LargeChecks
