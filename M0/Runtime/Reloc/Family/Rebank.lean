import M0.Runtime.Reloc.Family.BankBytes
import M0.Runtime.Reloc.Family.Parser

/-! A canonical member of a template family, obtained by replacing
both 64-bit fields of the single RAM tuple. -/

namespace M0.Runtime.Reloc.Family
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

def withBank (src : File) (ram : RamBank) : File :=
  let pos := (bank src).start
  Edit.write (Edit.write src pos 8 ram.base) (pos+8) 8 ram.size

variable {src : File}

theorem layout_withBank (header : 40 ≤ (bank src).start) (bound : finish src ≤ src.size)
    (ram : RamBank) : Layout src (withBank src ram) := by
  refine ⟨header,bound,by simp only [withBank,Edit.size],?_⟩
  intro j _ out
  have clear : j < (bank src).start ∨ (bank src).start + 16 ≤ j := by
    change j + 1 ≤ (bank src).start ∨ (bank src).start + 16 ≤ j at out
    omega
  rw [withBank,Edit.outside _ _ _ _ _ (by omega),Edit.outside _ _ _ _ _ (by omega)]

theorem read_bank (packed : Edit.packed src) (bound : finish src ≤ src.size)
    {ram : RamBank} (base : ram.base < 2^64) (size : ram.size < 2^64) :
    Fdt.be (withBank src ram) (bank src).start 8 = ram.base ∧
      Fdt.be (withBank src ram) ((bank src).start+8) 8 = ram.size := by
  change (bank src).start + 16 ≤ src.size at bound
  unfold withBank
  dsimp only
  constructor
  · rw [Edit.be_eq (e := Edit.write src (bank src).start 8 ram.base)
      (fun j hj => Edit.outside _ _ _ _ _ (by omega))]
    exact Edit.read_write packed _ _ _ (by omega) base
  · exact Edit.read_write (Edit.packed_write packed _ _ _) _ _ _ (by rw [Edit.size]; omega) size

end M0.Runtime.Reloc.Family
