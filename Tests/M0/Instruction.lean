import M0.Code.Advance
import M0.Code.Move
import M0.Memory.FetchCover

/-! Two placements of an ADDI preceded by a compressed or ordinary NOP.
The second instruction must remain selectable through both interfaces. -/
namespace Tests.M0.Instruction
open MachCSL.Binary

def narrow : BitVec 64 := 0x2000
def narrow.widths : String := "24"
def wide : BitVec 64 := 0x1000
def wide.widths : String := "44"

def bytes : Snapshot :=
  [⟨0x2000, 6, 0x001505130001⟩, ⟨0x1000, 8, 0x0015051300000013⟩]

def narrowAdd := rv_pc% narrow [1]
def wideAdd := rv_pc% wide [1]
def narrowEnd := rv_next% narrowAdd [1]
def wideEnd := rv_next% wideAdd [1]

example : narrowAdd = 0x2002 ∧ wideAdd = 0x1004 ∧
    narrowEnd = 0x2006 ∧ wideEnd = 0x1008 := by decide +kernel

-- Relocate the selected suffixes to a common address and check their rows.
def narrowRows (toPC : BitVec 64) := rv_move% bytes (narrow [1] => toPC) [1, 2]
def wideRows (toPC : BitVec 64) := rv_move% bytes (wide [1] => toPC) [1, 2]
example (toPC : BitVec 64) : narrowRows toPC = wideRows toPC := rfl

def inside := wide + 2
example : True := by
  fail_if_success have := rv_next% inside [1]
  fail_if_success have := rv_pc% narrow [3]
  fail_if_success have := rv_next% narrowEnd [1]
  fail_if_success have := rv_move% bytes (narrow [1] => wide) [0, 1]
  trivial

end Tests.M0.Instruction

namespace Tests.FetchCover
open MachCSL _root_.M0 Tests.M0.Instruction

-- A compressed ADDI and the following ADDI share two fetch bytes.
-- Exercise both visit orders, and the case where no bytes are fresh.
private def pair : MachCSL.Binary.Snapshot := [⟨0x2000, 6, 0x001505130505⟩]
private def rvc := rv_move% pair (narrow [0] => 0xffffffff80200000) [0, 1]
private def addi := narrowRows 0xffffffff80200002
private def empty : FreeRAM := ⟨fun _ => True, fun _ _ => true, fun _ _ _ _ => trivial⟩
private def afterRvc := empty.takeRows rvc
private def afterAddi := empty.takeRows addi

private def Covered (r : FreeRAM) (old more : Switch.Code) :=
  ∃ shared, SharedCode old shared ∧ ∀ a ∈ unread more shared, r.free a.toNat

example : Covered afterRvc rvc addi := fetch_coverage% afterRvc rvc addi
example : Covered afterAddi addi rvc := fetch_coverage% afterAddi addi rvc
example : Covered afterAddi addi addi := fetch_coverage% afterAddi addi addi

-- Fresh bytes may not overlap another allocation, even by one byte.
private def conflict := afterRvc.takeRange 0x80200005 1
example : True := by
  fail_if_success have : Covered conflict rvc addi := fetch_coverage% conflict rvc addi
  trivial

end Tests.FetchCover
