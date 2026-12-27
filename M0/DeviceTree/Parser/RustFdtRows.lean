import M0.DeviceTree.Parser.RustFdtRead

/-! The successful path of the linked `Fdt::from_ptr`. The move lists
reuse verified load and ALU rules. All rows retain a separate physical
ELF check at the time of instantiation. -/

namespace M0.Rust.Fdt

open MachCSL LeanRV64D M0.Bare

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def nonnullRows : Switch.Code :=
  rv_code% KA.snapshot [KA.fromPtr, KA.fromPtr + 0x4]

def sizeMoves : List Move :=
  fdt_moves% KA.snapshot [KA.fromPtr + 0x4, KA.fromPtr + 0x26]

def boundRows : Switch.Code :=
  rv_code% KA.snapshot [KA.fromPtr + 0x26, KA.fromPtr + 0x5a]

def magicMoves : List Move :=
  fdt_moves% KA.snapshot [KA.fromPtr + 0x5a, KA.fromPtr + 0x84]

def magicRows : Switch.Code :=
  rv_code% KA.snapshot [KA.fromPtr + 0x84, KA.fromPtr + 0x88]

def saveRows : Switch.Code :=
  rv_code% KA.snapshot [KA.fromPtr + 0x88, KA.fromPtr + 0x8e]

def bodyMoves : List Move :=
  fdt_moves% KA.snapshot [KA.fromPtr + 0x8e, KA.fromPtr + 0x1c2]

def storeRows : Switch.Code :=
  rv_code% KA.snapshot [KA.fromPtr + 0x1c2, KA.fromPtr + 0x1ee]

def restoreRows : Switch.Code :=
  rv_code% KA.snapshot [KA.fromPtr + 0x1ee, KA.fromPtr + 0x1f6]

def parseRows : Switch.Code :=
  nonnullRows ++ code (KA.fromPtr + 0x4) sizeMoves ++ boundRows ++
    code (KA.fromPtr + 0x5a) magicMoves ++ magicRows

def bodyRows : Switch.Code :=
  saveRows ++ code (KA.fromPtr + 0x8e) bodyMoves ++ storeRows ++ restoreRows

def rows : Switch.Code := parseRows ++ bodyRows

theorem row_count : rows.length = 152 := by decide +kernel

end M0.Rust.Fdt
