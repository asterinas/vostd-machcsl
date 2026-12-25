import M0.RustFdtRead

/-! The successful path of the linked `Fdt::from_ptr`. The move lists
reuse verified load and ALU rules. All rows retain a separate physical
ELF check at the time of instantiation. -/

namespace M0.Rust.Fdt

open MachCSL LeanRV64D M0.Bare

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def nonnullRows : Switch.Code :=
  rv_code% KA.snapshot [0xffffffff80272aa2, 0xffffffff80272aa6]

def sizeMoves : List Move :=
  fdt_moves% KA.snapshot [0xffffffff80272aa6, 0xffffffff80272ac8]

def boundRows : Switch.Code :=
  rv_code% KA.snapshot [0xffffffff80272ac8, 0xffffffff80272afc]

def magicMoves : List Move :=
  fdt_moves% KA.snapshot [0xffffffff80272afc, 0xffffffff80272b26]

def magicRows : Switch.Code :=
  rv_code% KA.snapshot [0xffffffff80272b26, 0xffffffff80272b2a]

def saveRows : Switch.Code :=
  rv_code% KA.snapshot [0xffffffff80272b2a, 0xffffffff80272b30]

def bodyMoves : List Move :=
  fdt_moves% KA.snapshot [0xffffffff80272b30, 0xffffffff80272c64]

def storeRows : Switch.Code :=
  rv_code% KA.snapshot [0xffffffff80272c64, 0xffffffff80272c90]

def restoreRows : Switch.Code :=
  rv_code% KA.snapshot [0xffffffff80272c90, 0xffffffff80272c98]

def parseRows : Switch.Code :=
  nonnullRows ++ code 0xffffffff80272aa6 sizeMoves ++ boundRows ++
    code 0xffffffff80272afc magicMoves ++ magicRows

def bodyRows : Switch.Code :=
  saveRows ++ code 0xffffffff80272b30 bodyMoves ++ storeRows ++ restoreRows

def rows : Switch.Code := parseRows ++ bodyRows

theorem row_count : rows.length = 152 := by decide +kernel

end M0.Rust.Fdt
