import M0.DeviceTree.Parser.RustFdtRead

/-! The successful path of the linked `Fdt::from_ptr`. The move lists
reuse verified load and ALU rules. All rows retain a separate physical
ELF check at the time of instantiation. -/

namespace M0.Rust.Fdt

open MachCSL LeanRV64D M0.Bare

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def nonnullRows : Switch.Code :=
  rv_code% KA.snapshot [KA.fromPtr, (rv_pc% KA.fromPtr [1])]

def sizeMoves : List Move :=
  fdt_moves% KA.snapshot [(rv_pc% KA.fromPtr [1]), (rv_pc% KA.fromPtr [12])]

def boundRows : Switch.Code :=
  rv_code% KA.snapshot [(rv_pc% KA.fromPtr [12]), (rv_pc% KA.fromPtr [28])]

def magicMoves : List Move :=
  fdt_moves% KA.snapshot [(rv_pc% KA.fromPtr [28]), (rv_pc% KA.fromPtr [40])]

def magicRows : Switch.Code :=
  rv_code% KA.snapshot [(rv_pc% KA.fromPtr [40]), (rv_pc% KA.fromPtr [41])]

def saveRows : Switch.Code :=
  rv_code% KA.snapshot [(rv_pc% KA.fromPtr [41]), (rv_pc% KA.fromPtr [44])]

def bodyMoves : List Move :=
  fdt_moves% KA.snapshot [(rv_pc% KA.fromPtr [44]), (rv_pc% KA.fromPtr [134])]

def storeRows : Switch.Code :=
  rv_code% KA.snapshot [(rv_pc% KA.fromPtr [134]), (rv_pc% KA.fromPtr [148])]

def restoreRows : Switch.Code :=
  rv_code% KA.snapshot [(rv_pc% KA.fromPtr [148]), (rv_pc% KA.fromPtr [152])]

def parseRows : Switch.Code :=
  nonnullRows ++ code (rv_pc% KA.fromPtr [1]) sizeMoves ++ boundRows ++
    code (rv_pc% KA.fromPtr [28]) magicMoves ++ magicRows

def bodyRows : Switch.Code :=
  saveRows ++ code (rv_pc% KA.fromPtr [44]) bodyMoves ++ storeRows ++ restoreRows

def rows : Switch.Code := parseRows ++ bodyRows

theorem row_count : rows.length = 152 := by decide +kernel

end M0.Rust.Fdt
