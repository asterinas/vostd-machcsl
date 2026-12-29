import M0.Boot.RustRows
import M0.Boot.Paging.Mapped

/-! The debug-console write-byte sequence. The final newline is encoded
as a compressed LI. Its instruction overlaps the fetch window for the
last ECALL. All immediates and overlapping bytes are checked by Sail. -/

namespace M0.Sbi
open MachCSL LeanRV64D M0.Bare

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def call := rv_row% KA.snapshot [(rv_pc% KA.riscv_boot [35])]

def setFunction := rv_row% KA.snapshot [(rv_pc% KA.riscv_boot [36])]
def setFunctionLast := rv_row% KA.snapshot [(rv_pc% KA.riscv_boot [81])]

def newline := rv_row% KA.snapshot [(rv_pc% KA.riscv_boot [82])]

structure Arg where
  pc : Addr
  imm : BitVec 12
  row : Row
  ast : row.op.ast = (MachCSL.Binary.Op.addi 10 0 imm).ast
  width : row.rvc = false

/-- Each console character uses LI a6, LI a0, ECALL. Recover its payload
from Sail and check that the shared first and last rows can be reused. -/
private def decodeArgs : Switch.Code → Option (List Arg)
  | [] => some []
  | (pc, f) :: (pc', i) :: (pc'', e) :: rest => do
    guard (pc' == pc + 2 && pc'' == pc + 6 && f.word == setFunction.word && e.word == call.word)
    match h : i.op with
    | .addi d s imm =>
      if ok : d = 10 ∧ s = 0 ∧ i.rvc = false then
        return ⟨pc, imm, i, by rw [h, ok.1, ok.2.1], ok.2.2⟩ :: (← decodeArgs rest)
      else none
    | _ => none
  | _ => none

private def decoded := decodeArgs
  (rv_code% KA.snapshot [(rv_pc% KA.riscv_boot [36]), (rv_pc% KA.riscv_boot [81])])

def args : List Arg := decoded.get (by decide +kernel)

def Arg.code (a : Arg) : Switch.Code := [(a.pc, setFunction), (a.pc + 2, a.row), (a.pc + 6, call)]

def lastRows : Switch.Code :=
  [((rv_pc% KA.riscv_boot [81]), setFunctionLast), ((rv_pc% KA.riscv_boot [82]), newline),
   ((rv_pc% KA.riscv_boot [83]), call)]

def rows : Switch.Code := (Rust.firstCall, call) :: (args.flatMap Arg.code ++ lastRows)

def message : List Nat := 0x45 :: (args.map fun a => a.imm.toNat) ++ [10]

theorem text : message = "Enter riscv_boot\n".toList.map Char.toNat := by decide +kernel

theorem row_count : rows.length = 49 := by decide +kernel

end M0.Sbi
