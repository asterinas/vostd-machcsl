import M0.RustRows
import M0.Mapped

/-! The debug-console write-byte sequence. The final newline is encoded
as a compressed LI. Its instruction overlaps the fetch window for the
last ECALL. All immediates and overlapping bytes are checked by Sail. -/

namespace M0.Sbi
open MachCSL LeanRV64D M0.Bare

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def call := base 0x00000073 (.explicit (.ECALL ()))

def setFunction := short 0x05134809 (.C_LI (2, .Regidx 16)) (.addi 16 0 2)
def setFunctionLast := short 0x45294809 (.C_LI (2, .Regidx 16)) (.addi 16 0 2)

def newline := short 0x00734529 (.C_LI (10, .Regidx 10)) (.addi 10 0 10)

structure Arg where
  pc : Addr
  imm : BitVec 12
  row : Row
  ast : row.op.ast = (Op.addi 10 0 imm).ast
  width : row.rvc = false

def args : List Arg :=
  [
   ⟨0xffffffff80260654, 0x6e, base 0x06e00513 (.addi 10 0 0x6e), rfl, rfl⟩,
   ⟨0xffffffff8026065e, 0x74, base 0x07400513 (.addi 10 0 0x74), rfl, rfl⟩,
   ⟨0xffffffff80260668, 0x65, base 0x06500513 (.addi 10 0 0x65), rfl, rfl⟩,
   ⟨0xffffffff80260672, 0x72, base 0x07200513 (.addi 10 0 0x72), rfl, rfl⟩,
   ⟨0xffffffff8026067c, 0x20, base 0x02000513 (.addi 10 0 0x20), rfl, rfl⟩,
   ⟨0xffffffff80260686, 0x72, base 0x07200513 (.addi 10 0 0x72), rfl, rfl⟩,
   ⟨0xffffffff80260690, 0x69, base 0x06900513 (.addi 10 0 0x69), rfl, rfl⟩,
   ⟨0xffffffff8026069a, 0x73, base 0x07300513 (.addi 10 0 0x73), rfl, rfl⟩,
   ⟨0xffffffff802606a4, 0x63, base 0x06300513 (.addi 10 0 0x63), rfl, rfl⟩,
   ⟨0xffffffff802606ae, 0x76, base 0x07600513 (.addi 10 0 0x76), rfl, rfl⟩,
   ⟨0xffffffff802606b8, 0x5f, base 0x05f00513 (.addi 10 0 0x5f), rfl, rfl⟩,
   ⟨0xffffffff802606c2, 0x62, base 0x06200513 (.addi 10 0 0x62), rfl, rfl⟩,
   ⟨0xffffffff802606cc, 0x6f, base 0x06f00513 (.addi 10 0 0x6f), rfl, rfl⟩,
   ⟨0xffffffff802606d6, 0x6f, base 0x06f00513 (.addi 10 0 0x6f), rfl, rfl⟩,
   ⟨0xffffffff802606e0, 0x74, base 0x07400513 (.addi 10 0 0x74), rfl, rfl⟩]

def Arg.code (a : Arg) : Switch.Code := [(a.pc, setFunction), (a.pc + 2, a.row), (a.pc + 6, call)]

def lastRows : Switch.Code :=
  [(0xffffffff802606ea, setFunctionLast), (0xffffffff802606ec, newline),
   (0xffffffff802606ee, call)]

def rows : Switch.Code := (Rust.firstCall, call) :: (args.flatMap Arg.code ++ lastRows)

def message : List Nat := 0x45 :: (args.map fun a => a.imm.toNat) ++ [10]

theorem text : message = "Enter riscv_boot\n".toList.map Char.toNat := by decide +kernel

theorem row_count : rows.length = 49 := by decide +kernel

end M0.Sbi
