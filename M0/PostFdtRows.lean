import M0.PostFdtBase

/-! Success path after the first FDT header check, including the two
uncontended Once initializations. Both retry branches have their actual
backwards displacement. The last row targets the early boot builder. -/

namespace M0.Rust.PostFdt

open MachCSL LeanRV64D M0.Bare

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def copyRows : Switch.Code :=
  rv_code% KA.snapshot [KA.riscv_boot + 0x13e, KA.riscv_boot + 0x170]

def fastRows : Switch.Code :=
  rv_code% KA.snapshot [0xffffffff80258994, 0xffffffff802589a2]

def enterRows : Switch.Code :=
  rv_code% KA.snapshot [0xffffffff802589a4, 0xffffffff802589b4]

def startRows : Switch.Code :=
  rv_code% KA.snapshot [0xffffffff802589be, 0xffffffff802589cc]

def exchangeRows : Switch.Code :=
  rv_code% KA.snapshot [0xffffffff802589cc, 0xffffffff802589ec]

def testRows : Switch.Code :=
  rv_code% KA.snapshot [0xffffffff802589ec, 0xffffffff802589f4]

def publishRows : Switch.Code :=
  rv_code% KA.snapshot [0xffffffff80258a28, 0xffffffff80258a4c]

def releaseRows : Switch.Code :=
  rv_code% KA.snapshot [0xffffffff80258a4c, 0xffffffff80258a56]

def leaveRows : Switch.Code :=
  rv_code% KA.snapshot [0xffffffff80258a56, 0xffffffff80258a5c]

def returnRows : Switch.Code :=
  rv_code% KA.snapshot [0xffffffff802589b4, 0xffffffff802589be]

def earlyRows : Switch.Code :=
  rv_code% KA.snapshot [KA.riscv_boot + 0x170, KA.riscv_boot + 0x182]

def fast2Rows : Switch.Code :=
  rv_code% KA.snapshot [0xffffffff80258b5c, 0xffffffff80258b6e]

def enter2Rows : Switch.Code :=
  rv_code% KA.snapshot [0xffffffff80258b70, 0xffffffff80258b82]

def start2Rows : Switch.Code :=
  rv_code% KA.snapshot [0xffffffff80258b8c, 0xffffffff80258bba]

def exchange2Rows : Switch.Code :=
  rv_code% KA.snapshot [0xffffffff80258bba, 0xffffffff80258bd2]

def test2Rows : Switch.Code :=
  rv_code% KA.snapshot [0xffffffff80258bd2, 0xffffffff80258bd8]


def rows : Switch.Code :=
  copyRows ++ fastRows ++ enterRows ++ startRows ++
  exchangeRows ++ testRows ++ publishRows ++ releaseRows ++
  leaveRows ++ returnRows ++ earlyRows ++ fast2Rows ++
  enter2Rows ++ start2Rows ++ exchange2Rows ++ test2Rows

end M0.Rust.PostFdt
