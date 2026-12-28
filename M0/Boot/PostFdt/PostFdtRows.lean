import M0.Boot.PostFdt.PostFdtBase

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
  rv_code% KA.snapshot [KA.fdtOnce, KA.fdtOnce + 0xe]

def enterRows : Switch.Code :=
  rv_code% KA.snapshot [KA.fdtOnce + 0x10, KA.fdtOnce + 0x20]

def startRows : Switch.Code :=
  rv_code% KA.snapshot [KA.fdtSlow, KA.fdtSlow + 0xe]

def exchangeRows : Switch.Code :=
  rv_code% KA.snapshot [KA.fdtSlow + 0xe, KA.fdtSlow + 0x2e]

def testRows : Switch.Code :=
  rv_code% KA.snapshot [KA.fdtSlow + 0x2e, KA.fdtSlow + 0x36]

def publishRows : Switch.Code :=
  rv_code% KA.snapshot [KA.fdtSlow + 0x6a, KA.fdtSlow + 0x8e]

def releaseRows : Switch.Code :=
  rv_code% KA.snapshot [KA.fdtSlow + 0x8e, KA.fdtSlow + 0x98]

def leaveRows : Switch.Code :=
  rv_code% KA.snapshot [KA.fdtSlow + 0x98, KA.fdtSlow + 0x9e]

def returnRows : Switch.Code :=
  rv_code% KA.snapshot [KA.fdtOnce + 0x20, KA.fdtSlow]

def earlyRows : Switch.Code :=
  rv_code% KA.snapshot [KA.riscv_boot + 0x170, KA.riscv_boot + 0x182]

def fast2Rows : Switch.Code :=
  rv_code% KA.snapshot [KA.infoOnce, KA.infoOnce + 0x12]

def enter2Rows : Switch.Code :=
  rv_code% KA.snapshot [KA.infoOnce + 0x14, KA.infoOnce + 0x26]

def start2Rows : Switch.Code :=
  rv_code% KA.snapshot [KA.infoSlow, KA.infoSlow + 0x2e]

def exchange2Rows : Switch.Code :=
  rv_code% KA.snapshot [KA.infoSlow + 0x2e, KA.infoSlow + 0x46]

def test2Rows : Switch.Code :=
  rv_code% KA.snapshot [KA.infoSlow + 0x46, KA.infoSlow + 0x4c]


def rows : Switch.Code :=
  copyRows ++ fastRows ++ enterRows ++ startRows ++
  exchangeRows ++ testRows ++ publishRows ++ releaseRows ++
  leaveRows ++ returnRows ++ earlyRows ++ fast2Rows ++
  enter2Rows ++ start2Rows ++ exchange2Rows ++ test2Rows

end M0.Rust.PostFdt
