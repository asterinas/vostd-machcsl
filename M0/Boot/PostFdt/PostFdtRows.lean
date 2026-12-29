import M0.Boot.PostFdt.PostFdtBase

/-! Success path after the first FDT header check, including the two
uncontended Once initializations. Both retry branches have their actual
backwards displacement. The last row targets the early boot builder. -/

namespace M0.Rust.PostFdt

open MachCSL LeanRV64D M0.Bare

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def copyRows : Switch.Code :=
  rv_code% KA.snapshot [(rv_pc% KA.riscv_boot [97]), (rv_pc% KA.riscv_boot [118])]

def fastRows : Switch.Code :=
  rv_code% KA.snapshot [KA.fdtOnce, (rv_pc% KA.fdtOnce [4])]

def enterRows : Switch.Code :=
  rv_code% KA.snapshot [(rv_pc% KA.fdtOnce [5]), (rv_pc% KA.fdtOnce [11])]

def startRows : Switch.Code :=
  rv_code% KA.snapshot [KA.fdtSlow, (rv_pc% KA.fdtSlow [5])]

def exchangeRows : Switch.Code :=
  rv_code% KA.snapshot [(rv_pc% KA.fdtSlow [5]), (rv_pc% KA.fdtSlow [13])]

def testRows : Switch.Code :=
  rv_code% KA.snapshot [(rv_pc% KA.fdtSlow [13]), (rv_pc% KA.fdtSlow [15])]

def publishRows : Switch.Code :=
  rv_code% KA.snapshot [(rv_pc% KA.fdtSlow [31]), (rv_pc% KA.fdtSlow [45])]

def releaseRows : Switch.Code :=
  rv_code% KA.snapshot [(rv_pc% KA.fdtSlow [45]), (rv_pc% KA.fdtSlow [48])]

def leaveRows : Switch.Code :=
  rv_code% KA.snapshot [(rv_pc% KA.fdtSlow [48]), (rv_pc% KA.fdtSlow [51])]

def returnRows : Switch.Code :=
  rv_code% KA.snapshot [(rv_pc% KA.fdtOnce [11]), KA.fdtSlow]

def earlyRows : Switch.Code :=
  rv_code% KA.snapshot [(rv_pc% KA.riscv_boot [118]), (rv_pc% KA.riscv_boot [123])]

def fast2Rows : Switch.Code :=
  rv_code% KA.snapshot [KA.infoOnce, (rv_pc% KA.infoOnce [6])]

def enter2Rows : Switch.Code :=
  rv_code% KA.snapshot [(rv_pc% KA.infoOnce [7]), (rv_pc% KA.infoOnce [14])]

def start2Rows : Switch.Code :=
  rv_code% KA.snapshot [KA.infoSlow, (rv_pc% KA.infoSlow [19])]

def exchange2Rows : Switch.Code :=
  rv_code% KA.snapshot [(rv_pc% KA.infoSlow [19]), (rv_pc% KA.infoSlow [27])]

def test2Rows : Switch.Code :=
  rv_code% KA.snapshot [(rv_pc% KA.infoSlow [27]), (rv_pc% KA.infoSlow [29])]


def rows : Switch.Code :=
  copyRows ++ fastRows ++ enterRows ++ startRows ++
  exchangeRows ++ testRows ++ publishRows ++ releaseRows ++
  leaveRows ++ returnRows ++ earlyRows ++ fast2Rows ++
  enter2Rows ++ start2Rows ++ exchange2Rows ++ test2Rows

end M0.Rust.PostFdt
