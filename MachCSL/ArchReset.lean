import LeanRV64D
import MachCSL.BootRun

/-! The V2 power-on program uses the upstream register initializers,
including the configured PMA table, before setting board-specific registers.
Sail checks the configuration and performs the architectural reset. -/
namespace MachCSL
open LeanRV64D LeanRV64D.Functions

def resetVector : BitVec 64 := 0x80000000#64

def bootProg (hid : BitVec 64) : SailM Unit := do
  sail_model_init ()
  set_pc_reset_address resetVector
  writeReg .mhartid hid
  init_model ""
  init_boot_requirements ()

end MachCSL
