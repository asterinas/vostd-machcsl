import LeanRV64D
import MachCSL.BootRun
import MachCSL.MachineConfig

/-! The V2 power-on program uses the upstream register initializers,
including the configured PMA table, before setting board-specific registers.
Sail checks the configuration and performs the architectural reset. -/
namespace MachCSL

variable [platform : Board]
open LeanRV64D LeanRV64D.Functions

def bootSeed : BootRegs := fun r => by cases r <;> exact default

/-- Keep the generated attributes and the two non-DRAM regions. -/
def generatedPMA : List PMA_Region :=
  match bootRun (sail_model_init ()) bootSeed with
  | some (_, f) => f .pma_regions
  | none => []

def ramRegionFor (bank : RamBank) : PMA_Region :=
  { generatedPMA[2]! with base := BitVec.ofNat 64 bank.base, size := BitVec.ofNat 64 bank.size }

def pmaFor (bank : RamBank) : List PMA_Region :=
  [generatedPMA[0]!,generatedPMA[1]!,ramRegionFor bank]

def bootPMA := pmaFor machine.ram
def resetVector := BitVec.ofNat 64 machine.ram.base

def bootProg (hid : BitVec 64) : SailM Unit := do
  sail_model_init ()
  set_pc_reset_address resetVector
  writeReg .mhartid hid
  writeReg .pma_regions bootPMA
  init_model ""
  init_boot_requirements ()

end MachCSL
