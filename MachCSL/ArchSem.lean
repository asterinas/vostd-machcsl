import MachCSL.ArchSem.Memory
import MachCSL.BootReset

/-! Entry points for the native ArchSem V2 hart program. -/
namespace MachCSL.ArchSem

variable [platform : Board]

abbrev initHart (cpu : CPU) : LeanRV64D.SailM Unit := bootProg (bootHid cpu)
noncomputable abbrev cycle := riscvStep

end MachCSL.ArchSem
