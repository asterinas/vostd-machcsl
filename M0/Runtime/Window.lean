import MachCSL.Reference
import MachCSL.TsoMem

/-! The linked bootstrap occupies one 2 MiB physical window. The size of
the surrounding bank and the number of harts are independent parameters. -/
namespace M0
open MachCSL

def kernelWindow : RamBank := ⟨0x80200000, 0x200000⟩

class BootWindow [platform : Board] : Prop extends TorRam where
  covered : kernelWindow.Within machine.ram

instance referenceWindow : BootWindow where
  covered := ⟨by decide, by decide⟩

theorem BootWindow.ram [platform : Board] [BootWindow] {a : PAddr} {n : Nat}
    (h : kernelWindow.contains a n) : inRam a n :=
  BootWindow.covered.contains h

end M0
