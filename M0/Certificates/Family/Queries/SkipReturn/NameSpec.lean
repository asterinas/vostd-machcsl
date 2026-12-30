import M0.Certificates.Family.Queries.SkipReturn.Memory
import M0.Certificates.Family.Queries.SkipEnter.Spec

/-! A successful UTF-8 result leaves the name length at sp+24. The next block consumes the name and its terminating padding. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipReturn
open MachCSL M0.Early M0.Bare M0.Mapped SkipTail
set_option maxHeartbeats 4800000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s : Model} {r : Regs} {cs : Cells} {p n sp cur : PAddr} {j len k stop limit : Nat}

def utfReturn := rv_pc% KA.skipNode [59]
def takeSize := rv_pc% KA.skipNode [61]
def spend := rv_pc% KA.skipNode [67]
def property := rv_pc% KA.skipNode [76]

structure NameInput (s : Model) (sp cur : PAddr) (caller : Value) (j len size : Nat) : Prop
    extends SkipEnter.Parent s sp cur caller where
  ptr : s.regs.get 18 = .ptr (addr j)
  left : s.regs.get 19 = .lit (addr len)
  success : Slot s.cells (sp+8) (.lit 0)
  width : Slot s.cells (sp+24) (.lit (addr size))

end M0.Runtime.Reloc.Family.Queries.SkipReturn
