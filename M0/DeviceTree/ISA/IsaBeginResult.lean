import M0.Runtime.Stack.Window
import M0.Runtime.Allocation.CountEntry

/-! Registers and stack words at the first call to the FDT CPU walker
from the ISA probe. The saved registers straddle two physical spans. -/

namespace M0.Runtime.Reloc.IsaBegin
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt
open M0.Runtime.Allocation M0.Runtime.Report M0.Runtime.Blocks

set_option maxHeartbeats 3200000
set_option maxRecDepth 32768

structure Result (s t : State) : Prop where
  link : t.regs.get 1 = (rv_pc% KA.extensionInit [30])
  stack : t.regs.get 2 = Runtime.Stack.addr 0x3c70
  out : t.regs.get 10 = Runtime.Stack.addr 0x3d00
  tree : t.regs.get 11 = KA.deviceTree
  gp : bootGP t.regs
  low : Word t.mem (initStackPA+0x3cf0) 8 0xfffffffffc2111ad
  high : Word t.mem (initStackPA+0x3cf8) 8 0x3ffffffffff
  saved : Word t.mem (initStackPA+0x3f48) 8 (rv_pc% KA.ostdInit [6])
  shape : t.mem.map View.area = s.mem.map View.area
  keep : ∀ {a n v}, Word s.mem a n v → initStackPA.toNat+0x3f50 ≤ a.toNat → Word t.mem a n v
  away : ∀ {a n v}, Word s.mem a n v → apart (initStackPA+0x3cf0) 16 a n →
    apart (initStackPA+0x3ee8) 104 a n → Word t.mem a n v

end M0.Runtime.Reloc.IsaBegin
