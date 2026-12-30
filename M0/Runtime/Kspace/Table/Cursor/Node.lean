import M0.Runtime.Metadata.Borrow.Slot.Spec

/-! A live table page has an explicit level, an unset deletion bit
and a clear lock byte. The other bytes of its lock word are arbitrary. -/
namespace M0.Runtime.Kspace.Table.Cursor
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

structure Node (b : BootConfig) (m : Memory) (a : PAddr) (l : BitVec 8) : Prop where
  frame : Slot.Frame b a
  stray : Word m (Slot.pa b a 0 + 2) 1 0
  level : Word m (Slot.pa b a 0 + 3) 1 l
  unlocked : ∃ x, Word m (Slot.pa b a 0 + 4) 4 x ∧ x &&& 255 = 0

end M0.Runtime.Kspace.Table.Cursor
