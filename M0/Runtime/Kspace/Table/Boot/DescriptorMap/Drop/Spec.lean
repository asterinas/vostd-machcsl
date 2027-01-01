import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Drop.Code
import M0.Runtime.Kspace.Table.DirectMap.Drop.Link
import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Outcome

/-! The second cursor is destroyed at the descriptor iterator's exit.
It may own a leaf, intermediate table or the whole descriptor subtree. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap.Drop
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Linear Linear.Fill

abbrev Ready (b : BootConfig) (s : State) (child : PAddr) :=
  DirectMap.Drop.ReadyAt s cursorDepth child (guard b) (descriptorStart b) (descriptorEnd b)

abbrev Post (b : BootConfig) (s t : State) (child : PAddr) :=
  DirectMap.Drop.PostAt s t cursorDepth child (guard b) (descriptorStart b) (descriptorEnd b) returnPC

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Drop
