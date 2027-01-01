import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Regions.Cleanup
import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Waiting.Result

/-! Both a single table and a chain of descriptor tables carry the
kernel mapping inputs until the iterator releases its last cursor. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Linear Linear.Fill

set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

variable {b : BootConfig} {s v z : State} {a word parent : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32}

theorem Result.space (h : Result img b s z r a x word parent) (last : (following b).bytes = 0) :
    Walk.StackSpace z.mem := by
  obtain ⟨_,_,_,_,drop⟩ := h.prepared last
  exact drop.space

theorem Result.kernel (h : Result img b s z r a x word parent) (p : Plan b)
    (last : (following b).bytes = 0) : KernelFields z.mem := by
  exact (h.carry p last).stock.isa.kernel

theorem Result.fields (h : Result img b s z r a x word parent) (p : Plan b)
    (last : (following b).bytes = 0) : Regions.Fields z.mem :=
  .ofKernel (h.kernel p last)

end M0.Runtime.Kspace.Table.Boot.DescriptorMap
