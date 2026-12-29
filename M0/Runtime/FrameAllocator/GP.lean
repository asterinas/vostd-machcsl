import M0.Runtime.Format.Inventory

namespace M0.Runtime.Input
open MachCSL M0.Early M0.Mapped Metadata Metadata.Borrow
set_option maxRecDepth 65536
set_option maxHeartbeats 1500000

/-- The cpu-local base restored on leaving the page table borrow survives
    every metadata pass and the transition to the frame allocator. -/
theorem metadataGP {b : BootConfig} {s q u v : State} {r : FreeRAM} {tree : Tree.Model}
    (all : mappedAll b) (prior : borrowPost b s q r tree)
    (used : Used b q u r) (beginStep : FrameAllocator.Begin.Post b (Mapping.remaining b) u v) :
    v.regs.get 3 = KA.cpuLocal := by
  rw [borrowPost, ite_eq_left all.1] at prior
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,ret⟩ := prior
  rw [returnPost, ite_eq_left all.2] at ret
  obtain ⟨_,_,_,track,snap,inventory,mark⟩ := used.history
  obtain ⟨_,_,scan,sweep,regions⟩ := inventory.history
  obtain ⟨_,loop,finish⟩ := mark.trace
  obtain ⟨_,take,_,start⟩ := beginStep.trace
  have gp : v.regs.get 3 = u.regs.get 3 := start.gp.trans (take.keeps 3 (by decide))
  rw [gp,finish.gp,loop.gp,regions.gp,sweep.gp,scan.gp,
    snap.keeps 3 (by decide),track.keeps 3 (by decide)]
  exact ret.gp

end M0.Runtime.Input
