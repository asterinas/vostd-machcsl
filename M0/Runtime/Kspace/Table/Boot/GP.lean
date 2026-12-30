import M0.Runtime.Kspace.Table.Boot.Inspect

/-! The cursor constructor, lock walk and direct-map arguments
preserve the hart-local pointer supplied by the completed root
constructor. This holds for both the narrow and wide lock walks. -/
namespace M0.Runtime.Kspace.Table.Boot
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

variable {img : Image} {b : BootConfig} {s : State} {r : FreeRAM}
    {a : PAddr} {x : BitVec 32}

theorem Completed.gp (h : Completed img b s r a x) : s.regs.get 3 = KA.cpuLocal := by
  obtain ⟨_,_,_,closed,_⟩ := h
  exact closed.gp

theorem Directed.gp (h : Directed img b s r a x) : s.regs.get 3 = KA.cpuLocal := by
  obtain ⟨_,done,_,_,⟨_,_,start,frame,find⟩,_,locked⟩ := h
  rw [locked.gp,find.keeps 3 (by decide),frame.keeps 3 (by decide),start.keeps 3 (by decide)]
  exact done.gp

theorem Scanned.gp (h : Scanned img b s r a x) : s.regs.get 3 = KA.cpuLocal := by
  obtain ⟨_,_,dir,_,restored,_⟩ := h
  exact restored.gp.trans dir.gp

theorem Prepared.gp (h : Prepared img b s r a x) : s.regs.get 3 = KA.cpuLocal := by
  obtain ⟨_,_,scan,done,_⟩ := h
  exact done.gp.trans scan.gp

theorem AtMap.gp (h : AtMap img b s r a x) : s.regs.get 3 = KA.cpuLocal := by
  obtain ⟨_,ready,issued⟩ := h
  exact issued.gp.trans ready.gp

theorem Inspected.gp (h : Inspected img b s r a x) : s.regs.get 3 = KA.cpuLocal := by
  obtain ⟨_,atMap,_,_,enter,test,done⟩ := h
  rw [done.gp,test.keeps 3 (by decide),enter.keeps 3 (by decide)]
  exact atMap.gp

end M0.Runtime.Kspace.Table.Boot
