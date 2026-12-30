import M0.Runtime.Kspace.Table.Boot.FirstMapping
import M0.Runtime.Kspace.Table.Boot.Install.Iterator
import M0.Runtime.Kspace.Table.Boot.Linear.Geometry

/-! Recover the live iterator from the first successful call. Its
stride and remaining size come from the callee-save slots. The linked
image already lies above 2 GiB, so a second 1 GiB request fits. -/
namespace M0.Runtime.Kspace.Table.Boot
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 3800000

variable {img : Image} {b : BootConfig} {s t u v : State} {r : FreeRAM}
    {a word : PAddr} {x : BitVec 32} {real : BootImage}

theorem Linear.atLeastTwo (p : Plan b) : 2 ≤ Linear.count b := by
  have bottom : 2^31 ≤ (M0.Regions.Normalize.layoutFor b).kernelEnd := by
    rw [←p.base,p.table_eq]
    decide +kernel
  have top := p.top.1
  have addr := p.end_le
  have exactAddr : b.limit.toNat = b.ram.limit := Nat.mod_eq_of_lt p.top.2
  unfold metaStart copyStart copiesStart at addr
  unfold Linear.count
  omega

theorem FirstMapping.loopReady (h : FirstMapping img b s t r a x word)
    (small : Cursor.wide b.limit = false) :
    Loop.Ready t cursorDepth (Linear.offset 1) (Linear.left b 1) := by
  obtain ⟨_,_,_,⟨_,_,mapped⟩,_,finished⟩ := h.install small
  obtain ⟨_,ready,sent⟩ := mapped.trace
  obtain ⟨_,stack,_,kept,space⟩ := finished.fields sent.ra
  have level : DirectMap.first b.limit = .third := by rw [DirectMap.first,small]; rfl
  rw [level] at ready sent
  have result := loopAfter kept space stack ready.next sent
  rw [show (0 : PAddr) + 2^30 = Linear.offset 1 by decide +kernel] at result
  exact result

end M0.Runtime.Kspace.Table.Boot
