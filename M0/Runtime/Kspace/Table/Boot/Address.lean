import M0.Runtime.Kspace.Table.Boot.Encode
import M0.Runtime.Kspace.Table.Boot.Install.Headers

/-! Discharge the generic insertion preconditions for the initial
cursor and relate the archived trace to slot zero. -/
namespace M0.Runtime.Kspace.Table.Boot
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap.PTE

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {img : Image} {b : BootConfig} {s t u : State} {r : FreeRAM}
    {a : PAddr} {x : BitVec 32} {real : BootImage}
variable {word : PAddr}

theorem Inspected.childLock (h : Inspected img b s r a x) (p : Plan b)
    (cov : Descriptor.covered b) (small : Cursor.wide b.limit = false) :
    Cursor.Lock.Held b s.mem (a+4096) b.limit := by
  have guard := h.held p cov
  rw [scanTable,Cursor.Find.chosen,small] at guard
  exact guard

theorem Inspected.install (h : Inspected img b s r a x) (p : Plan b)
    (cov : Descriptor.covered b) (small : Cursor.wide b.limit = false)
    (isa : DirectMap.PTE.Encode.ISA s.mem word b.harts)
    (count : Report.Word s.mem (Slot.pa b (a+4096) 0) 2 0) :
    Install.Ready b s (a+4096) 0 word 0 0 (fun _ => 0) := by
  obtain ⟨ready,region,_⟩ := h.vacant p cov small
  have lock := h.childLock p cov small
  obtain ⟨_,_,out⟩ := h
  refine ⟨ready,out.request,lock,count,region,?_,by decide,Enter.selectedZero _,isa,
    by decide +kernel⟩
  simpa only [DirectMap.Check.idx,small,Bool.false_eq_true,↓reduceIte] using
    DirectMap.Check.masked b.limit

theorem Encoded.installed {v : State} (h : Encoded img b s t r a x word)
    (small : Cursor.wide b.limit = false) (addr : Address.Post t v (a+4096) 0) :
    Install.Post b s v (a+4096) 0 word 0 0 := by
  obtain ⟨w,⟨_,rest⟩,done⟩ := h
  have prepared : Install.Prepared b s w (a+4096) 0 (DirectMap.Check.idx b.limit) 0 := rest
  refine ⟨t,⟨w,?_,done⟩,addr⟩
  simpa only [DirectMap.Check.idx,small,Bool.false_eq_true,↓reduceIte] using prepared

end M0.Runtime.Kspace.Table.Boot
