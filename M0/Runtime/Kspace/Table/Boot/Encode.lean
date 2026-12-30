import M0.Runtime.Kspace.Table.Boot.FirstLeaf
import M0.Runtime.Kspace.Table.Boot.Install.Link

/-! Carry global data across the first replacement attempt and use
the same PTE encoder as the boot-time descriptor mapper. The observed
ISA mask controls the A/D policy. No specific mask is assumed. -/
namespace M0.Runtime.Kspace.Table.Boot
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap.PTE

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {img : Image} {b : BootConfig} {s t u : State} {r : FreeRAM}
    {a : PAddr} {x : BitVec 32} {real : BootImage}

theorem AtEncoder.keep (h : AtEncoder img b s t r a x) (p : Plan b)
    (cov : Descriptor.covered b) (small : Cursor.wide b.limit = false)
    {q : PAddr} {k : Nat} {value : BitVec (8*k)} (word : Report.Word s.mem q k value)
    (lo : initStackPA.toNat + initStackSize ≤ q.toNat)
    (hi : q.toNat + k ≤ Input.Tail.apPA.toNat) : Report.Word t.mem q k value := by
  obtain ⟨seen,rest⟩ := h
  have enc : Install.Prepared b s t (a+4096) 0 (DirectMap.Check.idx b.limit) 0 := rest
  exact enc.keep p (seen.firstFrame p cov small) word lo hi

def Encoded (img : Image) (b : BootConfig) (s t : State) (r : FreeRAM)
    (a : PAddr) (x : BitVec 32) (word : PAddr) :=
  ∃ u, AtEncoder img b s u r a x ∧ PageEntry.Post u t 0 (Leaf.byte word)

end M0.Runtime.Kspace.Table.Boot
