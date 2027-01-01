import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Regions.Code
import M0.Runtime.FrameAllocator.Find.Link

/-! The discriminator and initialized prefix are the only required
row fields. The payload of a matching record is read later. The search
also covers an empty list or a list with no kernel entry. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap.Regions
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open M0.Regions.Normalize
open PadIntegral (Read)
open Report (Word)
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

variable {b : BootConfig} {s t u v z : State} {a lo hi : PAddr}
    {n i j : Nat} {rs : List Region} {m : Memory}

def ptr (i : Nat) := Mark.cursor i + 16
def bound (n : Nat) := BitVec.ofNat 64 (24*n)
def kernelIndex (rs : List Region) : Nat := rs.findIdx fun x => x.tag == 4

structure Ready (m : Memory) (n i : Nat) : Prop where
  once : Read imageBank m (KA.earlyInfo + 0x3070) 1 2
  count : Read imageBank m (KA.earlyInfo + 0x3038) 8 (BitVec.ofNat 64 n)
  fits : n ≤ capacity
  index : i ≤ n
  before : ∀ j < i, ∃ tag, Read imageBank m (ptr j) 1 tag ∧ tag ≠ 4
  hit : i < n → Read imageBank m (ptr i) 1 4

theorem Ready.ofTable (table : Mark.Table rs m) : Ready m rs.length (kernelIndex rs) := by
  have limit : kernelIndex rs ≤ rs.length := List.findIdx_le_length
  have read (i : Nat) (lt : i < rs.length) : Read imageBank m (ptr i) 1 rs[i].tag :=
    (Mark.Select.record (Nat.lt_of_lt_of_le lt table.fits) (table.entries.2 ⟨i,lt⟩)).tag
  refine ⟨⟨by decide +kernel,table.once⟩,⟨by decide +kernel,table.entries.1⟩,
    table.fits,limit,?_,?_⟩
  · intro j lt
    exact ⟨_,read j (Nat.lt_of_lt_of_le lt limit),beq_eq_false_iff_ne.mp
      (List.not_of_lt_findIdx (xs := rs) (p := fun x : Region => x.tag == 4) lt)⟩
  intro hit
  have eq : rs[kernelIndex rs].tag = 4 :=
    beq_iff_eq.mp (List.findIdx_getElem (xs := rs) (p := fun x : Region => x.tag == 4) (w := hit))
  rw [← eq]
  exact read _ hit

structure Post (s t : State) (n i : Nat) : Prop where
  mem : t.mem = s.mem
  keeps : ∀ k : BitVec 5, k ∉ [10,11,12,13] → t.regs.get k = s.regs.get k
  cursor : i < n → t.regs.get 10 = ptr i

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (n i : Nat) : Binary.Contract GF :=
  Segment.contract cpu entry (target n i) sites s (fun t => Post s t n i)

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Regions
