import M0.Runtime.Kspace.Table.Boot.Linear.Fill.ChildLookup
import M0.Runtime.Kspace.Table.Cursor.Pages

/-! The descriptor child is one of the zero pages installed by the root
constructor. The direct-map tail only removes the first kernel child
and takes its own new tables from the unspent pool. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear Linear.Fill
open Report (Word)

set_option maxHeartbeats 2600000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u v w z : State} {a word child : PAddr}
    {img : Image} {r : FreeRAM} {x y : BitVec 32} {real : BootImage} {i d : Nat}

theorem selectedMember (h : Selected img b s t r a x word) :
    t.regs.get 9 ∈ otherChildren b r a := by
  have out := h.fields
  exact (List.mem_erase_of_ne out.2.1).mpr (List.mem_reverse.mp (List.mem_of_getElem? out.1))

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

/-- All page images other than the descriptor child and the free pool.
The direct-map page table stays available throughout the second mapping. -/
def rest (b : BootConfig) (r : FreeRAM) (a word child : PAddr) : IProp GF :=
  iprop(block a 4096 (result b r a).page ∗ block (a+4096) 4096 (finalTable b r a word) ∗
    lowerTables b r a word ∗ Cached.children ((otherChildren b r a).erase child))

def assets (b : BootConfig) (real : BootImage) (r : FreeRAM) (a word child : PAddr) : IProp GF :=
  iprop(real.pool (unspent b r a).free ∗ rest b r a word child)

theorem expose (real : BootImage) (h : Selected img b s t r a x word) :
    owned (GF := GF) b real r a word ⊣⊢
      block (t.regs.get 9) 4096 (fun _ => 0) ∗ assets b real r a word (t.regs.get 9) := by
  have view := parts (GF := GF) b real r a word
  have one := Cursor.Pages.split (GF := GF) (selectedMember h)
  unfold assets rest
  constructor
  · apply view.1.trans
    iintro ⟨Hr,Hp,Hl,Hpool,Hused⟩
    icases one.1 $$ Hused with ⟨Hz,Hrest⟩
    iframe Hz Hpool Hr Hp Hl Hrest
  refine .trans ?_ view.2
  iintro ⟨Hz,Hpool,Hr,Hp,Hl,Hrest⟩
  iframe Hr Hp Hl Hpool
  iapply one.2
  iframe Hz Hrest


end M0.Runtime.Kspace.Table.Boot.DescriptorMap
