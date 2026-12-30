import M0.Runtime.Kspace.Table.Boot.Finish
import M0.Runtime.Kspace.Table.DirectMap.Link
import M0.Runtime.Kspace.Table.DirectMap.Check.Spec

/-! The requested page size decides which page is inspected.
In the wide case the root PTE is already valid because construction
installed its child. In the narrow case the child page is all zero. -/
namespace M0.Runtime.Kspace.Table.Boot
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Iris.BI Iris.ProofMode
open Cursor.Dfs

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {img : Image} {b : BootConfig} {s t u v : State} {r : FreeRAM}
    {a : PAddr} {x : BitVec 32} {real : BootImage}

def AtMap (img : Image) (b : BootConfig) (v : State) (r : FreeRAM) (a : PAddr) (x : BitVec 32) :=
  ∃ s, Prepared img b s r a x ∧ DirectMap.Post s v (scanTable a b.limit) b.limit cursorDepth

theorem AtMap.lookup (h : AtMap img b v r a x) (p : Plan b) (cov : Descriptor.covered b) :
    Slot.Frame b (scanTable a b.limit) ∧
      DirectMap.Check.Lookup b a (a+4096) (result b r a) b.limit := by
  obtain ⟨_,⟨_,_,⟨_,_,dir,_,_,_⟩,_⟩,_⟩ := h
  have frame := (dir.ready p cov).1.frame
  refine ⟨frame,?_⟩
  unfold DirectMap.Check.Lookup
  split
  · obtain ⟨_,done,_⟩ := dir
    exact ⟨done.lookup.mapped,done.lookup.valid⟩
  exact dir.small (Bool.eq_false_iff.mpr ‹_›)

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b)
    (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem toMap (h : Prepared img b s r a x) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg copyPC
      iprop(s.own cpu ∗ remaining b real r a) DirectMap.allRows DirectMap.exitPC
      iprop(∃ t : State, ⌜AtMap img b t r a x⌝ ∗ t.own cpu ∗ remaining b real r a) := by
  have before := h
  obtain ⟨_,_,_,finished,_⟩ := h
  have path := DirectMap.run cpu hc image (Tree.access cpu hc b rsw) p ram
    (Cursor.Range.ofPlan p cov) finished
  apply (path.frame _).consequence .rfl
  iintro ⟨⟨%t,%out,Ht⟩,Hf⟩
  iexists t
  iframe Ht Hf
  ipureintro
  exact ⟨s,before,out⟩

end M0.Runtime.Kspace.Table.Boot
