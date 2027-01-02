import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Start

/-! The first optimistic read borrows the constructor's empty page.
Both paths retain the node, its zero count, and the live allocator. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear Linear.Fill
open Report (Word)

set_option maxHeartbeats 2600000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u v w z : State} {a word child : PAddr}
    {img : Image} {r : FreeRAM} {x y : BitVec 32} {real : BootImage} {i d : Nat}

theorem Probed.page (h : Probed img b s t r a x word) :
    Cursor.Node b t.mem (t.regs.get 9) 3 ∧ Word t.mem (Slot.pa b (t.regs.get 9) 0) 2 0 ∧
      Memset.Region b.ram (t.regs.get 9) 4096 := by
  obtain ⟨q,pre,out⟩ := h.trace
  rw [out.mem,out.kept 9 (by decide)]
  exact ⟨pre.node,pre.count,pre.mapped⟩

theorem Probed.owned (h : Probed img b s t r a x word)
    [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx] (real : BootImage) :
    Fill.owned (GF := GF) b real r a word ⊣⊢
      block (t.regs.get 9) 4096 (fun _ => 0) ∗ assets b real r a word (t.regs.get 9) := by
  obtain ⟨q,pre,out⟩ := h.trace
  rw [out.kept 9 (by decide)]
  exact expose real pre

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p ram

theorem probe (small : Cursor.wide b.limit = false) (h : Selected img b s t r a x word) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (selectionPC b)
      iprop(t.own cpu ∗ owned b real r a word) Cursor.Child.probeRows (lockPC b)
      iprop(∃ z : State, ⌜Probed img b s z r a x word⌝ ∗ z.own cpu ∗ owned b real r a word) := by
  obtain ⟨z,path,out⟩ := Cursor.Child.run cpu hc image (Tree.access cpu hc b rsw) ram
    (stopAtChild b) (start p small h).ready h.mapped
  have split := expose (GF := GF) real h
  apply (path.frame (assets b real r a word (t.regs.get 9))).consequence
  · iintro ⟨Ht,Hp⟩
    icases split.1 $$ Hp with ⟨Hz,Hrest⟩
    iframe Ht Hz Hrest
  iintro ⟨⟨Ht,Hz⟩,Hrest⟩
  iexists z
  iframe Ht
  isplitl []
  · ipureintro
    exact ⟨t,h,out⟩
  iapply split.2
  iframe Hz Hrest

include cov in
theorem toProbe (elf : Kspace.Next.ImageOK img) (h : FirstMapping img b s u r a x word)
    (small : Cursor.wide b.limit = false) (isa : DirectMap.PTE.Encode.ISA s.mem word b.harts) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg DirectMap.returnPC
      iprop(u.own cpu ∗ mappedPage b real r a word) probeRows (lockPC b)
      iprop(∃ z : State, ⌜Probed img b s z r a x word⌝ ∗ z.own cpu ∗ owned b real r a word) :=
  (toChild (rsw := rsw) (real := real) cpu hc image p cov ram elf h small isa).bind
    (own := fun t : State => iprop(t.own cpu ∗ owned b real r a word))
    (fun _ out => probe cpu hc image p ram small out)

end M0.Runtime.Kspace.Table.Boot.DescriptorMap
