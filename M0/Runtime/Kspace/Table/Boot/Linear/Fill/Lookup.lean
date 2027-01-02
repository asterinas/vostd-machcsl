import M0.Runtime.Kspace.Table.Boot.Linear.Fill.Cursor
import M0.Runtime.Kspace.Table.Cursor.New.Link

/-! Re-enter the real constructor with the descriptor interval. The
checkpoint is the first lookup of the new cursor, before loading a PTE. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear.Fill
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {b : BootConfig} {s t u v z w y j : State} {a word : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32} {real : BootImage} {i k : Nat}

def lookupRows := completeRows ++ Cursor.New.rows

structure AtLookup (img : Image) (b : BootConfig) (s z : State) (r : FreeRAM)
    (a : PAddr) (x : BitVec 32) (word : PAddr) : Prop where
  trace : ∃ t, Complete img b s t r a x word ∧
    Cursor.New.LookupState t z a cursorDepth DirectMap.Next.location (descriptorLevel b)
      (descriptorStart b) (descriptorEnd b)

theorem AtLookup.mapping (h : AtLookup img b s z r a x word) :
    ∃ t, Final img b s t r a x word := by
  obtain ⟨_,done,_⟩ := h.trace
  exact done.mapping

theorem AtLookup.fields (h : AtLookup img b s z r a x word)
    (p : Plan b) (small : Cursor.wide b.limit = false) :
    z.regs.get 9 = a ∧ z.regs.get 20 = 4 ∧
    z.regs.get 21 = (if 2^30 ≤ FrameMeta.bytesFor b.ram then 3 else
      if 2^21 ≤ FrameMeta.bytesFor b.ram then 2 else 1) ∧
    z.regs.get 19 = descriptorStart b ∧ z.regs.get 24 = descriptorEnd b + (-1) ∧
    z.regs.get 2 = Cursor.New.sp cursorDepth ∧ Walk.StackSpace z.mem ∧ endAt b = b.limit.toNat := by
  obtain ⟨_,done,out⟩ := h.trace
  exact ⟨out.table,out.top,out.order.trans (descriptorOrder p small),out.start,out.last,
    out.stack,out.space,done.account⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem toLookup (elf : Kspace.Next.ImageOK img) (h : FirstMapping img b s u r a x word)
    (small : Cursor.wide b.limit = false) (isa : PTE.Encode.ISA s.mem word b.harts) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg DirectMap.returnPC
      iprop(u.own cpu ∗ mappedPage b real r a word) lookupRows Cursor.Find.entry
      iprop(∃ z : State, ⌜AtLookup img b s z r a x word⌝ ∗ z.own cpu ∗ owned b real r a word) := by
  have path := toDescriptors (rsw := rsw) (real := real) cpu hc image p cov ram elf h small isa
  apply path.bind (own := fun t : State => iprop(t.own cpu ∗ owned b real r a word))
  intro t done
  obtain ⟨z,lookup,out⟩ := Cursor.New.runAt cpu hc image (Tree.access cpu hc b rsw)
    (done.request p small)
  apply (lookup.frame (owned b real r a word)).consequence .rfl
  iintro H
  iexists z
  iframe H
  ipureintro
  exact ⟨t,done,out⟩


end M0.Runtime.Kspace.Table.Boot.Linear.Fill
