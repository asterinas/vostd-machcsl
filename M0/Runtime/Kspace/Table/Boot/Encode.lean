import M0.Runtime.Kspace.Table.Boot.FirstLeaf
import M0.Runtime.Kspace.Table.DirectMap.PTE.Encode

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
  obtain ⟨seen,_,_,prior,⟨_,setup,count⟩,item⟩ := h
  have frame := seen.firstFrame p cov small
  have saved := prior.keep cursorRoom word (Nat.le_trans (by decide +kernel) lo)
  have read := setup.above cursorRoom saved (Nat.le_trans (by decide +kernel) lo)
  have marked := count.keep read (.inl (Nat.le_trans (Count.resultLow cursorRoom setup.lower) lo))
    (.inr (Nat.le_trans hi (frame.afterDataAt p 0 (by decide))))
  exact item.writes.keep marked (.inl (Nat.le_trans (by decide +kernel) lo))

theorem AtEncoder.isa (h : AtEncoder img b s t r a x) (p : Plan b)
    (cov : Descriptor.covered b) (small : Cursor.wide b.limit = false)
    {word : PAddr} (isa : DirectMap.PTE.Encode.ISA s.mem word) :
    DirectMap.PTE.Encode.ISA t.mem word :=
  ⟨h.keep p cov small isa.armed (by decide +kernel) (by decide +kernel),
   h.keep p cov small isa.mask (by decide +kernel) (by decide +kernel)⟩

def Encoded (img : Image) (b : BootConfig) (s t : State) (r : FreeRAM)
    (a : PAddr) (x : BitVec 32) (word : PAddr) :=
  ∃ u, AtEncoder img b s u r a x ∧ PageEntry.Post u t 0 (Leaf.byte word)

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b)
    (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem encodeLeaf (h : Inspected img b s r a x) (yes : enough b = true)
    (small : Cursor.wide b.limit = false) {word : PAddr}
    (isa : DirectMap.PTE.Encode.ISA s.mem word) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (boundaryPC b)
      iprop(s.own cpu ∗ remaining b real r a) (leafRows ++ PageEntry.rows) Item.returnPC
      iprop(∃ t : State, ⌜Encoded img b s t r a x word⌝ ∗ t.own cpu ∗ remaining b real r a) := by
  apply (prepareLeaf (rsw := rsw) cpu hc image p cov ram h yes small).bind
    (own := fun u : State => iprop(u.own cpu ∗ remaining b real r a))
  intro u atCall
  have current := atCall.isa p cov small isa
  have before := atCall
  obtain ⟨_,_,_,_,_,item⟩ := atCall
  have path := DirectMap.PTE.Encode.run cpu hc image (Tree.access cpu hc b rsw)
    cursorRoom (by decide +kernel) item current
  apply (path.frame _).consequence .rfl
  iintro ⟨⟨%t,%out,Ht⟩,Hpage⟩
  iexists t
  iframe Ht Hpage
  ipureintro
  exact ⟨u,before,out⟩

end M0.Runtime.Kspace.Table.Boot
