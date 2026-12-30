import M0.Runtime.Kspace.Table.Boot.Linear.BaseInput
import M0.Runtime.Kspace.Table.Boot.Linear.TailWrite

/-! A suffix shorter than 2 MiB descends once more. The second cache
debit, attachment, cursor update and replacement all use the same page.
The first child is now a parent, with a non-leaf in its first slot. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 3200000

variable {b : BootConfig} {s t u v z w : State} {a word child : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32} {real : BootImage}

variable {j y : State}

def baseStoreRows := (afterSecondRows ++ Replace.rows) ++ Install.Insert.rows
def baseWriteRows := ((deeperRows ++ secondRows) ++ reattachRows) ++ baseStoreRows

structure BaseWritten (img : Image) (b : BootConfig) (z v : State)
    (r : FreeRAM) (a word : PAddr) : Prop where
  trace : ∃ w j y q, Deeper b z w (newPage b r a) ∧ Reattached img b w j r a word ∧
    AfterSecond b j y (nestedPage b r a) ∧ BaseCall b y q ∧
    TailWrite b q v (nestedPage b r a) word .base

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem baseStore (h : Attached img b s u t r a word) (entry : Reached img b s u r a x word)
    (small : Cursor.wide b.limit = false) (rest : b.limit.toNat % 2^30 ≠ 0)
    (base : tailPage b = .base)
    (post : DirectMap.Resume.Post t z (Stack.addr cursorDepth + 48) (Slot.va (newPage b r a) 0) .third)
    (deep : Deeper b z w (newPage b r a)) (attached : Reattached img b w j r a word) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Vacancy.resumePC
      iprop(j.own cpu ∗ nestedPages b real r a word) baseStoreRows PTE.Write.exitPC
      iprop(∃ v : State, ⌜BaseWritten img b z v r a word⌝ ∗ v.own cpu ∗ basePages b real r a word) := by
  obtain ⟨y,read,after⟩ := afterSecond (real := real) cpu hc image (Tree.access cpu hc b rsw)
    p cov ram h entry small base post deep attached
  obtain ⟨q,call,visit⟩ := toBaseCall (rsw := rsw) (real := real) cpu hc image p cov ram attached after
  have write := writeTail (rsw := rsw) cpu hc image p cov ram small after.region
    (visit.input (GF := GF) p cov h entry small rest base post deep attached after)
  refine (read.append call).append ?_
  unfold nestedPages basePages
  apply (write.frame iprop(block (newPage b r a) 4096 (nestedTable b r a) ∗
    nestedRest b real r a word)).consequence
  · iintro ⟨Hq,Hp,Hc,Ho⟩
    iframe Hq Hc Hp Ho
  iintro ⟨⟨%v,%out,Hv,Hc⟩,Hp,Ho⟩
  iexists v
  iframe Hv Hp Hc Ho
  ipureintro
  exact ⟨w,j,y,q,deep,attached,after,visit,out⟩

theorem writeBase (elf : Kspace.Next.ImageOK img)
    (h : Attached img b s u t r a word) (entry : Reached img b s u r a x word)
    (small : Cursor.wide b.limit = false) (rest : b.limit.toNat % 2^30 ≠ 0)
    (base : tailPage b = .base)
    (post : DirectMap.Resume.Post t z (Stack.addr cursorDepth + 48) (Slot.va (newPage b r a) 0) .third) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Down.comparePC
      iprop(z.own cpu ∗ expandedPages b real r a word) baseWriteRows PTE.Write.exitPC
      iprop(∃ v : State, ⌜BaseWritten img b z v r a word⌝ ∗ v.own cpu ∗ basePages b real r a word) := by
  obtain ⟨w,read,deep⟩ := deeper (real := real) cpu hc image (Tree.access cpu hc b rsw)
    p cov ram h entry small rest base post
  have get := second (rsw := rsw) (real := real) cpu hc image p cov ram elf entry small h post deep
  have ready := (read.append get).bind
    (own := fun v : State => iprop(v.own cpu ∗ expandedPages b real r a word))
    (fun _ out => reattach (rsw := rsw) (real := real) cpu hc image p cov ram post deep out)
  exact ready.bind (own := fun j : State => iprop(j.own cpu ∗ nestedPages b real r a word))
    (fun _ held => baseStore cpu hc image p cov ram h entry small rest base post deep held)

end M0.Runtime.Kspace.Table.Boot.Linear
