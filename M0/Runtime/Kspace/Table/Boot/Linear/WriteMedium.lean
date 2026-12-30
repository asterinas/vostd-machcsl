import M0.Runtime.Kspace.Table.Boot.Linear.LeafInput
import M0.Runtime.Kspace.Table.Boot.Linear.TailWrite

/-! Read the level-two slot twice, first in map and again in
replace_cur_entry. The sole table store is made by Entry::replace. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 3200000

variable {b : BootConfig} {s t u v z w : State} {a word child : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32} {real : BootImage}

def mediumWriteRows := (mediumRows ++ Replace.rows) ++ Install.Insert.rows

theorem mediumWriteIncluded : mediumWriteRows ⊆ rows := by
  intro row hit
  rcases List.mem_append.mp hit with before | write
  · exact (List.mem_append.mp before).elim (fun h => mediumIncluded h) (fun h => leafRowsIncluded h)
  exact insertIncluded write

structure MediumWritten (b : BootConfig) (z v : State) (child word : PAddr) : Prop where
  trace : ∃ w y, Medium b z w child ∧ LeafCall b w y ∧
    TailWrite b y v child word (.large .second)

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem writeMedium (h : Attached img b s u t r a word) (entry : Reached img b s u r a x word)
    (small : Cursor.wide b.limit = false) (rest : b.limit.toNat % 2^30 ≠ 0)
    (large : tailPage b = .large .second)
    (post : DirectMap.Resume.Post t z (Stack.addr cursorDepth + 48) (Slot.va (newPage b r a) 0) .third) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Check.entry
      iprop(z.own cpu ∗ expandedPages b real r a word) mediumWriteRows PTE.Write.exitPC
      iprop(∃ v : State, ⌜MediumWritten b z v (newPage b r a) word⌝ ∗
        v.own cpu ∗ mediumPages b real r a word) := by
  obtain ⟨w,read,args⟩ := medium (real := real) cpu hc image (Tree.access cpu hc b rsw) p cov ram
    h entry small rest large post
  obtain ⟨y,call,visit⟩ := toLeafCall (rsw := rsw) (real := real) cpu hc image p cov ram
    h entry small post args
  have write := writeTail (rsw := rsw) cpu hc image p cov ram small args.region
    (visit.input (GF := GF) p cov h entry small rest large post args)
  refine (read.append call).append ?_
  unfold expandedPages pair mediumPages
  apply (write.frame iprop(block (a+4096) 4096 (extended b r a word) ∗
    otherPages b real r a)).consequence
  · iintro ⟨Hy,⟨Hp,Hc⟩,Ho⟩
    iframe Hy Hc Hp Ho
  iintro ⟨⟨%v,%out,Hv,Hc⟩,Hp,Ho⟩
  iexists v
  iframe Hv Hp Hc Ho
  ipureintro
  exact ⟨w,y,args,visit,out⟩

end M0.Runtime.Kspace.Table.Boot.Linear
