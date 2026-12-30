import M0.Runtime.Kspace.Table.Boot.Linear.Release
import M0.Runtime.Kspace.Table.DirectMap.Release.Link

/-! Discharge the live guard using the same physical child that was
filled by the iterator. The root and all remaining pages stay framed. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
open DirectMap

variable {b : BootConfig} {s t u v : State} {a word : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32} {real : BootImage}

def releaseRows := Drop.rows ++ Release.rows

structure Returned (b : BootConfig) (s t : State) (a word : PAddr) : Prop extends
    Released b t a word where
  trace : ∃ u, Drop.Post s u cursorDepth (a+4096) b.limit ∧ Dropped b u a word ∧
    Release.Post b u t (a+4096) cursorDepth (Cursor.Dfs.slice b.limit)

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem toReturn (h : Reached img b s t r a x word) (small : Cursor.wide b.limit = false)
    (zero : b.limit.toNat % 2^30 = 0) :
    ∃ z, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Loop.finishedPC
      iprop(t.own cpu ∗ pages b real r a word) releaseRows Drop.returnPC
      iprop(z.own cpu ∗ pages b real r a word) ∧ Returned b t z a word := by
  obtain ⟨v,call,post⟩ := Drop.run cpu hc image (Tree.access cpu hc b rsw) (h.drop zero)
  have dropped := h.dropped p post
  obtain ⟨z,path,out⟩ := Release.run (rsw := rsw) cpu hc image p cov ram
    (dropped.ready (Cursor.Range.ofPlan p cov) small zero)
  rw [dropped.args.link,show jumpPc Drop.returnPC = Drop.returnPC by decide +kernel] at path
  refine ⟨z,?_,dropped.released p out,v,post,dropped,out⟩
  apply (call.frame _).append
  unfold pages
  apply (path.frame iprop(block a 4096 (result b r a).page ∗
    Cursor.Pages.other real (result b r a).cache (a+4096))).consequence
  · iintro ⟨Hv,Hpage,Hchild,Hrest⟩
    iframe Hv Hpage Hchild Hrest
  iintro ⟨⟨Hz,Hchild⟩,Hpage,Hrest⟩
  iframe Hz Hpage Hchild Hrest

end M0.Runtime.Kspace.Table.Boot.Linear
