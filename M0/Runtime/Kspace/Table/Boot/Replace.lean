import M0.Runtime.Kspace.Table.Boot.Count
import M0.Runtime.Kspace.Table.DirectMap.Replace.Link

/-! On the vacant path, the caller reuses the same child it inspected.
The second PTE read, the old word passed by reference and the slot index
all come from the lock and the page resources of the first access. -/
namespace M0.Runtime.Kspace.Table.Boot
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {img : Image} {b : BootConfig} {s t u : State} {r : FreeRAM}
    {a : PAddr} {x : BitVec 32} {real : BootImage}

def Replacing (img : Image) (b : BootConfig) (t : State) (r : FreeRAM) (a : PAddr)
    (x : BitVec 32) :=
  ∃ s, Inspected img b s r a x ∧ Replace.Post s t (a+4096) cursorDepth b.limit 0

theorem Inspected.vacant (h : Inspected img b s r a x) (p : Plan b)
    (cov : Descriptor.covered b) (small : Cursor.wide b.limit = false) :
    Replace.Ready s (a+4096) cursorDepth b.limit ∧
    Memset.Region b.ram (a+4096) 4096 ∧ (a+4096) ∈ (result b r a).cache.used := by
  obtain ⟨_,atMap,post⟩ := h
  obtain ⟨frame,lookup⟩ := atMap.lookup p cov
  simp only [scanTable,Cursor.Find.chosen,DirectMap.Check.Lookup,small,Bool.false_eq_true,
    ↓reduceIte] at frame lookup
  exact ⟨Replace.fromInitial cursorRoom (by decide +kernel) small post frame.aligned, lookup⟩

theorem Replacing.arguments (h : Replacing img b t r a x) (p : Plan b)
    (cov : Descriptor.covered b) (small : Cursor.wide b.limit = false) :
    Cursor.Lock.Held b t.mem (a+4096) b.limit ∧ DirectMap.Enter.Request t.mem cursorDepth b.limit ∧
    Replace.Pass.Record t.mem (Replace.depth cursorDepth) (DirectMap.Check.guardVA b.limit cursorDepth)
      0 (Table.Enter.ord 0) := by
  obtain ⟨_,inspected,post⟩ := h
  have guard := inspected.held p cov
  rw [scanTable,Cursor.Find.chosen,small] at guard
  obtain ⟨_,_,call⟩ := inspected
  refine ⟨post.held p cursorRoom guard,post.request cursorRoom call.request,?_⟩
  simpa only [DirectMap.Check.idx,small,Bool.false_eq_true,↓reduceIte] using post.record

/-- The receiver holds an empty child. Its parent's occupied count
is still 256. These facts concern descriptor memory, separately
from the two zero PTE reads in the page itself. -/
theorem Replacing.headers (h : Replacing img b t r a x) (p : Plan b)
    (cov : Descriptor.covered b) (small : Cursor.wide b.limit = false) :
    Report.Word t.mem (Slot.pa b a 0) 2 256 ∧
    Report.Word t.mem (Slot.pa b (a+4096) 0) 4 (AllocEntry.Claimed.data 4) := by
  obtain ⟨s,prior,post⟩ := h
  obtain ⟨_,⟨_,_,_,closed,_⟩,_⟩ := prior.edits small
  have above {q : PAddr} (f : Slot.Frame b q) :
      initStackPA.toNat + (cursorDepth-160) ≤ (Slot.pa b q 0).toNat :=
    Nat.le_trans (by decide +kernel : initStackPA.toNat + (cursorDepth-160) ≤
        initStackPA.toNat + initStackSize)
      (Nat.le_trans Cursor.Dfs.Root.stackBelow (f.afterDataAt p 0 (by decide)))
  exact ⟨post.keep cursorRoom (prior.rootCount p cov small) (above closed.frame),
    post.keep cursorRoom (prior.header p cov small) (above (prior.firstFrame p cov small))⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b)
    (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem replace (h : Inspected img b s r a x) (yes : enough b = true)
    (small : Cursor.wide b.limit = false) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (boundaryPC b)
      iprop(s.own cpu ∗ remaining b real r a) Replace.rows KA.pteReplace
      iprop(∃ t : State, ⌜Replace.Post s t (a+4096) cursorDepth b.limit 0⌝ ∗
        t.own cpu ∗ remaining b real r a) := by
  obtain ⟨ready,region,hit⟩ := h.vacant p cov small
  obtain ⟨t,path,post⟩ := Replace.cached cpu hc image (Tree.access cpu hc b rsw) ram
    ready region hit real
  rw [remaining,ite_eq_left yes,boundaryPC,DirectMap.Branch.target,small]
  apply (path.frame (block a 4096 (result b r a).page)).consequence
  · iintro ⟨Hs,Hpage,Hcache⟩
    iframe Hs Hpage Hcache
  iintro ⟨⟨Ht,Hcache⟩,Hpage⟩
  iexists t
  iframe Ht Hpage Hcache
  ipureintro
  exact post

end M0.Runtime.Kspace.Table.Boot
