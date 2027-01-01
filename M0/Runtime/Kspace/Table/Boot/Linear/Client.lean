import M0.Runtime.Kspace.Table.Boot.GP
import M0.Runtime.Kspace.Table.Boot.Linear.Link
import M0.Runtime.Kspace.Table.Boot.Linear.Leaf
import M0.Runtime.Kspace.Table.Boot.Linear.Tail
import M0.Runtime.Kspace.Table.Boot.Loop
import M0.Runtime.Kspace.Table.Boot.ISA

/-! Establish the iterator invariant from the first live store. The
root and other pages remain framed for every subsequent iteration. -/
namespace M0.Runtime.Kspace.Table.Boot
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 3600000

variable {img : Image} {b : BootConfig} {s t u : State} {r : FreeRAM}
    {a word : PAddr} {x : BitVec 32} {real : BootImage}

theorem FirstMapping.linear (h : FirstMapping img b s t r a x word) (p : Plan b)
    (cov : Descriptor.covered b) (small : Cursor.wide b.limit = false)
    (isa : DirectMap.PTE.Encode.ISA s.mem word) :
    Linear.Ready s.mem b t a word 1 KA.cpuLocal := by
  obtain ⟨seen,_,_,_,post,fin⟩ := h.install small
  obtain ⟨_,region,_⟩ := seen.vacant p cov small
  obtain ⟨_,⟨_,_,_,closed,_⟩,_⟩ := seen.edits small
  obtain ⟨held,parent,child,_⟩ := h.fields p cov small
  have slot := fin.rootSlot post p held.frame (seen.rootSlot p small held.frame)
  refine ⟨(fin.gp post).trans seen.gp,
    ⟨closed.frame,slot,region,h.cursor p cov small,held,parent,child,h.isa p cov small isa,
      (fun diff node => fin.sibling post p held.frame diff node),
      fun away pages => fin.localPages post p (seen.firstFrame p cov small) away pages,?_⟩,
    h.loopReady small⟩
  intro elf ro q k hit
  obtain ⟨lo,hi⟩ : initRoPA.toNat ≤ q.toNat ∧ q.toNat+k ≤ initRoPA.toNat + initRoSize :=
    View.inside_iff.mpr hit
  exact h.keep p cov small (ro hit) (Nat.le_trans (by decide +kernel) lo)
    (Nat.le_trans hi (by decide +kernel))

def Linear.Result (img : Image) (b : BootConfig) (s t : State) (r : FreeRAM) (a : PAddr)
    (x : BitVec 32) (word : PAddr) :=
  (∃ u, FirstMapping img b s u r a x word ∧ DirectMap.savedBounds t = DirectMap.savedBounds u) ∧
    Linear.Done s.mem b t a word KA.cpuLocal

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b)
    (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)

def Linear.pages (b : BootConfig) (real : BootImage) (r : FreeRAM) (a word : PAddr) : IProp GF :=
  iprop(block a 4096 (result b r a).page ∗ block (a+4096) 4096 (Linear.table word (Linear.count b)) ∗
    Cursor.Pages.other real (result b r a).cache (a+4096))

include hc image p cov ram

theorem Linear.complete (h : FirstMapping img b s u r a x word)
    (small : Cursor.wide b.limit = false) (isa : DirectMap.PTE.Encode.ISA s.mem word) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg DirectMap.returnPC
      iprop(u.own cpu ∗ mappedPage b real r a word) Linear.rows (Linear.terminal b)
      iprop(∃ t : State, ⌜Linear.Result img b s t r a x word⌝ ∗
        t.own cpu ∗ Linear.pages b real r a word) := by
  have path := Linear.run (rsw := rsw) cpu hc image p cov ram small (h.linear p cov small isa)
    (Nat.le_trans (by decide) (Linear.atLeastTwo p))
  rw [show Linear.table word 1 = leafPage word from rfl] at path
  unfold Linear.pages mappedPage
  apply (path.frame iprop(block a 4096 (result b r a).page ∗
    Cursor.Pages.other real (result b r a).cache (a+4096))).consequence
  · iintro ⟨Hu,Hpage,Hchild,Hrest⟩
    iframe Hu Hpage Hchild Hrest
  iintro ⟨⟨%t,%done,Ht,Hchild⟩,Hpage,Hrest⟩
  iexists t
  iframe Ht Hchild Hpage Hrest
  ipureintro
  exact ⟨⟨u,h,done.2⟩,done.1⟩

end M0.Runtime.Kspace.Table.Boot
