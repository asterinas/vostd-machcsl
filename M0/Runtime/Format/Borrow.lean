import M0.Runtime.Format.RootEntries
import M0.Runtime.Format.DescriptorResume
import M0.Runtime.Metadata.Borrow.Link
import M0.Runtime.Metadata.Borrow.Guard.Link
import M0.Runtime.Metadata.Borrow.Acquire.Link
import M0.Runtime.Metadata.Borrow.Root.Link
import M0.Runtime.Metadata.Borrow.Writeback.Link
import M0.Runtime.Metadata.Borrow.Publish.Preserve
import M0.Runtime.Metadata.Borrow.Publish.Link
import M0.Boot.Paging.MappedBind
import M0.Boot.Paging.MappedLoop

/-! Only a full initialization reaches the page table borrower. If
the array crosses the bootstrap linear window, the live state stays
at the store that fails the replay access check. Otherwise follow the
first borrow through publication of the root after the recursive walk. -/
namespace M0.Runtime.Input
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Early M0.Mapped Format Metadata
open Node (frame)

set_option maxRecDepth 65536
set_option maxHeartbeats 5200000

private def rootPC (b : BootConfig) :=
  if Descriptor.covered b then Borrow.Root.dfsPC else Descriptor.loopPC

def metadataPC (b : BootConfig) :=
  if Descriptor.covered b then Borrow.Publish.exitPC else Descriptor.loopPC

def walkEntry (b : BootConfig) (s t : State) : Prop :=
  if Descriptor.covered b then
    ∃ u v w x, Borrow.Post s u ∧ Report.Word u.mem Borrow.preemptPA 4 x ∧
      Borrow.Guard.Post x u v ∧ Borrow.FirstCells v.mem ∧ Borrow.Acquire.Post v w ∧
      Borrow.Root.Post w t
  else t = s ∧ program.step b.ram Descriptor.loopPC t = none

def metadataPost (b : BootConfig) (s t : State) : Prop :=
  if Descriptor.covered b then
    ∃ y x, walkEntry b s y ∧ Borrow.Writeback.Post y x ∧ Borrow.Publish.Post x t KA.rootPageTable
  else t = s ∧ program.step b.ram Descriptor.loopPC t = none

variable [platform : Board] [BootWindow] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw)
    {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

/-- Only the complete branch has executed both PTE stores. -/
def metadataToken (b : BootConfig) (cpu : CPU) : IProp GF :=
  if Descriptor.covered b then Pointer.hold cpu Pointer.bothDone else T cpu

/-- Subsequent instructions can use the same mapped execution rules
on either branch, with the exact PTE contents left by that branch. -/
theorem metadataAccess (b : BootConfig) (cpu : CPU) {c : MConf}
    (hc : Config (GF := GF) c) : Access cpu c (metadataToken (GF := GF) b cpu) := by
  unfold metadataToken
  split
  · exact Pointer.access cpu hc Pointer.bothDone
  exact Access.boot cpu hc

private theorem toRoot (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)
    {q : RegMap} {ys : Bytes} {rest : Memory} {s : State} {real : BootImage}
    (geo : Geometry.Suitable i.config)
    (ready : Console.DescriptorReady i.config (frame q ys rest))
    (post : descriptorPost i.config real (frame q ys rest) s) :
    path (GF := GF) cpu c (descriptorPC i.config) (s.own cpu)
      Console.borrowEntry (rootPC i.config)
      iprop(∃ t : State, ⌜walkEntry i.config s t⌝ ∗ t.own cpu) := by
  unfold rootPC walkEntry
  by_cases map : Descriptor.covered i.config
  · simp only [ite_eq_left map,i.descriptorExit geo map]
    unfold descriptorPost at post
    rw [(i.descriptorAll geo).mpr map] at post
    have p := i.plan geo
    have bank := Console.imageWithin
    unfold Console.borrowEntry
    refine (Borrow.fromDescriptors cpu hc bank p ready.resume post).bind ?_
    intro u called
    obtain ⟨base,x,word⟩ := Borrow.atGuard p ready.gp ready.read post called
    refine (Borrow.Guard.fromBorrow cpu hc bank called base word).bind ?_
    intro v updated
    obtain ⟨gp,cells⟩ := Borrow.firstAfterGuard p ready.cells ready.gp post called updated
    refine (Borrow.Acquire.fromGuard cpu hc bank gp cells.lock cells.dismiss cells.empty).bind ?_
    intro w locked
    apply (Borrow.Root.fromInit (s := w) cpu hc bank).consequence
    · iintro H; iexact H
    iintro ⟨%t,%root,Ht⟩
    iexists t
    iframe Ht
    ipureintro
    exact ⟨u,v,w,x,called,word,updated,cells,locked,root⟩
  obtain ⟨atStore,blocked⟩ := i.descriptorBlocked geo map post
  simp only [atStore,ite_eq_right map]
  have skip := (Mapped.done (GF := GF) cpu c Descriptor.loopPC (s.own cpu)).skipSuffix
    Console.borrowEntry
  apply skip.consequence
  · iintro H; iexact H
  iintro H
  iexists s
  iframe H
  ipureintro
  exact ⟨rfl,blocked⟩

/-- The active translations and the empty PTE ranges belong to the
launch. The recursive walk returns each resource to the continuation. -/
theorem enterBorrow (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)
    {q : RegMap} {ys : Bytes} {rest : Memory} {s : State} {real : BootImage}
    (geo : Geometry.Suitable i.config)
    (ready : Console.DescriptorReady i.config (frame q ys rest))
    (post : descriptorPost i.config real (frame q ys rest) s) :
    let pte := bytesPointsTo KA.rootPageTable 8 (DFrac.own 1) (bootLeaf 0)
    Binary.transition phys (T cpu) (metadataToken (GF := GF) i.config cpu) cpu c
      (descriptorPC i.config) iprop(s.own cpu ∗ pte ∗ i.scanPool real)
      Console.borrowCode (metadataPC i.config)
      iprop(∃ t : State, ⌜metadataPost i.config s t⌝ ∗ t.own cpu ∗ pte ∗ i.scanPool real) := by
  dsimp only [Console.borrowCode]
  intro img ok
  rw [Binary.codeOK_append,Bool.and_eq_true] at ok
  have start := i.toRoot cpu hc geo ready post img ok.1
  unfold resumeAt at start
  unfold Binary.resumeAt
  iintro ⟨Hcode,Hc,Hclk,Hp,HT,⟨Hs,Hpte,Hpool⟩,HΦ⟩
  icases windows_append img Console.borrowEntry (Borrow.Writeback.allRows ++ Borrow.Publish.rows) $$ Hcode with ⟨Hentry,Hw⟩
  iapply start
  iframe Hentry Hc Hclk Hp HT Hs
  iintro Hc Hclk Hp HT ⟨%y,%entry,Hy⟩
  by_cases map : Descriptor.covered i.config
  · have facts := entry
    rw [walkEntry,ite_eq_left map] at facts
    obtain ⟨_,_,_,_,called,_,updated,_,locked,root⟩ := facts
    unfold descriptorPost at post
    rw [(i.descriptorAll geo).mpr map] at post
    obtain ⟨ptr,stack⟩ := Borrow.Walk.rootStack post called updated locked root
    have payload := Borrow.availableAfterGuard ready.payload post called updated
    have code := ok.2
    rw [Binary.codeOK_append,Bool.and_eq_true] at code
    have run := Borrow.Writeback.valid cpu hc Console.imageWithin root ptr stack img code.1
    dsimp only [Borrow.Writeback.contract] at run
    unfold Binary.resumeAt Borrow.Traversal.tables Borrow.Writeback.lastEntry at run
    simp only [rootPC,metadataPC,metadataToken,scanPool,ite_eq_left map] at *
    icases Hpool with ⟨Hranges,Hlast,Hfree⟩
    icases windows_append img Borrow.Writeback.allRows Borrow.Publish.rows $$ Hw with ⟨Hw,Hpub⟩
    iapply run
    iframe Hw Hc Hclk Hp HT Hy Hpte Hranges Hlast
    iintro Hc Hclk Hp HT ⟨%x,%walk,Hx,⟨Hpte,Hranges⟩,Hlast⟩
    have available := Borrow.Publish.afterWriteback locked root walk payload
    have publish := Borrow.Publish.valid cpu hc Console.imageWithin
      (Pointer.access cpu hc Pointer.bothDone) available img code.2
    dsimp only [Borrow.Publish.contract] at publish
    unfold Binary.resumeAt at publish
    iapply publish
    iframe Hpub Hc Hclk Hp HT Hx
    iintro Hc Hclk Hp HT ⟨%t,%published,Ht⟩
    iapply HΦ $$ Hc Hclk Hp HT
    iexists t
    iframe Ht Hpte Hranges Hlast Hfree
    ipureintro
    rw [metadataPost,ite_eq_left map]
    exact ⟨y,x,entry,walk,published⟩
  rw [walkEntry,ite_eq_right map] at entry
  simp only [rootPC,metadataPC,metadataToken,ite_eq_right map] at *
  iapply HΦ $$ Hc Hclk Hp HT
  iexists y
  iframe Hy Hpte Hpool
  ipureintro
  rw [metadataPost,ite_eq_right map]
  exact entry

end M0.Runtime.Input
