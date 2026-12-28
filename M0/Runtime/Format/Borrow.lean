import M0.Runtime.Format.RootEntries
import M0.Runtime.Metadata.Borrow.Initial
import M0.Runtime.Metadata.Borrow.Link
import M0.Runtime.Metadata.Borrow.Guard.Link
import M0.Runtime.Metadata.Borrow.Acquire.Link
import M0.Runtime.Metadata.Borrow.Root.Link
import M0.Runtime.Metadata.Borrow.Walk.Link
import M0.Runtime.Metadata.Borrow.Skip.Linear
import M0.Boot.Paging.MappedBind
import M0.Boot.Paging.MappedLoop

/-! Only a full initialization reaches the page table borrower. If
the array crosses the bootstrap linear window, the live state stays
at the store that fails the replay access check. Otherwise follow the
first borrow through the linear superpage entry. -/
namespace M0.Runtime.Input
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Early M0.Mapped Format Metadata
open Node (frame)

set_option maxRecDepth 65536
set_option maxHeartbeats 5200000

def metadataPC (b : BootConfig) :=
  if Descriptor.covered b then Borrow.Walk.loadPC else Descriptor.loopPC

def walkEntry (b : BootConfig) (s t : State) : Prop :=
  if Descriptor.covered b then
    ∃ u v w y x, Borrow.Post s u ∧ Report.Word u.mem Borrow.preemptPA 4 x ∧
      Borrow.Guard.Post x u v ∧ Borrow.FirstCells v.mem ∧ Borrow.Acquire.Post v w ∧
      Borrow.Root.Post w y ∧ Borrow.Walk.Post y t
  else t = s ∧ program.step b.ram Descriptor.loopPC t = none

def metadataPost (b : BootConfig) (s t : State) : Prop :=
  if Descriptor.covered b then
    ∃ z, walkEntry b s z ∧ t = Borrow.Skip.atGap z ∧
      t.regs.get 19 = 0xffff800080201808 ∧ t.regs.get 20 = 0xffff800080202000 ∧ t.mem = z.mem
  else t = s ∧ program.step b.ram Descriptor.loopPC t = none

variable [platform : Board] [BootWindow] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw)
    {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

private theorem toWalk (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)
    {r q : RegMap} {xs ys : Bytes} {m rest : Memory} {s : State} {real : BootImage}
    (geo : Geometry.Suitable i.config) (pre : Descriptor.Resume i.config (frame q ys rest))
    (before : Borrow.FirstCells (frame r xs m).mem)
    (released : Console.Unlock.Post i.config ys m q rest)
    (read : Allocation.Has (frame q ys rest).mem Borrow.preemptPA 4)
    (post : descriptorPost i.config real (frame q ys rest) s) :
    path (GF := GF) cpu c (descriptorPC i.config) (s.own cpu)
      Console.borrowEntry (metadataPC i.config)
      iprop(∃ t : State, ⌜walkEntry i.config s t⌝ ∗ t.own cpu) := by
  unfold metadataPC walkEntry
  by_cases map : Descriptor.covered i.config
  · simp only [ite_eq_left map,i.descriptorExit geo map]
    unfold descriptorPost at post
    rw [(i.descriptorAll geo).mpr map] at post
    have p := i.plan geo
    have bank := Console.imageWithin
    unfold Console.borrowEntry
    refine (Borrow.fromDescriptors cpu hc bank p pre post).bind ?_
    intro u called
    obtain ⟨base,x,word⟩ := Borrow.atGuard p released.gp read post called
    refine (Borrow.Guard.fromBorrow cpu hc bank called base word).bind ?_
    intro v updated
    obtain ⟨gp,cells⟩ := Borrow.firstAfterGuard p before released post called updated
    refine (Borrow.Acquire.fromGuard cpu hc bank gp cells.lock cells.dismiss cells.empty).bind ?_
    intro w locked
    refine (Borrow.Root.fromInit (s := w) cpu hc bank).bind ?_
    intro y root
    apply (Borrow.Walk.fromRoot cpu hc bank post called updated locked root).consequence
    · iintro H; iexact H
    iintro ⟨%t,%walk,Ht⟩
    iexists t
    iframe Ht
    ipureintro
    exact ⟨u,v,w,y,x,called,word,updated,cells,locked,root,walk⟩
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

/-- The identity PTE is a resource of the original launch. It stays
available to the caller after the walker has read and skipped it. -/
theorem enterBorrow (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)
    {r q : RegMap} {xs ys : Bytes} {m rest : Memory} {s : State} {real : BootImage}
    (geo : Geometry.Suitable i.config) (pre : Descriptor.Resume i.config (frame q ys rest))
    (before : Borrow.FirstCells (frame r xs m).mem)
    (released : Console.Unlock.Post i.config ys m q rest)
    (read : Allocation.Has (frame q ys rest).mem Borrow.preemptPA 4)
    (post : descriptorPost i.config real (frame q ys rest) s) :
    let pte := bytesPointsTo KA.rootPageTable 8 (DFrac.own 1) (bootLeaf 0)
    path (GF := GF) cpu c (descriptorPC i.config) iprop(s.own cpu ∗ pte ∗ i.scanPool real)
      Console.borrowCode (metadataPC i.config)
      iprop(∃ t : State, ⌜metadataPost i.config s t⌝ ∗ t.own cpu ∗ pte ∗ i.scanPool real) := by
  dsimp only [Console.borrowCode]
  refine ((i.toWalk cpu hc geo pre before released read post).frame _).append ?_
  intro img ok
  iintro ⟨#Hw,Hc,Hclk,Hp,HT,⟨⟨%z,%entry,Hz⟩,Hpte,Hpool⟩,HΦ⟩
  by_cases map : Descriptor.covered i.config
  · have facts := entry
    rw [walkEntry,ite_eq_left map] at facts
    obtain ⟨_,_,_,_,_,_,_,_,_,_,root,walk⟩ := facts
    have step := Borrow.Skip.fromWalk cpu hc Console.imageWithin root walk img ok
    have scan := Borrow.Skip.toLinear cpu hc Console.imageWithin root walk
    have leaf := Borrow.Skip.throughLinear cpu hc Console.imageWithin root walk
    have loop := scan.reuse (leaf.frame _) img ok
    have endPage := Borrow.Skip.gap root walk
    simp only [metadataPC,metadataPost,scanPool,ite_eq_left map] at *
    iapply step
    iframe Hw Hc Hclk Hp HT Hz Hpte
    unfold resumeAt at loop ⊢
    iintro Hc Hclk Hp HT ⟨Hz,Hpte⟩
    icases Hpool with ⟨Hwords,Hpool⟩
    iapply loop
    iframe Hw Hc Hclk Hp HT Hz Hwords
    iintro Hc Hclk Hp HT ⟨Hz,Hwords⟩
    iapply HΦ $$ Hc Hclk Hp HT
    iexists Borrow.Skip.atGap z
    iframe Hz Hpte Hwords Hpool
    ipureintro
    exact ⟨z,entry,rfl,endPage⟩
  rw [walkEntry,ite_eq_right map] at entry
  unfold resumeAt
  iapply HΦ $$ Hc Hclk Hp HT
  iexists z
  iframe Hz Hpte Hpool
  ipureintro
  rw [metadataPost,ite_eq_right map]
  exact entry

end M0.Runtime.Input
