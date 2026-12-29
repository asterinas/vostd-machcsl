import M0.Runtime.Format.RootEntries
import M0.Runtime.Format.DescriptorResume
import M0.Runtime.Metadata.Borrow.Link
import M0.Runtime.Metadata.Borrow.Guard.Link
import M0.Runtime.Metadata.Borrow.Acquire.Link
import M0.Runtime.Metadata.Borrow.Root.Link
import M0.Runtime.Metadata.Borrow.Writeback.Link
import M0.Runtime.Metadata.Borrow.Publish.Preserve
import M0.Runtime.Metadata.Borrow.Publish.Available
import M0.Runtime.Metadata.Borrow.Publish.Link
import M0.Runtime.Metadata.Borrow.Resume.Link
import M0.Runtime.Metadata.Borrow.Mapping.Outcome
import M0.Runtime.Metadata.Borrow.Leave.Link
import M0.Runtime.Format.MappingCode
import M0.Boot.Paging.MappedBind
import M0.Boot.Paging.MappedLoop

/-! Only a full initialization reaches the page table borrower. If
the array crosses the bootstrap linear window, the live state stays
at the store that fails the replay access check. Otherwise follow the
first borrow through the entire mapping loop, including allocation failure. -/
namespace M0.Runtime.Input
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Early M0.Mapped Format Metadata
open Node (frame)

set_option maxRecDepth 65536
set_option maxHeartbeats 5200000

private def rootPC (b : BootConfig) :=
  if Descriptor.covered b then Borrow.Root.dfsPC else Descriptor.loopPC

def afterMap (b : BootConfig) :=
  if Borrow.Mapping.dest b = Borrow.Leaf.done then Borrow.returnPC else Borrow.Mapping.dest b

def borrowPC (b : BootConfig) :=
  if Descriptor.covered b then afterMap b else Descriptor.loopPC

def entered (s t : State) (n : BitVec 32) : Prop :=
  ∃ u v w, Borrow.Post s u ∧ Report.Word u.mem Borrow.preemptPA 4 n ∧
    Borrow.Guard.Post n u v ∧ Borrow.FirstCells v.mem ∧ Borrow.Acquire.Post v w ∧
    Borrow.Root.Post w t

def walkEntry (b : BootConfig) (s t : State) : Prop :=
  if Descriptor.covered b then ∃ n, entered s t n
  else t = s ∧ program.step b.ram Descriptor.loopPC t = none

def returnPost (b : BootConfig) (s : State) (n : BitVec 32) (q t : State) : Prop :=
  if Borrow.Mapping.dest b = Borrow.Leaf.done then Borrow.Leave.Post s.regs n q t else t = q

def borrowPost (b : BootConfig) (s t : State) (r : FreeRAM) (tree : Borrow.Tree.Model) : Prop :=
  if Descriptor.covered b then
    ∃ n y x z w q, entered s y n ∧ Borrow.Writeback.Post y x ∧ Borrow.Publish.Post x z KA.rootPageTable ∧
      Borrow.Captured.Args b z ∧ Borrow.Resume.Post b z w ∧ Borrow.Mapping.Post b w r tree q ∧
      returnPost b s n q t
  else t = s ∧ program.step b.ram Descriptor.loopPC t = none

variable [platform : Board] [BootWindow] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw)
    {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

/-- The residual RAM excludes every table page installed by the mapping
loop. The remaining L3 slot is outside the new subtree. -/
def borrowPool (real : BootImage) (r : FreeRAM) (tree : Borrow.Tree.Model) : IProp GF :=
  if Descriptor.covered i.config then iprop(
    bytesPointsTo (KA.bootL3+0xff8) 8 (DFrac.own 1) 0 ∗ Borrow.Mapping.resources real r tree)
  else i.scanPool real

/-- Only the complete descriptor array reaches the two DFS stores. -/
def borrowToken (b : BootConfig) (cpu : CPU) : IProp GF :=
  if Descriptor.covered b then Pointer.hold cpu Pointer.bothDone else T cpu

/-- Subsequent instructions can use the same mapped execution rules
on either branch, with the exact PTE contents left by that branch. -/
theorem borrowAccess (b : BootConfig) (cpu : CPU) {c : MConf}
    (hc : Config (GF := GF) c) : Access cpu c (borrowToken (GF := GF) b cpu) := by
  unfold borrowToken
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
    exact ⟨x,u,v,w,called,word,updated,cells,locked,root⟩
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
    (post : descriptorPost i.config real (frame q ys rest) s)
    (supply : Borrow.Captured.Supply i.config (Pools.Cursors.afterMetadata i.config) i.scanRAM) :
    let pte := bytesPointsTo KA.rootPageTable 8 (DFrac.own 1) (bootLeaf 0)
    Binary.transition phys (T cpu) (borrowToken (GF := GF) i.config cpu) cpu c
      (descriptorPC i.config) iprop(s.own cpu ∗ pte ∗ i.scanPool real)
      Console.throughBorrow (borrowPC i.config)
      iprop(∃ t r tree, ⌜borrowPost i.config s t r tree⌝ ∗
        t.own cpu ∗ pte ∗ i.borrowPool real r tree) := by
  dsimp only
  intro img allOK
  rw [Console.throughBorrow,Binary.codeOK_append,Bool.and_eq_true,
    Binary.codeOK_append,Bool.and_eq_true] at allOK
  have ok := allOK.1
  dsimp only [Console.borrowCode,Console.afterWalk] at ok
  rw [Binary.codeOK_append,Bool.and_eq_true] at ok
  have start := i.toRoot cpu hc geo ready post img ok.1
  unfold resumeAt at start
  unfold Binary.resumeAt
  iintro ⟨Hcode,Hc,Hclk,Hp,HT,⟨Hs,Hpte,Hpool⟩,HΦ⟩
  unfold Console.throughBorrow
  icases windows_append img Console.borrowCode (Borrow.Mapping.rows ++ Borrow.Leave.rows) $$ Hcode with ⟨Hcode,Hextra⟩
  icases windows_append img Borrow.Mapping.rows Borrow.Leave.rows $$ Hextra with ⟨Hmap,Hleave⟩
  unfold Console.borrowCode Console.afterWalk
  icases windows_append img Console.borrowEntry (Borrow.Writeback.allRows ++ (Borrow.Publish.rows ++ Borrow.Resume.rows)) $$ Hcode with ⟨Hentry,Hw⟩
  iapply start
  iframe Hentry Hc Hclk Hp HT Hs
  iintro Hc Hclk Hp HT ⟨%y,%entry,Hy⟩
  by_cases map : Descriptor.covered i.config
  · rw [walkEntry,ite_eq_left map] at entry
    obtain ⟨n,acquired⟩ := entry
    have facts := acquired
    obtain ⟨_,_,_,called,_,updated,cells,locked,root⟩ := facts
    unfold descriptorPost at post
    rw [(i.descriptorAll geo).mpr map] at post
    obtain ⟨ptr,stack⟩ := Borrow.Walk.rootStack post called updated locked root
    have payload := Borrow.availableAfterGuard ready.payload post called updated
    have code := ok.2
    rw [Binary.codeOK_append,Bool.and_eq_true] at code
    have run := Borrow.Writeback.valid cpu hc Console.imageWithin root ptr stack img code.1
    dsimp only [Borrow.Writeback.contract] at run
    unfold Binary.resumeAt Borrow.Traversal.tables Borrow.Writeback.lastEntry at run
    simp only [rootPC,borrowPC,borrowToken,borrowPool,scanPool,ite_eq_left map] at *
    icases Hpool with ⟨Hranges,Hlast,Hfree⟩
    icases windows_append img Borrow.Writeback.allRows (Borrow.Publish.rows ++ Borrow.Resume.rows) $$ Hw with ⟨Hw,Hafter⟩
    icases windows_append img Borrow.Publish.rows Borrow.Resume.rows $$ Hafter with ⟨Hpub,Hrest⟩
    iapply run
    iframe Hw Hc Hclk Hp HT Hy Hpte Hranges Hlast
    iintro Hc Hclk Hp HT ⟨%x,%walk,Hx,⟨Hpte,Hranges⟩,Hlast⟩
    have available := Borrow.Publish.afterWriteback locked root walk payload
    have access := Pointer.access cpu hc Pointer.bothDone
    have remaining := code.2
    rw [Binary.codeOK_append,Bool.and_eq_true] at remaining
    have publish := Borrow.Publish.valid cpu hc Console.imageWithin access available img remaining.1
    dsimp only [Borrow.Publish.contract] at publish
    unfold Binary.resumeAt at publish
    iapply publish
    iframe Hpub Hc Hclk Hp HT Hx
    iintro Hc Hclk Hp HT ⟨%z,%published,Hz⟩
    have args := Borrow.Captured.afterPublish (i.plan geo) ready.resume ready.gp post
      called updated cells locked root walk available published
    have resume := Borrow.Resume.valid cpu hc Console.imageWithin access
      (i.plan geo) map args img remaining.2
    dsimp only [Borrow.Resume.contract] at resume
    unfold Binary.resumeAt at resume
    iapply resume
    iframe Hrest Hc Hclk Hp HT Hz Hranges
    iintro Hc Hclk Hp HT ⟨%w,%lookup,Hw,Hranges⟩
    have ext := ready.extensions.afterPublish (i.plan geo) ready.gp post called updated
      locked root walk published
    have mapped := Borrow.Mapping.valid (b := i.config) cpu hc Console.imageWithin i.supported.bank access
      (i.plan geo) map args lookup supply (ext.keep (lookup.footprint args)) real img allOK.2.1
    dsimp only [Borrow.Mapping.contract] at mapped
    unfold Binary.resumeAt at mapped
    iapply mapped
    iframe Hmap Hc Hclk Hp HT Hw Hranges Hfree
    iintro Hc Hclk Hp HT ⟨%t,%r,%tree,%result,Ht,Htree⟩
    by_cases finish : Borrow.Mapping.dest i.config = Borrow.Leaf.done
    · obtain ⟨_,_,_,stored,_,_⟩ := result.finished finish
      obtain ⟨_,live,leaf⟩ := stored.state
      have wrote := result
      obtain ⟨_,_,reached⟩ := wrote
      have tail := Borrow.Leave.ready called updated locked root walk published args lookup
        reached.writes (Borrow.Next.afterLeaf live leaf)
      have leave := Borrow.Leave.valid cpu hc Console.imageWithin access tail img allOK.2.2
      dsimp only [Borrow.Leave.contract] at leave
      unfold Binary.resumeAt at leave
      simp only [afterMap,finish,ite_true]
      iapply leave
      iframe Hleave Hc Hclk Hp HT Ht
      iintro Hc Hclk Hp HT ⟨%out,%returned,Hout⟩
      iapply HΦ $$ Hc Hclk Hp HT
      iexists out, r, tree
      iframe Hout Hpte Hlast Htree
      ipureintro
      rw [borrowPost,ite_eq_left map]
      exact ⟨n,y,x,z,w,t,acquired,walk,published,args,lookup,result,by rw [returnPost,ite_eq_left finish]; exact returned⟩
    simp only [afterMap,ite_eq_right finish] at *
    iapply HΦ $$ Hc Hclk Hp HT
    iexists t, r, tree
    iframe Ht Hpte Hlast Htree
    ipureintro
    rw [borrowPost,ite_eq_left map]
    exact ⟨n,y,x,z,w,t,acquired,walk,published,args,lookup,result,by simp [returnPost,finish]⟩
  rw [walkEntry,ite_eq_right map] at entry
  simp only [rootPC,borrowPC,borrowToken,borrowPool,ite_eq_right map] at *
  iapply HΦ $$ Hc Hclk Hp HT
  iexists y, i.descriptorPool, none
  iframe Hy Hpte Hpool
  ipureintro
  rw [borrowPost,ite_eq_right map]
  exact entry

end M0.Runtime.Input
