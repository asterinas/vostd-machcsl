import M0.Runtime.Format.Borrow
import M0.Runtime.Metadata.Borrow.Mapping.Spent
import M0.Runtime.Metadata.Borrow.Slot.Link
import M0.Runtime.Metadata.Borrow.Slot.Preserve
import M0.Runtime.Metadata.Mark.Loop.Link
import M0.Runtime.FrameAllocator.FirstLog.Link
import M0.Runtime.Metadata.Scan.Candidates

/-! Publish the range tracked by the frame metadata. Save both
consumed physical intervals, remove the descriptor array itself and
initialize every remaining interval. On success, the translation token
now owns the live table, including any hardware A/D updates. -/
namespace M0.Runtime.Input
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Early M0.Mapped Format Metadata
open Metadata.Borrow
open Node (frame)
set_option maxRecDepth 65536
set_option maxHeartbeats 4800000

def mappedAll (b : BootConfig) : Prop :=
  Descriptor.covered b ∧ Mapping.dest b = Borrow.Leaf.done

instance (b : BootConfig) : Decidable (mappedAll b) := by unfold mappedAll; infer_instance

def inventory (b : BootConfig) := Scan.model b (Mapping.remaining b)

def metadataPC (b : BootConfig) :=
  if mappedAll b then KA.fmtWrite else borrowPC b

structure Used (b : BootConfig) (s t : State) (r : FreeRAM) : Prop where
  supply : Borrow.Captured.Supply b (Mapping.remaining b) r
  pages : Pools.Cursors.Progress (Pools.Cursors.afterMetadata b) (Mapping.remaining b)
    (Mapping.demand b * 4096)
  history : ∃ u v w, Track.Post s u (Track.region b) ∧
    Snapshot.Post u v b (Mapping.remaining b).low.tail (Mapping.remaining b).high.tail ∧
    Inventory.Completed b (Mapping.remaining b) v w ∧
    Mark.Loop.Complete b (Mapping.remaining b) w t

theorem hasInterval {b : BootConfig} {r : FreeRAM} (p : Allocation.Plan b)
    (supply : Captured.Supply b (Mapping.remaining b) r)
    (pages : Pools.Cursors.Progress (Pools.Cursors.afterMetadata b) (Mapping.remaining b)
      (Mapping.demand b * 4096)) : ∃ i, (inventory b).first = some i := by
  have positive : 0 < Mapping.demand b * 4096 := by
    rw [Mapping.initialCost p.valid]; omega
  exact Option.isSome_iff_exists.mp (Scan.firstSome p supply pages positive)

theorem Used.keep {b : BootConfig} {s t : State} {r : FreeRAM}
    {pa : PAddr} {k : Nat} {x : BitVec (8*k)} (h : Used b s t r) (p : Allocation.Plan b)
    (v : Report.Word s.mem pa k x)
    (info : apart trackingStartPA 8 pa k ∧ apart trackingPA 8 pa k := by decide +kernel)
    (bounds : apart (physical (FrameMeta.metaSP+40)) 16 pa k := by decide +kernel)
    (acq : apart Report.alloc 4 pa k := by decide +kernel)
    (saved : apart (physical (FrameMeta.metaSP+56)) 32 pa k := by decide +kernel)
    (rel : apart Report.alloc 1 pa k := by decide +kernel)
    (result : apart (physical (FrameMeta.metaSP+88)) 24 pa k := by decide +kernel)
    (outside : Inventory.stable pa k := by decide +kernel) :
    Report.Word t.mem pa k x := by
  obtain ⟨_,_,_,track,snap,scan,mark⟩ := h.history
  obtain ⟨_,_,lo,hi,z⟩ := track.trace
  obtain ⟨_,loop,finish⟩ := mark.trace
  have word := scan.keep (snap.keep (z.keep (hi.keep (lo.keep v info.1) info.2) bounds) acq saved rel) outside
  have alive := loop.preserved.keep word outside.1 outside.2.1 result outside.2.2.2.1
  exact finish.keep p alive outside.1 outside.2.1 result outside.2.2.2.1

structure Returned (b : BootConfig) (t : State) : Prop where
  published : Track.Published (Track.region b) t.mem
  frames : Mark.Classified b (Mapping.remaining b) t.mem
  live : FrameAllocator.Live b (Mapping.remaining b) t.mem
  sp : t.regs.get 2 = KernelInit.linked.second
  ret : t.regs.get 1 = ReturnMeta.exitPC
  lo : t.regs.get 10 = (Scan.metadata b).lo
  hi : t.regs.get 11 = (Scan.metadata b).hi

theorem Used.returned {b : BootConfig} {s t : State} {r : FreeRAM} (h : Used b s t r) (p : Allocation.Plan b) : Returned b t := by
  obtain ⟨_,_,_,_,snap,scan,mark⟩ := h.history
  obtain ⟨u,loop,finish⟩ := mark.trace
  have fields := FrameAllocator.afterInventory snap scan
  refine ⟨finish.stock.published,finish.classified p h.supply h.pages,?_,finish.sp,
    finish.ret,finish.lo,finish.hi⟩
  apply FrameAllocator.afterReturn p _ finish
  apply FrameAllocator.preserve fields loop.preserved.shape
  intro a k v w lo hi
  have before {start : PAddr} {size : Nat}
      (safe : start.toNat + size ≤ Report.alloc.toNat := by decide +kernel) :
      apart start size a k := .inl (Nat.le_trans safe lo)
  exact loop.preserved.keep w before before before (Nat.le_trans hi (by decide +kernel))

def metadataPost (img : Image) (b : BootConfig) (s t : State) (r : FreeRAM) (tree : Tree.Model) : Prop :=
  ∃ q, borrowPost b s q r tree ∧ if mappedAll b then
    ∃ u v, Used b q u r ∧ FrameAllocator.Begin.Post b (Mapping.remaining b) u v ∧
      FrameAllocator.FirstLog.Post b (Mapping.remaining b) img v t
  else t = q

variable [platform : Board] [BootWindow] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw)
    {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def metadataPool (real : BootImage) (r : FreeRAM) (tree : Tree.Model) : IProp GF :=
  if mappedAll i.config then iprop(
    bytesPointsTo (KA.bootL3+0xff8) 8 (DFrac.own 1) 0 ∗ real.pool r.free)
  else i.borrowPool real r tree

def metadataToken (b : BootConfig) (cpu : CPU) : IProp GF :=
  if mappedAll b then Tree.token cpu b Pointer.bothDone.atLevel else borrowToken b cpu

theorem metadataAccess (b : BootConfig) (cpu : CPU) {c : MConf}
    (hc : Config (GF := GF) c) : Access cpu c (metadataToken (GF := GF) b cpu) := by
  unfold metadataToken
  split
  · exact Tree.access cpu hc b _
  exact borrowAccess b cpu hc

theorem readInventory (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)
    {origin s q : State} {real : BootImage} {r : FreeRAM} {tree : Tree.Model}
    (geo : Geometry.Suitable i.config)
    (ready : Console.DescriptorReady i.config origin) (jump : Mark.Jump origin.mem)
    {image : Image} (globals : FrameAllocator.Feed.Globals image origin.mem)
    (stack : ∃ ys m, origin.mem = FrameAllocator.stackArea ys :: m)
    (done : descriptorPost i.config real origin s)
    (supply : Borrow.Captured.Supply i.config (Pools.Cursors.afterMetadata i.config) i.scanRAM)
    (prior : borrowPost i.config s q r tree) :
    Binary.transition phys (borrowToken i.config cpu) (metadataToken (GF := GF) i.config cpu) cpu c
      (borrowPC i.config) iprop(q.own cpu ∗ i.borrowPool real r tree)
      Console.inventoryCode (metadataPC i.config)
      iprop(∃ t : State, ⌜metadataPost image i.config s t r tree⌝ ∗
        t.own cpu ∗ i.metadataPool real r tree) := by
  intro img ok
  unfold Binary.resumeAt
  by_cases all : mappedAll i.config
  · have cov := all.1
    have finish := all.2
    have start := prior
    rw [borrowPost,ite_eq_left cov] at start
    obtain ⟨n,y,x,z,w,last,entry,walk,published,args,resumed,mapping,left⟩ := start
    rw [returnPost,ite_eq_left finish] at left
    obtain ⟨_,_,_,called,_,updated,cells,locked,root⟩ := entry
    obtain ⟨word,_,index,stored,_,full⟩ := mapping.finished finish
    have uniform := stored.mapped
    rw [full] at uniform
    obtain ⟨_,live,leaf⟩ := stored.state
    have finalState := Borrow.Next.afterLeaf live leaf
    obtain ⟨_,_,reached⟩ := mapping
    unfold descriptorPost at done
    rw [(i.descriptorAll geo).mpr cov] at done
    have input := Track.ready done cells locked root walk published args resumed reached.writes finalState left
    have access := Tree.access cpu hc i.config Pointer.bothDone.atLevel
    have activate := Tree.activate (GF := GF) cpu Pointer.bothDone.atLevel (i.plan geo) cov uniform
    unfold Console.inventoryCode at ok
    rw [Binary.codeOK_append,Bool.and_eq_true,Binary.codeOK_append,Bool.and_eq_true] at ok
    have publish := Track.valid cpu hc Console.imageWithin access input img ok.1
    dsimp only [Track.contract,Borrow.Segment.contract] at publish
    unfold Binary.resumeAt at publish
    simp only [metadataPC,metadataToken,metadataPool,ite_eq_left all,borrowPC,borrowToken,
      borrowPool,afterMap,ite_eq_left cov,ite_eq_left finish,Mapping.resources,Console.inventoryCode]
    iintro ⟨Hcode,Hc,Hclk,Hp,Hk,⟨Hq,Hgap,Htree,Hfree⟩,HΦ⟩
    icases windows_append img Track.rows (Snapshot.rows ++ (((Inventory.rows ++ Mark.Start.rows) ++ Mark.Loop.fullRows) ++ (FrameAllocator.Begin.rows ++ FrameAllocator.FirstLog.rows))) $$ Hcode with ⟨Htrack,Htail⟩
    icases windows_append img Snapshot.rows (((Inventory.rows ++ Mark.Start.rows) ++ Mark.Loop.fullRows) ++ (FrameAllocator.Begin.rows ++ FrameAllocator.FirstLog.rows)) $$ Htail with ⟨Hsnap,Hscan⟩
    ihave Ht := activate $$ [Hk Htree]
    · iframe Hk Htree
    unfold Track.rows
    iapply publish
    iframe Htrack Hc Hclk Hp Ht Hq
    iintro Hc Hclk Hp Ht ⟨%u,%track,Hu⟩
    have capture := Snapshot.valid cpu hc Console.imageWithin access
      (Snapshot.ready finalState left track) img ok.2.1
    dsimp only [Snapshot.contract,Snapshot.entry] at capture
    unfold Binary.resumeAt at capture
    iapply capture
    iframe Hsnap Hc Hclk Hp Ht Hu
    iintro Hc Hclk Hp Ht ⟨%v,%snap,Hv⟩
    have writes := Borrow.Slot.untilSnapshot ready.gp done called updated locked root walk
      published args resumed reached.writes left track snap
    have fresh := (Borrow.Slot.Fresh.initial (i.plan geo) done).keep (i.plan geo) writes.below
    obtain ⟨t,collect,log⟩ := Inventory.toRegions (rsw := Pointer.bothDone.atLevel)
      cpu hc Console.imageWithin (i.plan geo) cov i.supported.bank stored.supply
      (Scan.ready (i.plan geo) track snap)
      (fun scan => Mark.Source.inventory (i.plan geo) ready.s0 ready.early jump ready.saved done left
        track snap scan writes) fresh
    have pages := Mapping.consumed supply finish
    obtain ⟨out,mark,post⟩ := Mark.Loop.complete (rsw := Pointer.bothDone.atLevel)
      cpu hc Console.imageWithin (i.plan geo) cov i.supported.bank stored.supply pages
      (Mark.Loop.ready log)
    have used : Used i.config q out r := ⟨stored.supply,pages,u,v,t,track,snap,log,post⟩
    have returned := used.returned (i.plan geo)
    obtain ⟨_,_,finish⟩ := post.trace
    obtain ⟨last,step,started⟩ := FrameAllocator.Begin.path cpu hc Console.imageWithin access
      (i.plan geo) (FrameAllocator.Begin.ready returned.live finish returned.frames)
    have context := FrameAllocator.Context.start globals stack (i.plan geo) done writes log post started
    have first := FrameAllocator.FirstLog.valid cpu hc Console.imageWithin access
      (i.plan geo) stored.supply started context
    unfold Binary.Contract.Valid at first
    dsimp only [FrameAllocator.FirstLog.contract] at first
    have find := ((collect.append mark).append (step.append first)) img ok.2.2
    unfold Binary.resumeAt Scan.entry at find
    iapply find
    iframe Hscan Hc Hclk Hp Ht Hv
    iintro Hc Hclk Hp Ht ⟨%final,%logged,Hstate⟩
    iapply HΦ $$ Hc Hclk Hp Ht
    iexists final
    iframe Hstate Hgap Hfree
    ipureintro
    exact ⟨q,prior,by rw [ite_eq_left all]; exact ⟨out,last,used,started,logged⟩⟩
  simp only [metadataPC,metadataToken,metadataPool,ite_eq_right all]
  iintro ⟨_,Hc,Hclk,Hp,Hk,⟨Hq,Hpool⟩,HΦ⟩
  iapply HΦ $$ Hc Hclk Hp Hk
  iexists q
  iframe Hq Hpool
  ipureintro
  exact ⟨q,prior,by rw [ite_eq_right all]⟩

end M0.Runtime.Input
