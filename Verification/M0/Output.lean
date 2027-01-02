import Verification.M0.Format.Allocator
import M0.Runtime.Format.Coverage
import M0.Runtime.Geometry.Selection.Calls
import M0.Runtime.Allocation.Spill.Exhaustion
import M0.Runtime.Geometry.Search.Overflow
import M0.Runtime.Kernel.Link
import M0.Runtime.Kspace.Result
import M0.Runtime.Kspace.Table.Boot.Cursor
import M0.Runtime.Kspace.Table.Boot.Held
import M0.Runtime.Kspace.Table.Boot.Interrupted
import M0.Runtime.Metadata.Claim.Link
import M0.Runtime.Format.Boundary
import M0.Runtime.Geometry.Pipeline.Certified
import M0.Runtime.Format.Range
import M0.Safety.HighHandoff

/-! On the descriptor path both launch modes reach the first inaccessible
store, a table allocation boundary, or the first direct-map
replacement or panic call. The supervisor entry also
handles AP pages straddling 4 GiB up to the frame metadata log call. -/
namespace M0.FileChecks
open MachCSL M0.Runtime M0.Artifact Iris Iris.BI

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

variable [Board] [Reset.StubWindow] {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {dt : File}

omit [Board] [Reset.StubWindow] [CurCtx] in
theorem endBytes : Runtime.Format.Console.EndBytes image := formatEnding .metadata

omit [Board] [Reset.StubWindow] [CurCtx] in
theorem emptyEntries : Input.tablesClear image = true := by decide +kernel

omit [Board] [Reset.StubWindow] [CurCtx] in
theorem rootGap : image.dataLayout Input.nextRoot 8 false = true ∧
    image.pte [] Input.nextRoot = 0 ∧ uwkInv (image.pte [] Input.nextRoot) = true := by
  decide +kernel

/-- The actual store base selects an invalid root PTE. Its original value is
still available from the residual RAM in the live descriptor checkpoint. -/
theorem blockedRoot {pa fw} (i : Input machine dt pa fw) {s out : Early.State}
    (geo : Geometry.Suitable i.config) (fits : image.fits i.config = true)
    (short : ¬Metadata.Descriptor.covered i.config) (firmware : BootImage)
    (post : Input.descriptorPost i.config (i.initial image firmware) s out) :
    let real := i.initial image firmware
    Input.storeVA out = 0xffff808000000000 ∧
    uwkInv (image.pte [] (Input.storeRoot out)) = true ∧
    (i.scanPool real ⊢@{IProp GF}
      bytesPointsTo (Input.storeRoot out) 8 (DFrac.own 1) 0 ∗
      real.pool (i.descriptorPool.takeRange (Input.storeRoot out) 8).free) := by
  obtain ⟨va,_,_,root⟩ := i.blockedAddress geo short post
  rw [root]
  refine ⟨va,rootGap.2.2,?_⟩
  rw [Input.scanPool,ite_eq_right short]
  exact i.rootWord geo M0.Artifact.code.onBoard.toParser fits rootGap.1 rootGap.2.1 firmware

open Metadata.Borrow in
omit [Board] [Reset.StubWindow] [CurCtx] in
/-- The root stays locked throughout the mapping loop. Only the normal
exit unlocks it and restores the guard counter. -/
theorem walkerReturned {b : BootConfig} {s t : Early.State} {r tree}
    (covered : Metadata.Descriptor.covered b) (post : Input.borrowPost b s t r tree) :
    ∃ n y x z w q, Input.entered s y n ∧ Writeback.Post y x ∧
      z.regs = x.regs.set 10 1 ∧ Resume.Post b z w ∧
      w.regs.get 10 = 0 ∧ w.regs.get 24 = (selectedCursor b).tail ∧
      Mapping.Post b w r tree q ∧ Report.Word q.mem Acquire.lockPA 4 1 ∧
      Report.Word q.mem Acquire.tagPA 8 1 ∧
      Report.Word q.mem (Acquire.tagPA + 8) 8 KA.rootPageTable ∧ Input.returnPost b s n q t := by
  rw [Input.borrowPost,ite_eq_left covered] at post
  obtain ⟨n,y,x,z,w,q,entry,walk,pub,args,lookup,result,left⟩ := post
  have writes := lookup.footprint args
  refine ⟨n,y,x,z,w,q,entry,walk,pub.regs,lookup,?_,?_,result,?_,?_,?_,left⟩
  · obtain ⟨_,_,_,_,_,_,load⟩ := lookup
    exact load.word
  · obtain ⟨_,_,_,_,_,_,load⟩ := lookup
    exact load.page
  all_goals obtain ⟨_,_,done⟩ := result
  · exact done.writes.word (writes.keep pub.held (by decide +kernel))
  · exact done.writes.word (writes.keep pub.tag (by decide +kernel))
  exact done.writes.word (writes.keep pub.root (by decide +kernel))

open Metadata.Borrow in
omit [Board] [Reset.StubWindow] [CurCtx] in
/-- With room for the actual Sv48 table demand, the borrower has returned.
Every descriptor mapping has the ISA-dependent leaf flags. Each tracked
frame has the expected descriptor. The caller gets its physical interval
and both live early allocation cursors back. Every free interval is then logged and
inserted. The final lists cover exactly the unclaimed tracked frames,
both byte totals agree without overflow and these properties survive
the global search. Both borrow flags and the global lock are held at
that boundary. After serving the request the allocator either returns
through both releases or enters the wrapped-order recursive descent.
The constructor consumes the returned page only on the success path. -/
theorem mappedDescriptors {img : Image} {b : BootConfig} {s final : Early.State} {r tree}
    (p : Allocation.Plan b) (covered : Metadata.Descriptor.covered b)
    (room : Mapping.Enough b) (post : Input.kspacePost img b s final r tree) :
    Input.batchPC b = Kspace.Refill.target b ∧
    ∃ endBatch mid, Kspace.Table.Boot.Outcome img b endBatch final r ∧
    Kspace.Refill.Receipt b mid ∧ Kspace.Refill.Outcome b mid endBatch ∧
    ∃ last t callState dispatch, Kspace.Refill.Issued img b last t callState ∧
    Kspace.Pool.Balance.Post callState dispatch (Kspace.Refill.inputs b) ∧
    Kspace.Refill.Progress b dispatch mid ∧
    (∃ v w x z a, Input.Returned b v ∧ FrameAllocator.Begin.Post b (Mapping.remaining b) v w ∧
      FrameAllocator.Submit.Post b (Mapping.remaining b) img w x ∧
      FrameAllocator.FirstLog.Post b (Mapping.remaining b) img w z ∧
      FrameAllocator.Account.Post img x z a b.base KA.linked.physBase ∧
      Metadata.Mark.Classified b (Mapping.remaining b) a.mem ∧
      FrameAllocator.Drain.Complete b img (Mapping.remaining b) v.regs a last ∧
      FrameAllocator.Drain.Result b (Mapping.remaining b) v.regs last) ∧
    FrameAllocator.Drain.Published b (Mapping.remaining b) t.mem 1 ∧
    t.regs.get 8 = 32768 ∧ t.regs.get 9 = 3 ∧ t.regs.get 10 = FrameAllocator.Buddy.set ∧
    Report.Word t.mem Kspace.Cache.Enter.borrowPA 8 (-1) ∧ Report.Word t.mem Kspace.Cache.Enter.countPA 8 0 ∧
    Report.Word t.mem Kspace.Pool.borrowPA 8 (-1) ∧ Kspace.Pool.Miss.Empty t.mem ∧
    b.base < KA.linked.physBase ∧
    Report.Word t.mem Rust.serialPA 4 2 ∧ Report.Word t.mem buddyLockPA 4 1 ∧
    Report.Word t.mem Report.alloc 4 0 ∧ Report.Word t.mem (Report.alloc+8) 8 0 ∧
    (∃ i, (Input.inventory b).first = some i) ∧
    Report.Word t.mem Acquire.lockPA 4 0 ∧
    Report.Word t.mem Acquire.tagPA 8 1 ∧
    Report.Word t.mem (Acquire.tagPA + 8) 8 KA.rootPageTable ∧
    (∃ n y, Input.entered s y n ∧ Report.Word t.mem preemptPA 4 n) ∧
    ∃ word, Tree.Uniform b (Captured.Demand.total b) tree (Tree.contents b word) ∧
      ∀ j < Metadata.Descriptor.pages b,
        Tree.lookup tree (Captured.target b j) = mkPte (Tree.ppn (Captured.pagePA b j)) (Tree.flags word) := by
  obtain ⟨endBatch,⟨last,allocator,pageTable⟩,constructed⟩ := post
  have src := fun active => Kspace.Refill.source p active allocator
  obtain ⟨q,prior,used⟩ := allocator
  obtain ⟨n,y,_,_,_,_,entry,_,_,_,_,_,mapping,_,tag,root,left⟩ := walkerReturned covered prior
  obtain ⟨done,word,_,uniform,all⟩ := mapping.mapped room p covered
  rw [Input.returnPost,ite_eq_left done] at left
  have active : Input.mappedAll b := ⟨covered,done⟩
  rw [ite_eq_left active] at used pageTable
  obtain ⟨v,w,x,z,a,used,init,iter,call,charge,complete,_⟩ := used
  have frames := charge.classified p (call.classified p init.frames)
  have result := FrameAllocator.Drain.result p used.supply covered complete frames
  obtain ⟨mid,pageTable,outcome⟩ := pageTable
  have receipt := pageTable.receipt p (src active)
  obtain ⟨t,callState,dispatch,issue,balance,progress⟩ := pageTable.trace
  have pageTable := issue.search
  have stock := pageTable.published p result.toPublished
  obtain ⟨bytes,order,set,held,empty,borrowed,localEmpty,serial⟩ := pageTable.localState
  exact ⟨ite_eq_left active,endBatch,mid,constructed,receipt,outcome,last,t,callState,dispatch,issue,balance,progress,
    ⟨v,w,x,z,a,used.returned p,init,iter,call,charge,frames,complete,result⟩,
    stock,bytes,order,set,held,empty,borrowed,localEmpty,
    iter.ordered,serial,stock.lockWord,
    pageTable.keep (complete.keep (charge.keep (call.keep init.unlocked))),
    pageTable.keep (complete.keep (charge.keep (call.keep init.empty))),Input.hasInterval p used.supply used.pages,
    pageTable.keep (complete.keep (charge.keep (call.keep (init.keep (used.keep p left.released))))),
    pageTable.keep (complete.keep (charge.keep (call.keep (init.keep (used.keep p (left.keep tag)))))),
    pageTable.keep (complete.keep (charge.keep (call.keep (init.keep (used.keep p (left.keep root)))))),
    ⟨n,y,entry,pageTable.keep (complete.keep (charge.keep (call.keep (init.keep (used.keep p left.counter)))))⟩,
    word,uniform,all⟩

open Kspace.Table in
omit [Board] [Reset.StubWindow] [CurCtx] in
/-- On writable memory the first seven children lead to a second
request. The result distinguishes complete construction from a
partial refill. On protected memory stop before the first write. -/
theorem firstRoot {img : Image} {b : BootConfig} {s final : Early.State} {r tree}
    (yes : Boot.active b) (post : Input.kspacePost img b s final r tree) :
    let a := Kspace.Refill.block b
    ∃ u x, Boot.Client b u a Kspace.Next.tableSP x ∧
      if Boot.Writable a then
        Input.kspacePC b = Boot.target b ∧
        Boot.Reloaded img b u final r a x
      else Input.kspacePC b = KA.memset ∧ Boot.Stop b u final a Kspace.Next.tableSP := by
  obtain ⟨u,_,done⟩ := post
  rw [Boot.Outcome,ite_eq_left yes] at done
  obtain ⟨x,client,out⟩ := done
  refine ⟨u,x,client,?_⟩
  simp only [Input.kspacePC,ite_eq_left yes,Boot.exitPC,Boot.Result] at out ⊢
  split at out
  · next ok =>
      rw [ite_eq_left ok,ite_eq_left ok]
      exact ⟨rfl,out⟩
  · next no =>
      rw [ite_eq_right no,ite_eq_right no]
      exact ⟨rfl,out⟩

open Kspace.Table Metadata.Borrow in
omit [Board] [Reset.StubWindow] [CurCtx] in
/-- All 256 kernel slots reference distinct zeroed child tables.
The 257 installed pages and the seven cached pages account for all
33 batches. The cursor locks the chosen subtree and returns from the
recursive walk with the caller's stack and saved registers intact. -/
theorem constructedRoot {img : Image} {b : BootConfig} {s final : Early.State} {r tree}
    (p : Allocation.Plan b) (yes : Boot.active b) (write : Boot.Writable (Kspace.Refill.block b))
    (enough : Boot.enough b = true) (post : Input.kspacePost img b s final r tree) :
    let a := Kspace.Refill.block b
    let out := Boot.result b r a
    Input.kspacePC b = Boot.boundaryPC b ∧
    Replenish.Cycle.RootPage b a r out ∧
    out.cache.pending.length = 7 ∧ out.history.bytes = 264 * 4096 ∧
    out.cache.count.toNat + 257 * 4096 = FrameAllocator.Drain.availableBytes b (Mapping.remaining b) ∧
    ∃ x t, Cursor.Ready t a b.limit x Boot.cursorDepth ∧ Boot.Inspected img b final r a x := by
  obtain ⟨u,x,_,res⟩ := firstRoot yes post
  rw [ite_eq_left write] at res
  obtain ⟨v,_,progress⟩ := res.2.trace
  rw [Boot.Advanced,ite_eq_left enough] at progress
  have inspected := progress
  obtain ⟨_,⟨_,⟨_,_,walked,_⟩,_⟩,_⟩ := progress
  obtain ⟨_,_,⟨t,done,_⟩,_,_,_⟩ := walked
  obtain ⟨pending,bytes,balance⟩ := done.accounting yes.2.2
  refine ⟨?_,done.page,pending,bytes,balance,x,t,done.cursor p yes.1.1,inspected⟩
  rw [res.1,Boot.target,ite_eq_left enough]

open Kspace.Table in
omit [Board] [Reset.StubWindow] [CurCtx] in
/-- Match the diagnostic pointer recovered from AUIPC + ADDI against the
constant data in the loaded ELF. This does not execute the formatter. -/
theorem mapDiagnostic :
    Format.Console.bytesOK image (DirectMap.Branch.diagnostic + 35) DirectMap.Branch.diagnostic
      (Format.Console.textBytes "mapping over an already mapped page") = true := by
  decide +kernel

open Kspace.Table in
omit [Board] [Reset.StubWindow] [CurCtx] in
/-- Once construction succeeds, the physical end address selects
between a free PTE in the first child and the valid root PTE at slot
256. Both the cursor and item are read back from the live stack.
The selected descriptor still carries its lock in either case. -/
theorem firstMap {img : Image} {b : BootConfig} {s final : Early.State} {r tree}
    (p : Allocation.Plan b) (yes : Boot.active b) (write : Boot.Writable (Kspace.Refill.block b))
    (enough : Boot.enough b = true) (post : Input.kspacePost img b s final r tree) :
    let a := Kspace.Refill.block b
    let d := Boot.cursorDepth
    Cursor.Lock.Held b final.mem (Boot.scanTable a b.limit) b.limit ∧
    Cursor.New.Return.Object final.mem (Boot.scanTable a b.limit) b.limit d (Stack.addr d + 48) ∧
    DirectMap.Enter.Request final.mem d b.limit ∧
    if 2^39 ≤ b.limit.toNat then
      Input.kspacePC b = KA.mapPanic ∧ final.regs.get 10 = DirectMap.Branch.diagnostic ∧
      final.regs.get 11 = 0x47 ∧ final.regs.get 12 = DirectMap.Branch.location
    else
      Input.kspacePC b = KA.replaceEntry ∧ final.regs.get 10 = DirectMap.Enter.sp d + 24 ∧
      final.regs.get 11 = Stack.addr d + 48 ∧ final.regs.get 12 = Stack.addr d + 208 := by
  obtain ⟨pc,_,_,_,_,_,_,_,inspected⟩ := constructedRoot p yes write enough post
  have retained := inspected.held p yes.1.1
  obtain ⟨_,_,observed⟩ := inspected
  refine ⟨retained,observed.object,observed.request,?_⟩
  obtain ⟨_,_,_,_,last⟩ := observed
  rw [pc,Boot.boundaryPC,DirectMap.Branch.target,last.first,last.second,last.third]
  simp only [DirectMap.Branch.targetAt,Cursor.wide,decide_eq_true_eq]
  split <;> exact ⟨rfl,rfl,rfl,rfl⟩

open Kspace.Table Metadata.Borrow in
omit [Board] [Reset.StubWindow] [CurCtx] in
/-- Even if the series cannot finish, the installed prefix, the remaining
RAM at the next request and the exact response of that call are known. -/
theorem partialRoot {img : Image} {b : BootConfig} {s final : Early.State} {r tree}
    (yes : Boot.active b) (write : Boot.Writable (Kspace.Refill.block b))
    (short : Boot.enough b ≠ true) (post : Input.kspacePost img b s final r tree) :
    let a := Kspace.Refill.block b
    let out := Boot.partialResult b r a
    Boot.stopSlot b < 512 ∧
    Replenish.Cycle.RootPage b a r out (Boot.stopSlot b - 256) ∧
    out.history.bytes = (1 + (Boot.stopSlot b - 256)) * 4096 ∧
    out.cache.count.toNat + out.history.bytes = FrameAllocator.Drain.availableBytes b (Mapping.remaining b) ∧
    ¬ Replenish.Eligible b Boot.depth out.view ∧
    Input.kspacePC b = Replenish.boundary out.view Boot.depth b.harts ∧
    ∃ u, Replenish.Boundary img b u final a Boot.depth out.cache.count out.view := by
  obtain ⟨_,_,_,res⟩ := firstRoot yes post
  rw [ite_eq_left write] at res
  obtain ⟨_,_,progress⟩ := res.2.trace
  rw [Boot.Advanced,ite_eq_right short] at progress
  obtain ⟨size,balance⟩ := progress.accounting yes.2.2 short
  obtain ⟨page,_,_,_,view,gap,u,_,call⟩ := progress
  refine ⟨Boot.stopBound short,page,size,balance,gap,?_,u,call⟩
  rw [res.1,Boot.target,ite_eq_right short,Boot.nextPC,ite_eq_right short,view]

/-- A single execution proof for every supported layout. The memory geometry
selects the endpoint. Firmware selection is deferred until instantiation. -/
structure LogSafety (dt : File) : Prop where
  run : ∀ {pa fw hid} (s : Selection machine dt pa fw hid),
    image.fits s.input.config = true → Input.SupportedLayout s.input.config →
    s.input.boundary s.index image (s.input.execution s.index image GF)

/-- Public safety contract at the OSTD ELF entry, for any firmware that
supplies the handoff and implements the required SBI service. -/
def KernelSafety (dt : File) : Prop :=
  ∀ {pa fw hid} (s : Selection machine dt pa fw hid),
    image.fits s.input.config = true → Input.SupportedLayout s.input.config →
    s.input.boundary s.index image (s.input.supervisorEntry s.index image GF)

omit [Reset.StubWindow] in
/-- Specialize the supervisor theorem to a placement with enough low
memory for the AP copies. No allocator or page-table exit is fixed. -/
theorem KernelSafety.descriptors (safe : KernelSafety (GF := GF) dt) {pa fw hid}
    (s : Selection machine dt pa fw hid) (fits : image.fits s.input.config = true)
    (geo : Geometry.Suitable s.input.config) :
    s.input.descriptorsAt s.index image (s.input.supervisorEntry s.index image GF) := by
  have result := safe s fits (.inl geo)
  rw [Input.boundary,ite_eq_left (geo.room s.input.supported.valid)] at result
  exact result

omit [Reset.StubWindow] in
/-- Use the computed endpoint without losing the live page, descriptor
and register resources in the continuation. -/
theorem KernelSafety.atPC (safe : KernelSafety (GF := GF) dt) {pa fw hid pc}
    (s : Selection machine dt pa fw hid) (fits : image.fits s.input.config = true)
    (geo : Geometry.Suitable s.input.config) (exit : Input.kspacePC s.input.config = pc) :
    ∃ n, s.input.supervisorEntry s.index image GF
      { s.input.descriptorPoint s.index image n with pc := pc }
      Input.logConfig (Binary.resumeAt (Input.metadataToken s.input.config (s.input.hart s.index))) := by
  obtain ⟨ap,_,_,finish⟩ := safe.descriptors s fits geo
  rw [← exit]
  exact ⟨ap + Metadata.suffixBlocks s.input.config,finish⟩

omit [Reset.StubWindow] in
theorem BootFile.log [BootWindow] (file : BootFile dt) : LogSafety (GF := GF) dt := by
  constructor
  intro pa fw hid s elf geo
  obtain ⟨c⟩ := file _ s.input.decoded (Nat.zero_lt_of_lt s.index.isLt)
  exact s.input.flowBoundary s.index c consoleCode kspaceImage dots endBytes emptyEntries elf geo

omit [Reset.StubWindow] in
theorem LogSafety.kernel [BootWindow] (log : LogSafety (GF := GF) dt) :
    KernelSafety (GF := GF) dt :=
  fun s elf geo => s.input.kernelBoundary s.index M0.Artifact.code.onBoard.toFindCode
    elf geo (log.run s elf geo)

omit [Reset.StubWindow] in
/-- The ELF theorem only needs a board covering the kernel window. -/
theorem kernelSafety [BootWindow] (file : BootFile dt) : KernelSafety (GF := GF) dt :=
  file.log.kernel

/-- Optional reset instantiation. The same proof also covers the crossing
case when a given stub and geometry admit such a placement. -/
def ResetSafety (dt : File) : Prop :=
  ∀ {fw} {a : Reset.Args} (s : Selection machine dt a.blob fw a.hid.toNat),
    s.input.Stub s.index a → image.fits s.input.config = true →
    Input.SupportedLayout s.input.config →
    s.input.boundary (GF := GF) s.index image (s.input.resetEntry s.index a image)

theorem LogSafety.fromReset (log : LogSafety (GF := GF) dt) : ResetSafety (GF := GF) dt :=
  fun s args elf geo => s.input.resetBoundary s.index _ args M0.Artifact.code.onBoard.toFindCode
    elf (log.run s elf geo)

theorem resetKernelSafety (file : BootFile dt) : ResetSafety (GF := GF) dt :=
  file.log.fromReset

private theorem LogSafety.reference (log : LogSafety (GF := GF) dt) {pa fw hid}
    (s : Selection machine dt pa fw hid) (elf : image.fits s.input.config = true)
    (reserved : Reset.pc.toNat + Reset.size ≤ s.input.config.kernelFloor)
    (geo : Input.SupportedLayout s.input.config) :
    s.input.boundary (GF := GF) s.index image (s.input.referenceEntry s.index image) :=
  s.input.referenceBoundary s.index reserved (log.kernel s elf geo)

/-- Compatibility projection for the reference firmware and ordinary layout. -/
theorem LogSafety.supervisor (log : LogSafety (GF := GF) dt) {pa fw hid}
    (launch : LaunchConditions machine image dt pa fw hid) :
    ∃ s : Selection machine dt pa fw hid,
      s.input.reachesInfo (GF := GF) s.index image (s.input.supervisorTo s.index image)
        (s.input.descriptorSupervisor (GF := GF) s.index image) := by
  obtain ⟨s,elf,stub,geo⟩ := launch
  have result := log.reference s elf stub (.inl geo)
  rw [Input.boundary,ite_eq_left (geo.room s.input.supported.valid)] at result
  exact ⟨s,result⟩

private theorem LogSafety.spill (log : LogSafety (GF := GF) dt) {pa fw hid}
    (s : Selection machine dt pa fw hid) (elf : image.fits s.input.config = true)
    (reserved : Reset.pc.toNat + Reset.size ≤ s.input.config.kernelFloor)
    (geo : Geometry.Crossing s.input.config) :
    s.input.reachesSpill (GF := GF) s.index image := by
  have result := log.reference s elf reserved (.inr geo)
  rw [Input.boundary,ite_eq_right geo.notRoom] at result
  exact result

theorem LogSafety.reset (log : LogSafety (GF := GF) dt) {fw a}
    (launch : ResetConditions machine image dt fw a) :
    ∃ s : Selection machine dt a.blob fw a.hid.toNat,
      s.input.reachesInfo (GF := GF) s.index image (s.input.bootTo s.index a image)
        (s.input.descriptorReset (GF := GF) s.index image a) := by
  obtain ⟨s,args,elf,geo⟩ := launch
  have result := log.fromReset s args elf (.inl geo)
  rw [Input.boundary,ite_eq_left (geo.room s.input.supported.valid)] at result
  exact ⟨s,result⟩

/-- Dispatch on the geometry of the selected device. A crossing is
disjoint from the low-only allocation budget. -/
theorem LogSafety.adaptive (log : LogSafety (GF := GF) dt) {pa fw hid}
    (ok : adaptiveFits machine image dt pa fw hid = true) :
    ∃ s : Selection machine dt pa fw hid,
      s.input.reachesInfo (GF := GF) s.index image (s.input.supervisorTo s.index image)
        (s.input.descriptorSupervisor (GF := GF) s.index image) ∨
      (¬room s.input.config ∧ s.input.reachesSpill (GF := GF) s.index image) := by
  obtain ⟨s,elf,reserved,geo|cross⟩ := adaptiveFits_iff.mp ok
  · obtain ⟨t,result⟩ := log.supervisor ⟨s,elf,reserved,geo⟩
    exact ⟨t,.inl result⟩
  exact ⟨s,.inr ⟨cross.notRoom,log.spill s elf reserved cross⟩⟩

/-- Consume either launch result at the same machine-code boundary.
The AP report identifies every copy and both allocator cursors. -/
theorem LogSafety.apReady (log : LogSafety (GF := GF) dt) {pa fw hid}
    (ok : adaptiveFits machine image dt pa fw hid = true) :
    ∃ s : Selection machine dt pa fw hid,
      s.input.reachesAP (GF := GF) s.index image := by
  obtain ⟨s,elf,stub,geo|cross⟩ := adaptiveFits_iff.mp ok
  · obtain ⟨t,n,atFmt,_⟩ := log.supervisor ⟨s,elf,stub,geo⟩
    have eq := s.unique t
    subst t
    exact ⟨s,s.input.apOfFormat s.index M0.Artifact.code.onBoard elf stub geo ⟨n,atFmt⟩⟩
  exact ⟨s,s.input.apOfSpill s.index cross (log.spill s elf stub cross)⟩

theorem LogSafety.atSpillChoice (log : LogSafety (GF := GF) dt) {r : Resources} {fw wanted}
    {s : DtbPlacement.Handoff} (read : discover dt = some r) (host : r.Covered machine)
    (hit : DtbPlacement.chooseSpill image dt r fw wanted = some s) :
    DtbPlacement.acceptsId wanted s.hid ∧
    ∃ t : Selection machine dt s.pa fw s.hid,
      ¬room t.input.config ∧ t.input.reachesSpill (GF := GF) t.index image := by
  obtain ⟨allowed,t,elf,stub,geo⟩ := DtbPlacement.chooseSpill_ok read host hit
  exact ⟨allowed,t,geo.notRoom,log.spill t elf stub geo⟩

omit [Reset.StubWindow] in
theorem logsFor [BootWindow] {src : File} (layout : Reloc.Family.Uniform image src)
    (ok : Reloc.Family.Raw.compatible src dt = true) : LogSafety (GF := GF) dt :=
  (BootFile.of_profile layout ok).log

omit [Board] [Reset.StubWindow] [CurCtx] in
theorem extremaCode (a : FrameMeta.Extrema.Pass) :
    Mapped.codeOK image (Early.code a.code.sites) = true := by
  cases a <;> decide +kernel

omit [Board] [Reset.StubWindow] [CurCtx] in
theorem selectionCode :
    Mapped.codeOK image (Early.code Geometry.Selection.tableSites) = true := by decide +kernel

omit [Board] [Reset.StubWindow] [CurCtx] in
theorem normalizerCode :
    Mapped.codeOK image (Early.code Geometry.Normalize.Search.allSites) = true := by decide +kernel

omit [Board] [Reset.StubWindow] [CurCtx] in
theorem pipelineCode : Mapped.codeOK image Geometry.Pipeline.allCode = true :=
  Geometry.Pipeline.allCodeOK image M0.Artifact.code.instructions normalizerCode selectionCode

open M0.Regions.Normalize M0.Runtime.Geometry.Normalize in
/-- Instantiate collection and both variable-length loops for the linked
image. The same final state provides the AP allocator fields. -/
theorem BootFile.allocator (file : BootFile dt) {pa fw allowHigh} (i : Input machine dt pa fw)
    (cpu : CPU) {cfg : MConf} (hc : Mapped.Config (GF := GF) cfg)
    (fits : image.fits i.config = true) (geo : Geometry.Suitable i.config allowHigh) :
    Mapped.codeOK image Geometry.Pipeline.allCode = true ∧
    ∃ (c : Reloc.Certificate image dt i.config.harts) (s t : Early.State),
      Mapped.path (GF := GF) cpu cfg KA.nodeFind ((i.commonStart image).own cpu)
        Geometry.Pipeline.allCode Allocator.retPC (t.own cpu) ∧
      program.run i.config.ram KA.nodeFind (i.commonStart image)
        (Input.collectBlocks dt c.args c.memoryBlocks c.reserved c.initrd + 35) =
          some (Geometry.Pipeline.start,s) ∧
      Geometry.Pipeline.FullTrace i.config (BootSweep.input (layoutFor i.config))
        i.config.ram.limit c.features s t ∧
      Allocation.Fields i.config t.mem (Allocation.table i.config) := by
  obtain ⟨c⟩ := file _ i.decoded i.count.1
  exact ⟨pipelineCode,c,i.certifiedAllocator cpu hc c geo
    (i.geometryFits geo M0.Artifact.code.onBoard.tailLayout fits)⟩

omit [Board] [Reset.StubWindow] [CurCtx] in
theorem spillCode :
    Mapped.codeOK image (Early.code Allocation.Spill.failureSites) = true := by decide +kernel

run_cmd do
  -- The public entry contract and its consumers must not reacquire a
  -- parser certificate after reaching the log. Check their signatures.
  for name in [``EarlyBootPost.mk,``Runtime.Input.toNested,``Runtime.Input.toMessage,
      ``Runtime.Input.toRange,``Runtime.Input.toLogged,``Runtime.Input.apFields,
      ``Runtime.Input.logFields,``Runtime.Input.fieldsAtLog,
      ``Runtime.Input.toDescriptors,
      ``FrameAllocator.Account.valid,``FrameAllocator.Account.Post.counted,
      ``Runtime.Input.toAllocator,``Runtime.Input.toKspace,``Kspace.valid,``Runtime.Input.resetBoundary,``Runtime.Input.kernelBoundary,
      ``Runtime.Input.referenceBoundary,``Runtime.Input.enterBorrow] do
    let deps := (← Lean.getConstInfo name).type.getUsedConstants
    if deps.contains ``Runtime.Reloc.Certificate then
      throwError "{name} requires the DTB certificate after the early boot boundary"
  let standard := [``propext,``Classical.choice,``Quot.sound]
  for name in [``kspaceImage,``messageBody,``flagBytes,``hexBytes,``dots,``endBytes,``LowerHex.digit,``LowerHex.outside,
      ``LowerHex.Output.writer,``FrameMeta.Extrema.Table.reserved,
      ``Geometry.Selection.Winners.maxima,``Geometry.Selection.excludesReserved,
      ``Geometry.Selection.payloadAtReturn,``Geometry.Selection.Backed.requests,
      ``Geometry.Normalize.Compact.preserves,``Geometry.Normalize.Compact.idempotent,
      ``Allocation.Spill.selectedValid,``Allocation.Spill.selectedOwnership,``Allocation.Spill.Layout.Valid.linked,
      ``Geometry.Normalize.emitAll_encodes,``Runtime.Format.Console.digitsEntry,``emptyEntries,
      ``MachCSL.ptrWithRSW_ppn,``MachCSL.ptrWithRSW_flags,``MachCSL.ptrWithRSW_ext] do
    let extra := (← Lean.collectAxioms name).filter fun n => !standard.contains n
    unless extra.isEmpty do throwError "{name} added dependencies {extra}"
  let allowed ← Lean.collectAxioms ``Runtime.fromCertifiedStub
  -- A decoded row refers to the Sail instruction semantics.
  let decoded := allowed.filter fun n => standard.contains n || n.toString.startsWith "LeanRV64D.riscv_"
  for name in [``service_instructions,``writer_instructions,``extremaCode,``selectionCode,``normalizerCode,``spillCode,
      ``Geometry.Normalize.Search.run,``Geometry.Normalize.Search.overflow,``Geometry.Normalize.Search.result_correct,
      ``Geometry.Normalize.Compact.finish,``Geometry.Normalize.Search.Sweep.fromCopy,
      ``Geometry.Normalize.Compact.oversize,``Geometry.Normalize.Compact.finishShort,
      ``Geometry.Normalize.Compact.coalesceAdjacent,``Geometry.Normalize.Compact.distinct,
      ``Geometry.Normalize.full,``Geometry.Normalize.emitSlot,``Geometry.Selection.execute,``Geometry.Selection.selectTable,
      ``Geometry.Selection.runTable,
      ``FrameMeta.Extrema.linked,``FrameMeta.Extrema.published,``WriteStr.linked,
      ``PadIntegral.run,``Runtime.Format.Console.finishLog,``LowerHex.run,``Runtime.Format.Console.digitsLength,``Runtime.Format.Console.integralLength,
      ``Runtime.Format.Console.rangeSteps,``Runtime.Format.Console.rangeCoverage,
      ``Runtime.Format.Console.logSteps,``Runtime.Format.Console.logCoverage] do
    let extra := (← Lean.collectAxioms name).filter fun n => !decoded.contains n
    unless extra.isEmpty do throwError "{name} added dependencies {extra}"
  -- The sequence reuses the machine instruction proofs for early_alloc.
  let calls ← Lean.collectAxioms ``Runtime.Allocation.Batch.verify
  for name in [``Geometry.Selection.Backed.calls,``Geometry.Selection.Backed.initialize] do
    let extra := (← Lean.collectAxioms name).filter fun n => n == ``sorryAx || !calls.contains n
    unless extra.isEmpty do throwError "{name} added dependencies {extra}"
  let alloc ← Lean.collectAxioms ``Runtime.Allocation.toMeta
  for name in [``Allocation.Spill.fromCaller,``Allocation.Spill.rejected,``Allocation.Spill.outOfPages,
      ``Allocation.Spill.valid,``Allocation.Spill.failureValid,``Allocation.Spill.stoppedValid,
      ``Runtime.Format.Console.Unlock.run,``Runtime.Format.Console.Unlock.valid] do
    let extra := (← Lean.collectAxioms name).filter fun n => n == ``sorryAx || !alloc.contains n
    unless extra.isEmpty do throwError "{name} added dependencies {extra}"
  for name in [``BootFile.allocator,``blockedRoot,``walkerReturned,``mappedDescriptors,``firstRoot,``Geometry.Pipeline.Input.linkValid,``Geometry.Pipeline.Input.fullValid,
      ``Geometry.Pipeline.FullTrace.requests,``LogSafety.adaptive,``LogSafety.apReady,``LogSafety.atSpillChoice,
      ``Runtime.Input.spill_of_run,``Runtime.Input.enterBorrow,``Runtime.Input.readInventory,
      ``Metadata.Borrow.Slot.dynamic,``Metadata.Borrow.Slot.untilSnapshot,``Metadata.Mark.Source.inventory,
      ``Metadata.Inventory.toRegions,``Metadata.Inventory.Post.used,``Metadata.Inventory.Post.unused,
      ``Metadata.Mark.Start.valid,``Metadata.Mark.Start.run,``Metadata.Claim.valid,
      ``Metadata.Mark.Select.valid,``Metadata.Mark.Call.valid,``Metadata.Mark.Loop.complete,
      ``Metadata.Mark.Stock.complete,``Input.Used.returned,``FrameAllocator.Begin.valid,
      ``FrameAllocator.FirstLog.valid,``FrameAllocator.WriteLog.valid,``FrameAllocator.Submit.valid,
      ``Kspace.Record.enter,``Runtime.Format.Console.Inline.run,``Runtime.Format.Console.Log.kspace,
      ``Kspace.Next.valid,``Kspace.Cache.Enter.valid,``pool_symbols,
      ``Kspace.Pool.Save.valid,``Kspace.Pool.Borrow.valid,``Kspace.Pool.Order.valid,
      ``Kspace.Pool.Miss.Frame.valid,``Kspace.Pool.Miss.Search.valid,``Kspace.Pool.Miss.Return.valid,
      ``Kspace.Pool.valid,``Kspace.valid,``Kspace.Post.published,``Kspace.Post.service,
      ``Kspace.Pool.Acquire.valid,``Kspace.Pool.GlobalCall.valid,``Kspace.Pool.GlobalSearch.valid,
      ``Kspace.Pool.Fallback.valid,``Kspace.Pool.Choose.valid,``Kspace.Pool.Choose.fromMiss,
      ``Kspace.Pool.Split.valid,``Kspace.Pool.Finish.valid,``Kspace.Pool.Success.valid,
      ``Kspace.Pool.Serve.valid,``Kspace.Pool.Balance.valid,``Kspace.Pool.Balance.Inputs.subpage,
      ``Kspace.Pool.Transfer.valid,``Kspace.Refill.Result.receipt,``Kspace.Refill.run,
      ``Kspace.Pool.Transfer.Caller.valid,``Kspace.Pool.Transfer.Global.valid,
      ``Kspace.Pool.LocalInsert.valid,``Kspace.Pool.Transfer.Pools.valid,``Kspace.Pool.Exit.valid,
      ``Kspace.Cache.Batch.valid,``Kspace.Cache.Debit.valid,``Kspace.Cache.Restore.valid,
      ``Kspace.Cache.Complete.valid,``Kspace.Refill.complete,``Kspace.Refill.Returned.pages,
      ``Kspace.Refill.Returned.stored,``Kspace.Refill.Returned.published,
      ``Kspace.Refill.Delivered.cache,``Kspace.Refill.Delivered.result,
      ``Kspace.Refill.Returned.freeLists,``Kspace.Table.Dispatch.valid,``table_symbols,
      ``Kspace.Refill.Returned.counter,``Kspace.Refill.Receipt.debit,``Kspace.Refill.Receipt.batch,
      ``Metadata.Fill.storeAt,``Kspace.Table.Claim.valid,``Kspace.Table.Clear.valid,
      ``Kspace.Table.Clear.fromPool,``Kspace.Table.Clear.Candidate.classify,
      ``Kspace.Table.Guard.valid,``Kspace.Table.Lock.valid,``Kspace.Table.Enter.valid,
      ``Kspace.Table.AllocEntry.valid,``Kspace.Table.AllocEntry.Success.valid,
      ``Kspace.Cache.Request.valid,``Kspace.Table.Cached.calls,``Kspace.Table.Loop.complete,
      ``Kspace.Refill.Returned.view_eq,``Kspace.Pool.Select.valid,
      ``Kspace.Table.Replenish.take,``Kspace.Table.Boot.series,``Kspace.Table.Boot.complete,
      ``Kspace.Table.Replenish.Cycle.issue,``Kspace.Table.Replenish.Cycle.certified,
      ``Kspace.Table.Boot.advance,``constructedRoot,``partialRoot,``Kspace.Table.Boot.advanceCursor,
      ``Kspace.Table.Boot.scan,``Kspace.Table.Cursor.Dfs.Start.valid,
      ``Kspace.Table.Cursor.Dfs.Root.valid,``Kspace.Table.Cursor.Dfs.Empty.valid,
      ``Kspace.Table.Cursor.New.Pack.valid,``Kspace.Table.Cursor.New.Return.valid,
      ``Kspace.Table.Cursor.Copy.valid,``WordCopy.valid,``Kspace.Table.DirectMap.valid,
      ``Kspace.Table.DirectMap.Initial.valid,``Kspace.Table.Boot.inspect,``firstMap,
      ``Kspace.Table.Boot.Inspected.held,``Kspace.Table.Cursor.Lock.Held.byte,
      ``KernelSafety.descriptors,``KernelSafety.atPC,
      ``mapDiagnostic,``table_map_symbols,``table_entry_symbols,
      ``table_descriptor_symbols,``table_cursor_symbols,``table_guard_symbols,``table_loop_symbols,
      ``Kspace.Refill.Post.lookup,``Kspace.Refill.Post.published,
      ``Runtime.Input.toKspace,``Metadata.Borrow.Mapping.valid,``Metadata.Borrow.Mapping.loop,``Metadata.Borrow.Mapping.Post.mapped,
      ``Metadata.Borrow.Mapping.Stopped.boundary,``Metadata.Borrow.Grow.valid,``Metadata.Borrow.Next.valid,
      ``Metadata.Borrow.Follow.valid,``Metadata.Borrow.Leaf.valid,``Metadata.Borrow.valid,``Metadata.Borrow.Guard.valid,``Metadata.Borrow.Acquire.valid,
      ``Metadata.Borrow.Root.valid,``Metadata.Borrow.Walk.valid,``Metadata.Borrow.Skip.valid,
      ``Metadata.Borrow.Skip.consecutive,``Mapped.readLinearEntry,``Metadata.Borrow.Skip.throughLinear,
      ``Metadata.Borrow.Skip.toHigh,``Mapped.readTranslationWord,``Metadata.Borrow.Dive.readPointer,``Metadata.Borrow.Dive.valid,
      ``Metadata.Borrow.Dive.fromWalk,``Metadata.Borrow.Walk.childReady,``Metadata.Borrow.Walk.scanChild,
      ``Metadata.Borrow.Dive.fromChild,``Metadata.Borrow.Walk.scanSecond,
      ``Metadata.Borrow.Skip.validAt,``Metadata.Borrow.Finish.valid,``Metadata.Borrow.Finish.fromLast,
      ``Metadata.Borrow.Update.valid,``Metadata.Borrow.Update.packed,``Metadata.Borrow.Traversal.valid,
      ``Metadata.Borrow.Encode.fromUpdate,``Metadata.Borrow.Traversal.beforeStore,
      ``Metadata.Borrow.Traversal.AtStore.pointer,``Runtime.Input.metadataAccess,``Mapped.Pointer.store,``Mapped.Pointer.access,
      ``Metadata.Borrow.Skip.validWith,``Early.run_pathWith,``MachCSL.Binary.stepChange,
      ``Metadata.Borrow.Unwind.fromStore,``Metadata.Borrow.Unwind.run,``Metadata.Borrow.Unwind.rootCall,
      ``Metadata.Borrow.Unwind.exitRoot,``Metadata.Borrow.Writeback.mark,``Metadata.Borrow.Writeback.valid,
      ``Metadata.Borrow.Publish.valid,``Metadata.Borrow.Publish.afterWriteback,
      ``Metadata.Borrow.Captured.afterPublish,``Metadata.Borrow.Traversal.rootSlot,
      ``Metadata.Borrow.Resume.valid,``Metadata.Borrow.Resume.Post.footprint,
      ``Metadata.Borrow.Captured.rootOffset,``Metadata.Borrow.Leave.valid,``Metadata.Borrow.Leave.ready,
      ``Runtime.Format.Console.unlockDescriptors,``Runtime.Input.rootEntries,``Runtime.Input.retained,``Runtime.Input.certifiedConstants,
      ``Runtime.Input.earlyBootPost,``Runtime.Input.descriptorInitPathFor,``Runtime.Input.toDescriptors,
      ``Runtime.Input.toLogged,``Runtime.Input.toRange,``Geometry.Normalize.Search.valid,``Geometry.Normalize.Search.overflowValid,
      ``Geometry.Normalize.Compact.valid,``PadIntegral.valid,``BootFile.log,``kernelSafety,``resetKernelSafety,``logsFor,``Runtime.Format.Console.writeSlice,``LowerHex.valid,
      ``WriteStr.writeStr,``WriteStr.nonempty,``Geometry.Selection.valid,
      ``Geometry.Selection.tableValid,``Geometry.Normalize.emitValid,``FrameMeta.Extrema.Published.contractValid] do
    let extra := (← Lean.collectAxioms name).filter fun n => n == ``sorryAx || !allowed.contains n
    unless extra.isEmpty do throwError "{name} added dependencies {extra}"

end M0.FileChecks
