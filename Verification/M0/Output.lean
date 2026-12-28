import Verification.M0.Format.Dots
import M0.Runtime.Format.Coverage
import M0.Runtime.Geometry.Selection.Calls
import M0.Runtime.Allocation.Spill.Exhaustion
import M0.Runtime.Geometry.Search.Overflow
import M0.Runtime.Format.Descriptors
import M0.Runtime.Format.Boundary
import M0.Runtime.Geometry.Pipeline.Certified
import M0.Runtime.Format.Range
import M0.Safety.HighHandoff

/-! On the descriptor path both launch modes reach the first inaccessible
store or publish the boot page table root. The supervisor entry also
handles AP pages straddling 4 GiB up to the frame metadata log call. -/
namespace M0.FileChecks
open MachCSL M0.Runtime M0.Artifact Iris Iris.BI

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

variable [Board] [Reset.StubWindow] {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {dt : File}

omit [Board] [Reset.StubWindow] [CurCtx] in
theorem endBytes : Runtime.Format.Console.EndBytes image := by
  constructor <;> unfold Runtime.Format.Literal <;> constructor <;> kernel_rfl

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

omit [Board] [Reset.StubWindow] [CurCtx] in
/-- On the fully mapped branch the walker has returned to its caller
and the two publication stores have executed with the lock still held. -/
theorem walkerReturned {b : BootConfig} {s t : Early.State}
    (covered : Metadata.Descriptor.covered b) (post : Input.metadataPost b s t) :
    Input.metadataPC b = Metadata.Borrow.Publish.exitPC ∧
    Report.Word t.mem Metadata.Borrow.Acquire.lockPA 4 1 ∧
    Report.Word t.mem Metadata.Borrow.Acquire.tagPA 8 1 ∧
    Report.Word t.mem (Metadata.Borrow.Acquire.tagPA + 8) 8 KA.rootPageTable ∧
    ∃ y x, Input.walkEntry b s y ∧ Metadata.Borrow.Writeback.Post y x ∧
      t.regs = x.regs.set 10 1 := by
  rw [Input.metadataPost,ite_eq_left covered] at post
  obtain ⟨y,x,entry,walk,pub⟩ := post
  exact ⟨ite_eq_left covered,pub.held,pub.tag,pub.root,y,x,entry,walk,pub.regs⟩

structure LogSafety (dt : File) : Prop where
  supervisor : ∀ {pa fw hid}, LaunchConditions machine image dt pa fw hid →
    ∃ s : Selection machine dt pa fw hid,
      s.input.reachesInfo (GF := GF) s.index image (s.input.supervisorTo s.index image)
        (s.input.descriptorSupervisor (GF := GF) s.index image)
  spill : ∀ {pa fw hid} (s : Selection machine dt pa fw hid),
    image.fits s.input.config = true → Reset.pc.toNat + Reset.size ≤ s.input.config.kernelFloor →
    Geometry.Crossing s.input.config → s.input.reachesSpill (GF := GF) s.index image
  reset : ∀ {fw a}, ResetConditions machine image dt fw a →
    ∃ s : Selection machine dt a.blob fw a.hid.toNat,
      s.input.reachesInfo (GF := GF) s.index image (s.input.bootTo s.index a image)
        (s.input.descriptorReset (GF := GF) s.index image a)

theorem BootFile.log (file : BootFile dt) : LogSafety (GF := GF) dt := by
  constructor
  · rintro pa fw hid ⟨s,elf,stub,geo⟩
    obtain ⟨c⟩ := file _ s.input.decoded (Nat.zero_lt_of_lt s.index.isLt)
    have info := s.input.supervisorInfo (GF := GF) s.index c consoleCode elf geo stub
    have nested := s.input.supervisorNested s.index consoleCode info
    have text := s.input.supervisorMessage s.index consoleCode nested
    have range := s.input.supervisorRange s.index consoleCode dots text
    have finish := s.input.supervisorLogged s.index consoleCode endBytes range
    exact ⟨s,s.input.supervisorDescriptors s.index consoleCode elf geo emptyEntries finish⟩
  · intro pa fw hid s elf stub geo
    obtain ⟨c⟩ := file _ s.input.decoded (Nat.zero_lt_of_lt s.index.isLt)
    exact s.input.supervisorSpill s.index c M0.Artifact.code.onBoard elf stub geo
  rintro fw a ⟨s,args,elf,geo⟩
  obtain ⟨c⟩ := file _ s.input.decoded (Nat.zero_lt_of_lt s.index.isLt)
  have info := s.input.bootInfo (GF := GF) s.index c consoleCode elf geo a args
  have nested := s.input.bootNested s.index consoleCode a info
  have text := s.input.bootMessage s.index consoleCode a nested
  have range := s.input.bootRange s.index consoleCode dots a text
  have finish := s.input.bootLogged s.index consoleCode endBytes a range
  exact ⟨s,s.input.bootDescriptors s.index consoleCode elf geo a emptyEntries finish⟩

omit [Reset.StubWindow] in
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

omit [Reset.StubWindow] in
theorem LogSafety.atSpillChoice (log : LogSafety (GF := GF) dt) {r : Resources} {fw wanted}
    {s : DtbPlacement.Handoff} (read : discover dt = some r) (host : r.Covered machine)
    (hit : DtbPlacement.chooseSpill image dt r fw wanted = some s) :
    DtbPlacement.acceptsId wanted s.hid ∧
    ∃ t : Selection machine dt s.pa fw s.hid,
      ¬room t.input.config ∧ t.input.reachesSpill (GF := GF) t.index image := by
  obtain ⟨allowed,t,elf,stub,geo⟩ := DtbPlacement.chooseSpill_ok read host hit
  exact ⟨allowed,t,geo.notRoom,log.spill t elf stub geo⟩

theorem logsFor {src : File} (layout : Reloc.Family.Uniform image src)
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
        (Input.collectBlocks c.args c.memoryBlocks c.reserved c.initrd + 35) =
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
      ``Runtime.Input.toRange,``Runtime.Input.toLogged,``Runtime.Input.toDescriptors,
      ``Runtime.Input.resumeDescriptors,``Runtime.Input.bootDescriptors,
      ``Runtime.Input.supervisorDescriptors,``Runtime.Input.enterBorrow] do
    let deps := (← Lean.getConstInfo name).type.getUsedConstants
    if deps.contains ``Runtime.Reloc.Certificate then
      throwError "{name} requires the DTB certificate after the early boot boundary"
  let standard := [``propext,``Classical.choice,``Quot.sound]
  for name in [``messageBody,``flagBytes,``hexBytes,``dots,``endBytes,``LowerHex.digit,``LowerHex.outside,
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
  for name in [``BootFile.allocator,``blockedRoot,``walkerReturned,``Geometry.Pipeline.Input.linkValid,``Geometry.Pipeline.Input.fullValid,
      ``Geometry.Pipeline.FullTrace.requests,``LogSafety.adaptive,``LogSafety.apReady,``LogSafety.atSpillChoice,
      ``Runtime.Input.supervisorSpill,``Runtime.Input.enterBorrow,
      ``Metadata.Borrow.valid,``Metadata.Borrow.Guard.valid,``Metadata.Borrow.Acquire.valid,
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
      ``Runtime.Format.Console.unlockDescriptors,``Runtime.Input.rootEntries,``Runtime.Input.retained,``Runtime.Input.certifiedConstants,
      ``Runtime.Input.earlyBootPost,``Runtime.Input.descriptorInitPathFor,``Runtime.Input.toDescriptors,
      ``Runtime.Input.toLogged,``Runtime.Input.toRange,``Geometry.Normalize.Search.valid,``Geometry.Normalize.Search.overflowValid,
      ``Geometry.Normalize.Compact.valid,``PadIntegral.valid,``BootFile.log,``logsFor,``Runtime.Format.Console.writeSlice,``LowerHex.valid,
      ``WriteStr.writeStr,``WriteStr.nonempty,``Geometry.Selection.valid,
      ``Geometry.Selection.tableValid,``Geometry.Normalize.emitValid,``FrameMeta.Extrema.Published.contractValid] do
    let extra := (← Lean.collectAxioms name).filter fun n => n == ``sorryAx || !allowed.contains n
    unless extra.isEmpty do throwError "{name} added dependencies {extra}"

end M0.FileChecks
