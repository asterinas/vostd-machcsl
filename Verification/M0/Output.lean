import Verification.M0.Format.Dots
import M0.Runtime.Format.Coverage
import M0.Runtime.Geometry.Selection.Calls
import M0.Runtime.Allocation.Spill.Exhaustion
import M0.Runtime.Geometry.Search.Overflow
import M0.Runtime.Format.Descriptors
import M0.Runtime.Format.Range

/-! Both launch modes pass the serial release and descriptor allocation.
Initialization proceeds to the first inaccessible store or the end
of the descriptor loop. The firmware may reject every byte. -/
namespace M0.FileChecks
open MachCSL M0.Runtime M0.Artifact

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

variable [Board] [Reset.StubWindow] {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {dt : File}

omit [Board] [Reset.StubWindow] [CurCtx] in
theorem endBytes : Runtime.Format.Console.EndBytes image := by
  constructor <;> unfold Runtime.Format.Literal <;> constructor <;> kernel_rfl

structure LogSafety (dt : File) : Prop where
  supervisor : ∀ {pa fw hid}, LaunchConditions machine image dt pa fw hid →
    ∃ s : Selection machine dt pa fw hid,
      s.input.reachesInfo (GF := GF) s.index image (s.input.supervisorTo s.index image)
        (s.input.descriptorSupervisor (GF := GF) s.index image)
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
    have text := s.input.supervisorMessage s.index consoleCode geo nested
    have range := s.input.supervisorRange s.index consoleCode dots text
    have finish := s.input.supervisorLogged s.index consoleCode endBytes range
    exact ⟨s,s.input.supervisorDescriptors s.index consoleCode geo finish⟩
  rintro fw a ⟨s,args,elf,geo⟩
  obtain ⟨c⟩ := file _ s.input.decoded (Nat.zero_lt_of_lt s.index.isLt)
  have info := s.input.bootInfo (GF := GF) s.index c consoleCode elf geo a args
  have nested := s.input.bootNested s.index consoleCode a info
  have text := s.input.bootMessage s.index consoleCode a geo nested
  have range := s.input.bootRange s.index consoleCode dots a text
  have finish := s.input.bootLogged s.index consoleCode endBytes a range
  exact ⟨s,s.input.bootDescriptors s.index consoleCode geo a finish⟩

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
theorem spillCode :
    Mapped.codeOK image (Early.code Allocation.Spill.failureSites) = true := by decide +kernel

run_cmd do
  let standard := [``propext,``Classical.choice,``Quot.sound]
  for name in [``messageBody,``flagBytes,``hexBytes,``dots,``endBytes,``LowerHex.digit,``LowerHex.outside,
      ``LowerHex.Output.writer,``FrameMeta.Extrema.Table.reserved,
      ``Geometry.Selection.Winners.maxima,``Geometry.Selection.excludesReserved,
      ``Geometry.Selection.payloadAtReturn,``Geometry.Selection.Backed.requests,
      ``Geometry.Normalize.Compact.preserves,``Geometry.Normalize.Compact.idempotent,
      ``Allocation.Spill.selectedValid,``Allocation.Spill.selectedOwnership,``Allocation.Spill.Layout.Valid.linked,
      ``Geometry.Normalize.emitAll_encodes,``Runtime.Format.Console.digitsEntry] do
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
  for name in [``Runtime.Input.descriptorInitPathFor,``Runtime.Input.toDescriptors,
      ``Runtime.Input.toLogged,``Runtime.Input.toRange,``Geometry.Normalize.Search.valid,``Geometry.Normalize.Search.overflowValid,
      ``Geometry.Normalize.Compact.valid,``PadIntegral.valid,``BootFile.log,``logsFor,``Runtime.Format.Console.writeSlice,``LowerHex.valid,
      ``WriteStr.writeStr,``WriteStr.nonempty,``Geometry.Selection.valid,
      ``Geometry.Selection.tableValid,``Geometry.Normalize.emitValid,``FrameMeta.Extrema.Published.contractValid] do
    let extra := (← Lean.collectAxioms name).filter fun n => n == ``sorryAx || !allowed.contains n
    unless extra.isEmpty do throwError "{name} added dependencies {extra}"

end M0.FileChecks
