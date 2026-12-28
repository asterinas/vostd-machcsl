import Verification.M0.Format.Info
import M0.Runtime.Format.Coverage
import M0.Runtime.Geometry.Selection.Calls
import M0.Runtime.Geometry.Emit.Move

/-! Both launch modes through the 54 byte requests and the conversion of
the tracked base, stopping at the call to pad_integral. The concrete
fallback may reject every request. No physical output is assumed or claimed. -/
namespace M0.FileChecks
open MachCSL M0.Runtime M0.Artifact

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

variable [Board] [Reset.StubWindow] {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {dt : File}

structure LogSafety (dt : File) : Prop where
  supervisor : ∀ {pa fw hid}, LaunchConditions machine image dt pa fw hid →
    ∃ s : Selection machine dt pa fw hid,
      s.input.reachesInfo (GF := GF) s.index image (s.input.supervisorTo s.index image)
        (s.input.messageSupervisor (GF := GF) s.index image)
  reset : ∀ {fw a}, ResetConditions machine image dt fw a →
    ∃ s : Selection machine dt a.blob fw a.hid.toNat,
      s.input.reachesInfo (GF := GF) s.index image (s.input.bootTo s.index a image)
        (s.input.messageReset (GF := GF) s.index image a)

theorem BootFile.log (file : BootFile dt) : LogSafety (GF := GF) dt := by
  constructor
  · rintro pa fw hid ⟨s,elf,stub,geo⟩
    obtain ⟨c⟩ := file _ s.input.decoded (Nat.zero_lt_of_lt s.index.isLt)
    have info := s.input.supervisorInfo (GF := GF) s.index c consoleCode elf geo stub
    exact ⟨s,s.input.supervisorMessage s.index consoleCode geo
      (s.input.supervisorNested s.index consoleCode info)⟩
  rintro fw a ⟨s,args,elf,geo⟩
  obtain ⟨c⟩ := file _ s.input.decoded (Nat.zero_lt_of_lt s.index.isLt)
  have info := s.input.bootInfo (GF := GF) s.index c consoleCode elf geo a args
  exact ⟨s,s.input.bootMessage s.index consoleCode a geo
    (s.input.bootNested s.index consoleCode a info)⟩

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
theorem emitCode :
    Mapped.codeOK image (Early.code Geometry.Normalize.push) = true := by decide +kernel

omit [Board] [Reset.StubWindow] [CurCtx] in
theorem compactCode :
    Mapped.codeOK image (Early.code (Geometry.Normalize.Compact.short true ++
      Geometry.Normalize.Compact.compareSites ++ Geometry.Normalize.Compact.equalSites ++
      Geometry.Normalize.Compact.moveSites)) = true := by
  decide +kernel

run_cmd do
  let standard := [``propext,``Classical.choice,``Quot.sound]
  for name in [``messageBody,``flagBytes,``hexBytes,``LowerHex.digit,``LowerHex.outside,
      ``LowerHex.Output.writer,``FrameMeta.Extrema.Table.reserved,
      ``Geometry.Selection.Winners.maxima,``Geometry.Selection.excludesReserved,
      ``Geometry.Selection.payloadAtReturn,``Geometry.Selection.Backed.requests,
      ``Geometry.Normalize.emitAll_encodes,``Runtime.Format.Console.digitsEntry] do
    let extra := (← Lean.collectAxioms name).filter fun n => !standard.contains n
    unless extra.isEmpty do throwError "{name} added dependencies {extra}"
  let allowed ← Lean.collectAxioms ``Runtime.fromCertifiedStub
  -- A decoded row refers to the Sail instruction semantics.
  let decoded := allowed.filter fun n => standard.contains n || n.toString.startsWith "LeanRV64D.riscv_"
  for name in [``service_instructions,``writer_instructions,``extremaCode,``selectionCode,``emitCode,``compactCode,
      ``Geometry.Normalize.Compact.oversize,``Geometry.Normalize.Compact.finishShort,
      ``Geometry.Normalize.Compact.coalesceAdjacent,``Geometry.Normalize.Compact.distinct,
      ``Geometry.Normalize.full,``Geometry.Normalize.emitSlot,``Geometry.Selection.execute,``Geometry.Selection.selectTable,
      ``Geometry.Selection.runTable,
      ``FrameMeta.Extrema.linked,``FrameMeta.Extrema.published,``WriteStr.linked,
      ``LowerHex.run,``Runtime.Format.Console.digitsLength,``Runtime.Format.Console.integralLength] do
    let extra := (← Lean.collectAxioms name).filter fun n => !decoded.contains n
    unless extra.isEmpty do throwError "{name} added dependencies {extra}"
  -- The sequence reuses the machine instruction proofs for early_alloc.
  let calls ← Lean.collectAxioms ``Runtime.Allocation.Batch.verify
  for name in [``Geometry.Selection.Backed.calls,``Geometry.Selection.Backed.initialize] do
    let extra := (← Lean.collectAxioms name).filter fun n => n == ``sorryAx || !calls.contains n
    unless extra.isEmpty do throwError "{name} added dependencies {extra}"
  for name in [``BootFile.log,``logsFor,``Runtime.Format.Console.writeSlice,``LowerHex.valid,
      ``WriteStr.writeStr,``WriteStr.nonempty,``Geometry.Selection.valid,
      ``Geometry.Selection.tableValid,``Geometry.Normalize.emitValid,``FrameMeta.Extrema.Published.contractValid] do
    let extra := (← Lean.collectAxioms name).filter fun n => n == ``sorryAx || !allowed.contains n
    unless extra.isEmpty do throwError "{name} added dependencies {extra}"

end M0.FileChecks
