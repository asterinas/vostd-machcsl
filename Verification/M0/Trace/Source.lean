import M0.Certificates.Generation.ISA
import M0.Certificates.Family.Choices.Launch
import Verification.M0.Image
import Verification.M0.DeviceTree
import Verification.M0.Branches

/-! Prove the launch-to-format path from a linked ELF and a DTB.
The guards exclude RAM, hart IDs and the timebase. The ISA loop
can read status, so it has its own check. -/

namespace M0.ArgumentChecks
open Lean MachCSL M0.Runtime M0.Runtime.Reloc

set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

open M0.Artifact (image code)
def dt : File := required_tree%

-- These intermediate checkpoints expose executable block counts. Reuse
-- each matching schedule and measure only the queries outside its pattern.
run_cmd do
  discard <| M0.FileChecks.checkSearches (mkIdent `dt) (mkIdent `certificate)
    (mkIdent `reserve) (mkIdent `initrd)

elab "feature_offsets%" : term => return toExpr (Feature.Canonical.offsets dt)

elab "feature_trace%" : term => Feature.proposeEvidence image dt

def featureProof : Feature.Evidence := feature_trace%
def featureBlocks := featureProof.count dt

-- The elaborator picks one of the three evidence constructors per DTB.
set_option linter.unreachableTactic false in
theorem features : featureProof.Valid image dt := by
  unfold featureProof
  rw [Feature.Evidence.Valid]
  first
    | refine ⟨?_,by kernel_rfl⟩
      rw [show Feature.Canonical.offsets dt = feature_offsets% from by kernel_rfl]
      check_isa_slots
    | exact ⟨by check_isa_plan,by kernel_rfl⟩
    | check_isa_parts

check_route dt as route, cpuSearch, children

def harts := (route.children.items.map (fun x => x.kind.delta)).sum

theorem cpuFile : Family.metadata image dt route.children harts = true := by kernel_rfl

theorem memorySearch : Family.discover image dt Pattern.Discovery.count = true := by
  rw [← Pattern.Discovery.guarded_eq]
  kernel_rfl

theorem resources : hartCountOK dt harts = true := by kernel_rfl

theorem globals : Reloc.Globals.imageOK image = true := by kernel_rfl

private def traversal : Family.Traversal image dt harts :=
  ⟨Pattern.Discovery.count,route,memorySearch,cpuSearch,children,cpuFile⟩

def family : Family.Certificate image dt harts :=
  traversal.certificate certificate ⟨by decide +kernel,reserve,initrd⟩ globals
    (Feature.Evidence.sound features)

abbrev blocks := family.args
abbrev lookupBlocks := family.reserved
abbrev initrdBlocks := family.initrd
def total := Runtime.Input.regionBlocks dt blocks Pattern.Discovery.count lookupBlocks initrdBlocks

/-- A checked loop supports the same selection API as the file-driven
proof. A single trace only establishes its original status choices. -/
def selections? {base : File} (a : Family.Agreement (Family.scanMask dt) dt base) :
    Option (Family.Selections family base) := do
  let loop ← featureProof.loop? features
  loop.selections? family a

def evidence : Reloc.Certificate image dt harts := family.forSource

theorem trace : Reloc.Args.Verified image dt blocks := evidence.chosen
theorem memoryCert : Discover.check image dt Pattern.Discovery.count = true := evidence.ram
theorem tableTrace : Reserve.Verified image dt lookupBlocks initrdBlocks := evidence.tables
theorem featureTrace : Feature.Verified image dt featureBlocks := evidence.probe
theorem cpuTrace : route.valid image dt harts = true := evidence.cpus

/-- No concrete prefix run is required for this ELF and DTB. -/
theorem throughMemory [platform : Board] [Reset.StubWindow]
    {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {pa : PAddr} {fw : Nat} (i : Runtime.Input machine dt pa fw) (k : Fin i.config.harts)
    (a : Reset.Args) (args : i.Stub k a)
    (fits : image.fits i.config = true) (h : Runtime.Geometry.Suitable i.config) :
    i.bootTo k a image (i.segmentPoint (GF := GF) k image KA.fdtMemory (blocks+2063)) :=
  i.bootMemoryIterator k a args code.onBoard fits h trace

/-- The linked code reaches the reservation query with one RAM row. -/
theorem throughReservations [platform : Board] [Reset.StubWindow]
    {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {pa : PAddr} {fw : Nat} (i : Runtime.Input machine dt pa fw) (k : Fin i.config.harts)
    (a : Reset.Args) (args : i.Stub k a)
    (fits : image.fits i.config = true) (h : Runtime.Geometry.Suitable i.config) :
    i.bootTo k a image (i.segmentPoint (GF := GF) k image KA.reservations (Runtime.Input.reservationPoint dt blocks Pattern.Discovery.count)) :=
  i.bootReservations k a args code.onBoard fits h trace memoryCert

/-- All six entries at publication, for any allowed placement and selected hart. -/
theorem throughRegions [platform : Board] [Reset.StubWindow]
    {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {pa : PAddr} {fw : Nat} (i : Runtime.Input machine dt pa fw) (k : Fin i.config.harts)
    (a : Reset.Args) (args : i.Stub k a)
    (fits : image.fits i.config = true) (h : Runtime.Geometry.Suitable i.config) :
    i.bootTo k a image (i.segmentPoint (GF := GF) k image KA.extensionInit total) ∧
      i.RegionResult k image total :=
  i.bootRegions k a args code.onBoard fits h trace memoryCert tableTrace

theorem counted {m : MachineConfig} {pa : PAddr} {fw : Nat} (i : Runtime.Input m dt pa fw) :
    Nonempty (Reloc.Certificate image dt i.config.harts) := by
  rw [hartCount_eq i resources]
  exact ⟨evidence⟩

/-- Derive the CPU count from the DTB and select both physical pools.
The theorem is uniform in placement, boot hart and firmware reservation. -/
theorem throughFormat [platform : Board] [Reset.StubWindow]
    {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {pa : PAddr} {fw : Nat} (i : Runtime.Input machine dt pa fw) (k : Fin i.config.harts)
    (a : Reset.Args) (args : i.Stub k a) (fits : image.fits i.config = true)
    (h : Runtime.Geometry.Suitable i.config) :
    i.reachesFormat (GF := GF) k image (i.bootTo k a image) := by
  obtain ⟨cert⟩ := counted i
  exact i.bootCertified k cert a args code.onBoard fits h

/-- A supervisor handoff supplies the DTB pointer in a1, including
placements beyond the address range of the small reset stub. -/
theorem supervisorThroughFormat [platform : Board] [Reset.StubWindow]
    {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {pa : PAddr} {fw : Nat} (i : Runtime.Input machine dt pa fw) (k : Fin i.config.harts)
    (fits : image.fits i.config = true) (reserved : Reset.pc.toNat + Reset.size ≤ i.config.kernelFloor)
    (h : Runtime.Geometry.Suitable i.config) :
    i.reachesFormat (GF := GF) k image (i.supervisorTo k image) := by
  obtain ⟨cert⟩ := counted i
  exact i.supervisorCertified k cert code.onBoard fits reserved h

run_cmd do
  let deps := (← Lean.collectAxioms ``throughMemory) ++ (← Lean.collectAxioms ``throughReservations) ++
    (← Lean.collectAxioms ``throughRegions) ++
    (← Lean.collectAxioms ``throughFormat) ++ (← Lean.collectAxioms ``supervisorThroughFormat)
  let unexpected := deps.filter fun n => n == ``sorryAx || n.toString.startsWith "M0."
  unless unexpected.isEmpty do
    throwError "unexpected client axioms {unexpected}"
  logInfo m!"checked RAM and CPU payload guards with {(Family.scanMask dt).fields.length} extra fields"
  logInfo m!"six memory regions checked at {total} blocks from find_node"
  logInfo m!"CPU extension loop checked over {featureBlocks} blocks"
  logInfo m!"launch to fmt::write checked with {harts} enabled harts"

end M0.ArgumentChecks
