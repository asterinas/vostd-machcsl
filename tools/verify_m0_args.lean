import M0.Runtime.Reloc.Certified
import M0.Runtime.Reloc.Family
import M0.Runtime.Reloc.VirtRoute
import MachCSL.Binary.Embed

/-! Prove the launch-to-format path from a linked ELF and a DTB.
The checked traces exclude the RAM tuple, so a single template covers
changes to the RAM base and capacity at any allowed DTB placement. -/

namespace M0.ArgumentChecks
open Lean MachCSL M0.Runtime M0.Runtime.Reloc

set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

def elf : File := binary_file% ".lake/m0/m0.elf"
def image := elf.load.get (by decide +kernel)

elab "args_dtb%" : term => do
  let path := (← IO.getEnv "M0_ARGS_DTB").getD ".lake/m0/virt.dtb"
  MachCSL.Binary.embed path

def dt : File := args_dtb%

deriving instance Lean.ToExpr for Value
deriving instance Lean.ToExpr for Cell
deriving instance Lean.ToExpr for Cut

/- The generator proposes a complete symbolic state every 1,200 blocks.
It may stop early or produce a wrong state. The equality at each cut
and the postcondition at each return are checked in the kernel. -/
section
variable [Runtime.Stack.Window]

def propose (d : Data) (start : Cut) (stop : PAddr) : Elab.Term.TermElabM Lean.Expr := do
  let mut steps := 0
  let mut pc := start.pc
  let mut state := start.model
  let mut parts := #[]
  for i in [:200000] do
    let some (dest,t) := Family.step (Family.bank dt) d pc state
      | throwError "unsupported operation or a load overlapping memory/reg in block {i} at {pc}"
    state := t
    pc := dest
    steps := steps + 1
    if steps == 1200 || pc == stop then
      parts := parts.push (steps, Cut.freeze pc state)
      steps := 0
    if pc == stop then
      logInfo m!"proposed {i+1} blocks in {parts.size} chunks to {pc}"
      return toExpr parts.toList
  throwError "did not reach {stop} within 200000 blocks"

end

def input := Reloc.Args.data image dt
def start := Reloc.Args.start dt

elab "args_trace%" : term => propose input start M0.Args.returnPC

def parts : List (Nat × Cut) := args_trace%

theorem certificate : Family.checked (Family.bank dt) input Reloc.Args.Final start parts := by
  repeat' refine Family.push (by as_aux_lemma => kernel_rfl) ?_
  exact ⟨by kernel_rfl,by decide +kernel⟩

def blocks := (parts.map Prod.fst).sum


section
local instance : Runtime.Stack.Window := Runtime.Stack.Window.deep

elab "reserve_trace%" : term =>
  propose (Discover.data image dt) (Reserve.start dt) Runtime.Geometry.CollectStart.pc

elab "initrd_trace%" : term =>
  propose (Reserve.initData image dt) Reserve.initStart Runtime.Geometry.CollectEnd.pc

def first : List (Nat × Cut) := reserve_trace%
def second : List (Nat × Cut) := initrd_trace%

theorem reserve : Family.checked (Family.bank dt) (Discover.data image dt) (fun c => Reserve.empty c = true)
    (Reserve.start dt) first := by
  repeat' refine Family.push (by as_aux_lemma => kernel_rfl) ?_
  exact ⟨by kernel_rfl,by decide +kernel⟩

theorem initrd : Family.checked (Family.bank dt) (Reserve.initData image dt) (fun c => Reserve.noInitrd c = true)
    Reserve.initStart second := by
  repeat' refine Family.push (by as_aux_lemma => kernel_rfl) ?_
  exact ⟨by kernel_rfl,by decide +kernel⟩

def lookupBlocks := (first.map Prod.fst).sum
def initrdBlocks := (second.map Prod.fst).sum

end

elab "feature_trace%" : term =>
  propose (Feature.data image dt) Feature.start Feature.stop

def featureParts : List (Nat × Cut) := feature_trace%

theorem features : Family.checked (Family.bank dt) (Feature.data image dt) Feature.Final Feature.start featureParts := by
  repeat' refine Family.push (by as_aux_lemma => kernel_rfl) ?_
  exact ⟨by kernel_rfl,by decide +kernel⟩

def featureBlocks := (featureParts.map Prod.fst).sum


open Reloc.Child

elab "cpu_flags%" : term => do
  let some flags := Route.flags dt | throwError "invalid device tree"
  return toExpr flags

def enabled : List Bool := cpu_flags%
def harts := (enabled.filter id).length
def route := Route.virt enabled

private theorem cons_ok {x : Item} {xs : List Item} {first : Bool}
    (head : Family.child image dt (counting first) x.step = true)
    (tail : Family.walk image dt xs false = true) :
    Family.walk image dt (x::xs) first = true :=
  Bool.and_eq_true_iff.mpr ⟨head,tail⟩

theorem children : Family.walk image dt route.children.items true = true := by
  repeat' refine cons_ok (by as_aux_lemma => kernel_rfl) ?_
  kernel_rfl

theorem cpuSearch : Family.enter image dt route = true := by kernel_rfl

theorem cpuFile : Family.metadata image dt route.children harts = true := by kernel_rfl

theorem memorySearch : Family.discover image dt = true := by kernel_rfl

theorem resources : hartCountOK dt harts = true := by kernel_rfl

theorem globals : Reloc.Globals.imageOK image = true := by kernel_rfl

def total := Runtime.Input.regionBlocks blocks lookupBlocks initrdBlocks

theorem linked : Runtime.FindCode image := by
  iterate 6 constructor
  all_goals decide +kernel

set_option maxHeartbeats 40000000 in
theorem code : Runtime.Linked image :=
  Runtime.Linked.ofChecks linked (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def family : Family.Certificate image dt harts :=
  ⟨blocks,lookupBlocks,initrdBlocks,featureBlocks,route,
    ⟨parts,rfl,certificate⟩,memorySearch,
    ⟨by decide +kernel,⟨first,rfl,reserve⟩,⟨second,rfl,initrd⟩⟩,
    globals,⟨featureParts,rfl,features⟩,cpuSearch,children,cpuFile⟩

def template : Family.Template image dt harts :=
  ⟨family,by kernel_rfl,by kernel_rfl,by decide +kernel,by decide +kernel⟩

/-- Apply the template to any DTB differing only in the memory bank. -/
def forLayout {target : File} (layout : Family.Layout dt target) :
    Reloc.Certificate image target harts :=
  template.instantiate layout

def evidence : Reloc.Certificate image dt harts := forLayout template.self

theorem trace : Reloc.Args.Verified image dt blocks := evidence.chosen
theorem memoryCert : Discover.check image dt = true := evidence.ram
theorem tableTrace : Reserve.Verified image dt lookupBlocks initrdBlocks := evidence.tables
theorem featureTrace : Feature.Verified image dt featureBlocks := evidence.probe
theorem cpuTrace : route.valid image dt harts = true := evidence.cpus

theorem noLeadingNop : Runtime.Node.NoLeadingNop dt := by
  unfold Runtime.Node.NoLeadingNop
  decide +kernel

/-- No concrete prefix run is required for this ELF and DTB. -/
theorem throughMemory [platform : Board] [Reset.StubWindow]
    {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {pa : PAddr} {fw : Nat} (i : Runtime.Input machine dt pa fw) (k : Fin i.config.harts)
    (a : Reset.Args) (args : i.Stub k a)
    (fits : image.fits i.config = true) (h : Runtime.Geometry.Suitable i.config) :
    i.bootTo k a image (i.segmentPoint (GF := GF) k image KA.fdtMemory (blocks+2063)) :=
  i.bootMemoryIterator k a args code.onBoard fits h noLeadingNop trace

/-- The linked code reaches the reservation query with one RAM row. -/
theorem throughReservations [platform : Board] [Reset.StubWindow]
    {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {pa : PAddr} {fw : Nat} (i : Runtime.Input machine dt pa fw) (k : Fin i.config.harts)
    (a : Reset.Args) (args : i.Stub k a)
    (fits : image.fits i.config = true) (h : Runtime.Geometry.Suitable i.config) :
    i.bootTo k a image (i.segmentPoint (GF := GF) k image KA.reservations (blocks+2063+2572)) :=
  i.bootReservations k a args code.onBoard fits h noLeadingNop trace memoryCert

/-- All six entries at publication, for any allowed placement and selected hart. -/
theorem throughRegions [platform : Board] [Reset.StubWindow]
    {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {pa : PAddr} {fw : Nat} (i : Runtime.Input machine dt pa fw) (k : Fin i.config.harts)
    (a : Reset.Args) (args : i.Stub k a)
    (fits : image.fits i.config = true) (h : Runtime.Geometry.Suitable i.config) :
    i.bootTo k a image (i.segmentPoint (GF := GF) k image KA.extensionInit total) ∧
      i.RegionResult k image total :=
  i.bootRegions k a args code.onBoard fits h noLeadingNop trace memoryCert tableTrace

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
    ∃ ap, i.bootTo k a image (i.formatPoint (GF := GF) k image (ap+Metadata.suffixBlocks i.config)) ∧
      (∃ count, i.Result k image (ap+Metadata.suffixBlocks i.config) count) ∧ i.CopiesFrom k image ap := by
  obtain ⟨cert⟩ := counted i
  exact i.bootCertified k cert a args code.onBoard fits h

/-- A supervisor handoff supplies the DTB pointer in a1, including
placements beyond the address range of the small reset stub. -/
theorem supervisorThroughFormat [platform : Board] [Reset.StubWindow]
    {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {pa : PAddr} {fw : Nat} (i : Runtime.Input machine dt pa fw) (k : Fin i.config.harts)
    (fits : image.fits i.config = true) (reserved : Reset.pc.toNat + Reset.size ≤ i.config.kernelFloor)
    (h : Runtime.Geometry.Suitable i.config) :
    ∃ ap, i.supervisorTo k image (i.formatPoint (GF := GF) k image (ap+Metadata.suffixBlocks i.config)) ∧
      (∃ count, i.Result k image (ap+Metadata.suffixBlocks i.config) count) ∧ i.CopiesFrom k image ap := by
  obtain ⟨cert⟩ := counted i
  exact i.supervisorCertified k cert code.onBoard fits reserved h

section
variable [platform : Board] [Reset.StubWindow]
    {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {target : File} {fw : Nat}

/-- The template and linked image are checked once, independently of the target bank. -/
theorem familyThroughFormat {a : Reset.Args} (layout : Family.Layout dt target)
    (fits : Runtime.stubFits machine image target fw a harts = true) :
    ∃ (s : Selection machine target a.blob fw a.hid.toNat) (ap : Nat),
      let n := ap+Metadata.suffixBlocks s.input.config
      s.input.bootTo s.index a image (s.input.formatPoint (GF := GF) s.index image n) ∧
        (∃ count, s.input.Result s.index image n count) ∧ s.input.CopiesFrom s.index image ap :=
  fromFamilyStub template layout code.onBoard fits

theorem familySupervisor {pa : PAddr} {hid : Nat} (layout : Family.Layout dt target)
    (fits : Runtime.deviceFits machine image target pa fw hid harts = true) :
    ∃ (s : Selection machine target pa fw hid) (ap : Nat),
      let n := ap+Metadata.suffixBlocks s.input.config
      s.input.supervisorTo s.index image (s.input.formatPoint (GF := GF) s.index image n) ∧
        (∃ count, s.input.Result s.index image n count) ∧ s.input.CopiesFrom s.index image ap :=
  fromFamilyDevice template layout code.onBoard fits

end

run_cmd do
  let deps := (← Lean.collectAxioms ``throughMemory) ++ (← Lean.collectAxioms ``throughReservations) ++
    (← Lean.collectAxioms ``throughRegions) ++
    (← Lean.collectAxioms ``throughFormat) ++ (← Lean.collectAxioms ``supervisorThroughFormat) ++
    (← Lean.collectAxioms ``familyThroughFormat) ++ (← Lean.collectAxioms ``familySupervisor)
  let unexpected := deps.filter fun n => n == ``sorryAx || n.toString.startsWith "M0."
  unless unexpected.isEmpty do
    throwError "unexpected client axioms {unexpected}"
  logInfo m!"checked RAM-independent traces for the 16-byte tuple at offset {(Family.bank dt).start}"
  logInfo m!"six memory regions checked at {total} blocks from find_node"
  logInfo m!"CPU extension loop checked over {featureBlocks} blocks"
  logInfo m!"launch to fmt::write checked with {harts} enabled harts"

end M0.ArgumentChecks
