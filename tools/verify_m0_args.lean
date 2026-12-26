import M0.Runtime.Reloc.Certified
import M0.Runtime.Reloc.VirtRoute
import MachCSL.Binary.Embed

/-! Prove the launch-to-format path from a linked ELF and a DTB.
The addresses of the DTB and the RAM configuration remain symbolic. -/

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
    let some (dest,t) := Reloc.step program d pc state
      | throwError "unsupported symbolic operation in block {i} at {pc}"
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

def checked (d : Data) (endCheck : Cut → Prop) (c : Cut) : List (Nat × Cut) → Prop
  | [] => Cut.advance d c 0 = some c ∧ endCheck c
  | (n,q)::rest => Cut.advance d c n = some q ∧ checked d endCheck q rest

variable {d : Data} {endCheck : Cut → Prop} {c q : Cut} {n : Nat} {xs : List (Nat × Cut)}

private theorem push (eq : Cut.advance d c n = some q) (tail : checked d endCheck q xs) :
    checked d endCheck c ((n,q)::xs) := ⟨eq,tail⟩

private theorem assemble (h : checked d endCheck c xs) :
    ∃ t, Cut.advance d c (xs.map Prod.fst).sum = some t ∧ endCheck t := by
  induction xs generalizing c with
  | nil => exact ⟨c,h⟩
  | cons x xs ih =>
    obtain ⟨left,right⟩ := h
    obtain ⟨t,k,last⟩ := ih right
    simp only [List.map_cons,List.sum_cons]
    exact ⟨t,Cut.combine left k,last⟩

end

def input := Reloc.Args.data image dt
def start := Reloc.Args.start dt

elab "args_trace%" : term => propose input start M0.Args.returnPC

def parts : List (Nat × Cut) := args_trace%

theorem certificate : checked input Reloc.Args.Final start parts := by
  repeat' refine push (by as_aux_lemma => kernel_rfl) ?_
  exact ⟨by kernel_rfl,by decide +kernel⟩

def blocks := (parts.map Prod.fst).sum

theorem trace : Reloc.Args.Verified image dt blocks := assemble certificate

section
local instance : Runtime.Stack.Window := Runtime.Stack.Window.deep

elab "reserve_trace%" : term =>
  propose (Discover.data image dt) (Reserve.start dt) Runtime.Geometry.CollectStart.pc

elab "initrd_trace%" : term =>
  propose (Reserve.initData image dt) Reserve.initStart Runtime.Geometry.CollectEnd.pc

def first : List (Nat × Cut) := reserve_trace%
def second : List (Nat × Cut) := initrd_trace%

theorem reserve : checked (Discover.data image dt) (fun c => Reserve.empty c = true)
    (Reserve.start dt) first := by
  repeat' refine push (by as_aux_lemma => kernel_rfl) ?_
  exact ⟨by kernel_rfl,by decide +kernel⟩

theorem initrd : checked (Reserve.initData image dt) (fun c => Reserve.noInitrd c = true)
    Reserve.initStart second := by
  repeat' refine push (by as_aux_lemma => kernel_rfl) ?_
  exact ⟨by kernel_rfl,by decide +kernel⟩

def lookupBlocks := (first.map Prod.fst).sum
def initrdBlocks := (second.map Prod.fst).sum

theorem tableTrace : Reserve.Verified image dt lookupBlocks initrdBlocks :=
  ⟨by decide +kernel,assemble reserve,assemble initrd⟩

end

elab "feature_trace%" : term =>
  propose (Feature.data image dt) Feature.start Feature.stop

def featureParts : List (Nat × Cut) := feature_trace%

theorem features : checked (Feature.data image dt) Feature.Final Feature.start featureParts := by
  repeat' refine push (by as_aux_lemma => kernel_rfl) ?_
  exact ⟨by kernel_rfl,by decide +kernel⟩

def featureBlocks := (featureParts.map Prod.fst).sum

theorem featureTrace : Feature.Verified image dt featureBlocks := assemble features

open Reloc.Child

elab "cpu_flags%" : term => do
  let some flags := Route.flags dt | throwError "invalid device tree"
  return toExpr flags

def enabled : List Bool := cpu_flags%
def harts := (enabled.filter id).length
def route := Route.virt enabled

private theorem cons_ok {dt : File} {parent expected n pos : Nat} {first : Bool}
    {x : Item} {xs : List Item}
    (head : x.valid image dt first parent pos = true)
    (tail : Reloc.Child.verify image dt parent expected xs false x.step.stop (n+x.kind.delta) = true) :
    Reloc.Child.verify image dt parent expected (x::xs) first pos n = true :=
  Bool.and_eq_true_iff.mpr ⟨head,tail⟩

local macro "check_children" : tactic => `(tactic|
  (refine Bool.and_eq_true_iff.mpr ⟨by as_aux_lemma => kernel_rfl, ?_⟩
   refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
   repeat' refine cons_ok (by as_aux_lemma => kernel_rfl) ?_
   kernel_rfl))

theorem cpuTrace : route.valid image dt harts = true := by check_children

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

theorem memoryCert : Discover.check image dt = true := by kernel_rfl

def evidence : Reloc.Certificate image dt harts :=
  ⟨blocks,lookupBlocks,initrdBlocks,featureBlocks,route,trace,memoryCert,tableTrace,
    globals,featureTrace,cpuTrace⟩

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

run_cmd do
  let deps := (← Lean.collectAxioms ``throughMemory) ++ (← Lean.collectAxioms ``throughReservations) ++
    (← Lean.collectAxioms ``throughRegions) ++
    (← Lean.collectAxioms ``throughFormat) ++ (← Lean.collectAxioms ``supervisorThroughFormat)
  let unexpected := deps.filter fun n => n == ``sorryAx || n.toString.startsWith "M0."
  unless unexpected.isEmpty do
    throwError "unexpected client axioms {unexpected}"
  logInfo m!"six memory regions checked at {total} blocks from find_node"
  logInfo m!"CPU extension loop checked over {featureBlocks} blocks"
  logInfo m!"launch to fmt::write checked with {harts} enabled harts"

end M0.ArgumentChecks
