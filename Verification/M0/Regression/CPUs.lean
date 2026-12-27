import Verification.M0.Trace
import M0.Runtime.Reloc.Family.Settings
import M0.Runtime.Reloc.Family.Choices.Launch

/-! Exercise the trace certificate on the two-slot QEMU tree. Lake
builds Trace for the same M0_ARGS_DTB before checking these variants. -/
namespace M0.CpuChecks
open MachCSL M0.Runtime M0.Runtime.Reloc

set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

open M0.Artifact (image)
def src := ArgumentChecks.dt

def route : Child.Route := ArgumentChecks.route

def firstOff := (Family.withStatus src 0 false).get (by decide +kernel)
def secondOff := (Family.withStatus src 1 false).get (by decide +kernel)

def shared : Family.LoopProof image src :=
  (ArgumentChecks.featureProof.loop? ArgumentChecks.features).get (by kernel_rfl)

private def allFailed := (Family.withStatus firstOff 1 false).get (by decide +kernel)
example : shared.plan.supports src allFailed = false := by kernel_rfl

/-- Keep the slot names, change both reg cells, timebase and RAM together. -/
private def change (file : File) : Option File := do
  let a ← Family.withId file 0 3
  let b ← Family.withId a 1 13
  let t ← Family.withTimebase b 12000000
  return Family.withBank t ⟨0x80000000,8 * 2^30⟩

def both := (change src).get (by decide +kernel)
def only13 := (change firstOff).get (by decide +kernel)
def only3 := (change secondOff).get (by decide +kernel)

example : Runtime.discover both = some ⟨⟨0x80000000,8 * 2^30⟩,[3,13]⟩ := by kernel_rfl
example : Runtime.discover only13 = some ⟨⟨0x80000000,8 * 2^30⟩,[13]⟩ := by kernel_rfl
example : Runtime.discover only3 = some ⟨⟨0x80000000,8 * 2^30⟩,[3]⟩ := by kernel_rfl

-- The original fixed-path guard rejects a status change. The loop proof
-- instead selects the corresponding local arm on every iteration.
example : Family.agrees (Family.probeMask src) src only13 = false := by kernel_rfl
example : Family.agrees (Family.probeMask firstOff) firstOff only3 = false := by kernel_rfl
example : Family.agrees (Family.scanMask src) src (Family.Edit.put src 0 0) = false := by kernel_rfl

example : shared.plan.blocks src both = 15480 := by kernel_rfl
example : shared.plan.blocks src only13 = 10652 := by kernel_rfl
example : shared.plan.blocks src only3 = 10652 := by kernel_rfl

def board : MachineConfig := ⟨16,⟨0x80000000,8 * 2^30⟩⟩
local instance cpuBoard : Board := ⟨board,
  ⟨⟨by decide,by decide,⟨by decide,by decide⟩,by decide⟩,by decide,by decide,by decide⟩⟩
local instance cpuWindow : Reset.StubWindow where
  below := by decide
  covered := ⟨by decide,by decide⟩
  base := rfl

def pa : PAddr := 0x27fe00000

example : deviceFits machine image only13 pa 0x200000 3 1 = false := by kernel_rfl
example : deviceFits machine image only3 pa 0x200000 13 1 = false := by kernel_rfl
example : deviceFits machine image both pa 0x200000 3 1 = false := by kernel_rfl
private def duplicate := (Family.withId both 0 13).get (by decide +kernel)
example : deviceFits machine image duplicate pa 0x200000 13 2 = false := by kernel_rfl

section
variable (c : Family.Certificate image src 2) (plan : c.route = route)
include plan

theorem sameStatus : c.acceptsLoop shared both 2 = true := by
  unfold Family.Certificate.acceptsLoop Family.Certificate.accepts
  rw [plan]
  kernel_rfl

theorem firstFailed : c.acceptsLoop shared only13 1 = true := by
  unfold Family.Certificate.acceptsLoop Family.Certificate.accepts
  rw [plan]
  kernel_rfl

theorem secondFailed : c.acceptsLoop shared only3 1 = true := by
  unfold Family.Certificate.acceptsLoop Family.Certificate.accepts
  rw [plan]
  kernel_rfl

variable {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (linked : Runtime.Linked image)
include linked

def Reached (file : File) (hid : Nat) :=
  ∃ (s : Selection machine file pa 0x200000 hid) (ap : Nat),
    let n := ap + Metadata.suffixBlocks s.input.config
    s.input.supervisorTo s.index image (s.input.formatPoint (GF := GF) s.index image n) ∧
      (∃ count, s.input.Result s.index image n count) ∧ s.input.CopiesFrom s.index image ap

theorem sparseBoot : Reached (GF := GF) both 13 :=
  fromLoopDevice c shared (sameStatus c plan) linked (by kernel_rfl)

theorem firstFailedBoot : Reached (GF := GF) only13 13 :=
  fromLoopDevice c shared (firstFailed c plan) linked (by kernel_rfl)

theorem secondFailedBoot : Reached (GF := GF) only3 3 :=
  fromLoopDevice c shared (secondFailed c plan) linked (by kernel_rfl)

end

open M0.Runtime.Reloc.Family

private def left := (Slot.find src 0).get (by decide +kernel)
private def right := (Slot.find src 1).get (by decide +kernel)
private def clock := (timebaseField src).get (by decide +kernel)
private def fields : List (Setting src) :=
  [(left.regField,3),(right.regField,13),(clock,12000000)]

example : Setting.Disjoint fields := by decide +kernel
example : Setting.applyAll board.ram fields = both := by kernel_rfl

/-- The two slots describe a subset of the board, with independent choices
of status and sparse physical IDs. The count is computed from these choices. -/
def choices : Selections ArgumentChecks.family both :=
  (ArgumentChecks.selections? (base := both)
    (Agreement.check (by kernel_rfl))).get (by kernel_rfl)

def layout := choices.layout

theorem anySelection (on : Nat → Bool) :
    Runtime.discover (layout.file on) = some ⟨board.ram,layout.ids on⟩ ∧
    (layout.ids on).length = layout.harts on := by
  rw [← show layout.resources.ram = board.ram from by kernel_rfl]
  exact layout.decoded on

private def secondOnly (off : Nat) :=
  (layout.isa.plan.rounds.drop 1).any (fun r => r.pos == off)

private def firstOnly (off : Nat) := !secondOnly off

example : deviceFits machine image (layout.file (fun _ => false)) pa 0x200000 3 0 = false :=
  by kernel_rfl
example : layout.file firstOnly = only3 := by kernel_rfl
example : layout.file secondOnly = only13 := by kernel_rfl
example : layout.harts secondOnly = 1 := by kernel_rfl

variable {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem selectedBoot (on : Nat → Bool) (hid : Nat)
    (fits : deviceFits machine image (layout.file on) pa 0x200000 hid (layout.harts on) = true) :
    Reached (GF := GF) (layout.file on) hid :=
  choices.supervisor on Artifact.code.onBoard fits

theorem movedBoot : Reached (GF := GF) both 13 := by
  rw [← show layout.file (fun _ => true) = both from by kernel_rfl]
  exact selectedBoot (fun _ => true) 13 (by kernel_rfl)

theorem live13 : Reached (GF := GF) only13 13 := by
  rw [← show layout.file secondOnly = only13 from by kernel_rfl]
  exact selectedBoot secondOnly 13 (by kernel_rfl)

theorem live3 : Reached (GF := GF) only3 3 := by
  rw [← show layout.file firstOnly = only3 from by kernel_rfl]
  exact selectedBoot firstOnly 3 (by kernel_rfl)

run_cmd do
  let old ← Lean.collectAxioms ``M0.Runtime.fromCertifiedDevice
  for proof in [``anySelection,``selectedBoot,``movedBoot,``live13,``live3] do
    let deps ← Lean.collectAxioms proof
    let new := deps.filter fun ax => ax == ``sorryAx || !old.contains ax
    Lean.logInfo m!"{proof} additional dependencies {new}"
    unless new.isEmpty do throwError "unexpected dependencies"

end M0.CpuChecks
