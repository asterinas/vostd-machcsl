import Verification.M0.DirectPlan
import Verification.M0.Regression.RelocatedLaunch
import Verification.M0.Regression.RejectedRootNop
import Verification.M0.Regression.Board

/-! The relocated DTB advertises sparse IDs 3 and 0. The supervisor
and reset choices reach the same direct-map checkpoint for either
ID, including the default choice. Hart 4 has no valid placement. -/
namespace M0.RelocatedLaunch
open Lean MachCSL M0.Runtime M0.FileChecks DtbPlacement Kspace.Table M0.Runtime.Reloc Family
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

def resources : Resources := ⟨⟨0x80000000,0x08000000⟩,[3,0]⟩
def placement (hid : Nat) : Handoff := ⟨0x84148000,hid⟩

private theorem read : Runtime.discover tree = some resources := by kernel_rfl

theorem relocated : Traversal.Relocation M0.Reordered.traversal launchTraversal :=
  Traversal.Relocation.check (by kernel_rfl)

/-- Moving the root NOP preserves every proposed placement. The independent
argument query distinguishes these files before any plan can be used. -/
theorem queryBoundary (wanted reserve : Option Nat) :
    propose RelocatedSuffix.long wanted reserve = propose tree wanted reserve ∧
    ¬ BootFile RelocatedSuffix.long ∧ BootFile tree := by
  have old : Runtime.discover RelocatedSuffix.long = some resources := by kernel_rfl
  have size : RelocatedSuffix.long.size = tree.size := by kernel_rfl
  exact ⟨(propose_of_read old size wanted reserve).trans
    (propose_of_read read rfl wanted reserve).symm,RejectedRootNop.rejected,launchFile⟩

private theorem profile : Payloads.Profile image tree launchCertificate.route.children :=
  ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl,by decide +kernel,by kernel_rfl⟩

/-- The newly checked queries can immediately serve a family of RAM,
hart-ID, timebase and unobserved property edits. -/
theorem configured (ram : RamBank) (fields : List (Setting tree)) (xs : List (Payloads.Update tree)) :
    BootFile (Payloads.patch (Setting.applyAll ram fields) xs) :=
  profile.configure (c := launchCertificate) (by decide +kernel) (by decide +kernel) ram fields xs

/-- The relocated fixture stores two address cells and one size cell.
Use the original ID order and the supplied RAM tuple for any request. -/
theorem forBank (ram : RamBank) (base : ram.base < 2^64) (capacity : ram.size < 2^32)
    (wanted reserve : Option Nat) :
    BootFile (withBank tree ram) ∧
    propose (withBank tree ram) wanted reserve = some (planFor tree ⟨ram,[3,0]⟩ wanted reserve) := by
  have decoded := discover_withBank (by decide +kernel) (by decide +kernel)
    (by unfold Edit.packed; decide +kernel) (by kernel_rfl) (by kernel_rfl) read base capacity
  exact ⟨configured ram [] [],propose_of_read decoded (Setting.size ram []) wanted reserve⟩

private def config := resources.config tree 0x84148000 0x200000
private def planned (hid : Nat) :=
  {launchPlan.get (by kernel_rfl) with supervisor := some (placement hid), reset := some (placement hid)}

private theorem selected (wanted : Option Nat) (ok : wanted.getD 3 ∈ resources.ids) :
    propose tree wanted none = some (planned (wanted.getD 3)) := by
  rw [replan_eq launchPlan_eq]
  cases wanted with
  | none => kernel_rfl
  | some id =>
    change id ∈ [3,0] at ok
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ok
    rcases ok with rfl | rfl <;> kernel_rfl

private theorem ready : DirectReady config := by decide +kernel

theorem endpoint : Boot.Linear.count config = 2 ∧ (Boot.Linear.tailPage config).level = 2 ∧
    Boot.Linear.Fill.endAt config = config.limit.toNat ∧
    (Boot.DescriptorMap.guard config).index = 1 ∧
    (Boot.DescriptorMap.width config).width = 4096 ∧
    Boot.DescriptorMap.mappedLeaves config = 512 ∧ Boot.DescriptorMap.bytesLeft config = 0 ∧
    Boot.KernelStart.prepared config = true ∧ Boot.KernelStart.finalPC config = Boot.KernelMap.nextPC := by decide +kernel

section
variable [Board] {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem kernel [BootWindow] : KernelSafety (GF := GF) tree :=
  kernelSafety launchFile

theorem start [Reset.StubWindow] (host : resources.Covered machine)
    (wanted : Option Nat) (ok : wanted.getD 3 ∈ resources.ids) (reset : Bool) :
    DirectAt (GF := GF) tree 0x200000 (placement (wanted.getD 3)) reset Boot.KernelMap.nextPC := by
  let hid := wanted.getD 3
  have picked : (if reset then (planned hid).reset else (planned hid).supervisor) =
      some (placement hid) := by cases reset <;> rfl
  rw [← endpoint.2.2.2.2.2.2.2.2]
  exact (launchFile.directPlan (GF := GF) (selected wanted ok) host reset picked ready).2

end

theorem removed (m : MachineConfig) (fw hid : Nat) (absent : hid ∉ resources.ids) :
    (¬ ∃ pa, LaunchConditions m image tree pa fw hid) ∧
    (¬ ∃ a : Reset.Args, ResetConditions m image tree fw a ∧ a.hid.toNat = hid) := by
  have no (pa : PAddr) (launchable : LaunchConditions m image tree pa fw hid) : False :=
    absent ((Resources.launch_iff read rfl).mp launchable).2.2.2.2.1
  constructor
  · exact fun ⟨pa,launchable⟩ => no pa launchable
  · rintro ⟨a,launchable,rfl⟩
    exact no _ (ResetConditions.launch_iff.mp launchable)

example (m : MachineConfig) (fw : Nat) : ¬ ∃ pa, LaunchConditions m image tree pa fw 4 :=
  (removed m fw 4 (by decide)).1

section
regression_board (M0.Regression.machineAt 4 128)
example {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx] (reset : Bool) :
    DirectAt (GF := GF) tree 0x200000 (placement 3) reset Boot.KernelMap.nextPC :=
  start (by decide +kernel) none (by decide) reset
end

run_cmd do
  let allowed ← Lean.collectAxioms ``Runtime.fromCertifiedStub
  for name in [``BootFile.directPlan,``kernel,``start,``removed,``endpoint,``relocated,
      ``queryBoundary,``configured,``forBank] do
    unless ← Archive.permitted allowed name do throwError "{name} added proof dependencies"

end M0.RelocatedLaunch
