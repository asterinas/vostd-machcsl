import Verification.M0.Regression.SkipEnter
import M0.Certificates.Generation.SkipForest
import M0.Certificates.Family.Queries.SkipReturn.Walk

/-! Reuse the cut before the bus child of a skipped device. The byte
decoder finds a nested serial device and two additional stack frames.
After both recursive calls, find_node returns a miss and its caller
recognizes the next BEGIN_NODE. No intervening cut is supplied. -/
namespace M0.SkipReturnChecks
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family Family.Queries M0.SkipEnterCheck
open M0.Artifact (image)
open M0.RelocatedSuffix (long)

set_option maxHeartbeats 64000000
set_option maxRecDepth 65536
local instance : Stack.Window := .whole

check_skip_forest image, long, sample as devices

theorem bounds : (devicesSegment.start,devicesSegment.stop,devicesSegment.depth) =
    (232,264,2) := by kernel_rfl

private def out := KA.sp-0x31e8

private theorem context : SkipReturn.Search.Context data sample.model.cells
    (Stack.addr devicesSegment.top) (Stack.addr devicesSegment.point) out devicesSegment.saved := by
  refine ⟨by kernel_rfl,by kernel_rfl,by unfold SkipTail.Writable; decide +kernel,
    by decide +kernel,?_,by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
  unfold SkipReturn.Search.Live SkipReturn.Clear
  decide +kernel

theorem reachesNext [Board] {pa : PAddr} {fw : Nat} {high : Bool}
    (i : Input machine long pa fw) (geom : Geometry.Suitable i.config high)
    (ok : i.tailOK image = true) (mapped : pa.toNat + long.size ≤ 2^39) :
    ∃ n r st, program.run i.config.ram KA.nodeFind (i.commonStart image) (759+n+5) =
        some (FindTail.descend,⟨r,Reloc.Args.memory i image st⟩) ∧
      Early.read st (offset out) 8 = 0 ∧ Early.read st (offset (cur+8)) 8 = 960 := by
  have path := devices.search i geom ok mapped entry context (by decide +kernel)
    (by constructor <;> decide +kernel)
  rw [show Stack.addr devicesSegment.point = cur by kernel_rfl,
    show SkipTail.addr (devicesSegment.limit-devicesSegment.stop-4) = 960 by kernel_rfl] at path
  exact path

run_cmd do
  let allowed ← Lean.collectAxioms ``Runtime.fromCertifiedStub
  for name in [``SkipReturn.Forest.ofBytes,``SkipReturn.Forest.walk,``SkipReturn.Forest.query,
      ``SkipReturn.Checked.append,``SkipReturn.Checked.search,``devices,``reachesNext] do
    let deps ← Lean.collectAxioms name
    let extra := deps.filter fun n => n == ``sorryAx || !allowed.contains n
    unless extra.isEmpty do throwError "{name} added proof dependencies {extra}"
end M0.SkipReturnChecks
