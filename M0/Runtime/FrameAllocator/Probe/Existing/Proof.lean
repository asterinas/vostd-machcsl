import M0.Runtime.FrameAllocator.Insertion.Install
import M0.Runtime.FrameAllocator.Probe.Existing.Spec
import M0.Runtime.FrameAllocator.Probe.Hit

namespace M0.Runtime.FrameAllocator.Probe.Existing
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata

theorem skip {s t : State} {id : PAddr} {k : Nat} (checked : Checked s t k id id true) :
    Early.run comparePC t compare imageBank = some (exitPC,t) := by
  obtain ⟨_,ne,current⟩ := checked.compared rfl
  exact Insertion.Inspect.compareRun (p := Insert.entry) (t := t) (xs := compare)
    (by kernel_rfl) (by decide +kernel) (by decide +kernel) ne current

end M0.Runtime.FrameAllocator.Probe.Existing
