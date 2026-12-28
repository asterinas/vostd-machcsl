import M0.Runtime.Reloc.Select

/-! Compose the extension probe with the allocator, logger and CPU
counting prologue. The selected instruction count follows the layout. -/

variable {allowHigh : Bool}

namespace M0.Runtime.Input
open MachCSL LeanRV64D M0.Early Geometry Reloc

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) {img : Image} {n m budget : Nat}

def untilAllocator (img : Image) (budget : Nat) :=
  Select.search KA.nodeFind pa dt img i.config (i.commonStart img) budget

def ISAProbe (img : Image) (n m : Nat) : Prop :=
  ∀ s, i.AtExtension img n s → Select.Reached KA.extensionInit pa dt img i.config s m

theorem probeOfSearch (found : ∀ s, i.AtExtension img n s →
    Select.search KA.extensionInit pa dt img i.config s budget = some m) :
    i.ISAProbe img n m := fun s initial => Select.found initial.space (found s initial)

theorem probeOfPrefix (h : Suitable i.config allowHigh)
    (found : i.untilAllocator img budget = some (n+m)) : i.ISAProbe img n m := by
  intro s initial
  exact (Select.splitAt initial.reached).mp
    (Select.found (i.spaceCommon img (i.plan h).end_le) found)

theorem afterRegionsOfProbe (h : Suitable i.config allowHigh) (ok : i.tailOK img = true)
    (probe : i.ISAProbe img n m) :
    i.AfterRegions img n (m+Geometry.Selection.toCpus i.config) := by
  intro s initial
  exact Select.cpus (i.plan h) h (Reserve.top ok) (probe s initial)

theorem reachFromAllocator (h : Suitable i.config allowHigh) (ok : i.tailOK img = true)
    (found : i.untilAllocator img budget = some n) :
    Snapshot.Reached pa dt img i.config (i.commonStart img) (n+Geometry.Selection.toCpus i.config) :=
  Select.cpus (i.plan h) h (Reserve.top ok)
    (Select.found (i.spaceCommon img (i.plan h).end_le) found)

end M0.Runtime.Input
