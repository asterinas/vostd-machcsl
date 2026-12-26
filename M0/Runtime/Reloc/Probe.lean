import M0.Runtime.Reloc.Select

/-! On the below-4-GiB selection branch the only execution obligation
between publication and CPU counting is the extension probe. The next
53 blocks follow from the allocator and logger proofs. -/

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

theorem probeOfPrefix (h : Suitable i.config)
    (found : i.untilAllocator img budget = some (n+m)) : i.ISAProbe img n m := by
  intro s initial
  exact (Select.splitAt initial.reached).mp
    (Select.found (i.spaceCommon img (i.plan h).capacity) found)

theorem afterRegionsOfProbe (h : Suitable i.config) (ok : i.tailOK img = true)
    (top : i.config.ram.limit < 2^32) (probe : i.ISAProbe img n m) :
    i.AfterRegions img n (m+53) := by
  intro s initial
  exact Select.cpus (i.plan h) h top (Reserve.top ok) (probe s initial)

theorem reachFromAllocator (h : Suitable i.config) (ok : i.tailOK img = true)
    (top : i.config.ram.limit < 2^32) (found : i.untilAllocator img budget = some n) :
    Snapshot.Reached pa dt img i.config (i.commonStart img) (n+53) :=
  Select.cpus (i.plan h) h top (Reserve.top ok)
    (Select.found (i.spaceCommon img (i.plan h).capacity) found)

end M0.Runtime.Input
