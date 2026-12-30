import M0.Runtime.Kspace.Pool.Success.Spec
import M0.Runtime.Kspace.Pool.Save.Spec
import M0.Runtime.Kspace.Cache.Seed

/-! The selected global block is the only data handed to the caller.
All CPU-local pool headers and the caller's eight spills survive. -/
namespace M0.Runtime.Kspace.Pool.Success.Outside
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

variable {s t : Memory}
    (keep : ∀ {q n x}, Word s q n x → Outside q n → Word t q n x)

include keep

theorem localEmpty (old : Cache.LocalEmpty s) : Cache.LocalEmpty t := by
  have ok : ∀ i, Outside (Cache.poolWordPA i) 8 := by decide +kernel
  exact fun i => keep (old i) (ok i)

theorem saved {caller : RegMap} (old : ∀ x ∈ Save.spills caller, Word s (physical x.1) 8 x.2) :
    ∀ x ∈ Save.spills caller, Word t (physical x.1) 8 x.2 := by
  have ok : ∀ i ∈ Save.slots,
      Outside (physical (Pool.stack + i.2.signExtend 64)) 8 := by decide +kernel
  intro x hx
  have before := old x hx
  obtain ⟨i,hit,rfl⟩ := List.mem_map.mp hx
  exact keep before (ok i hit)

end M0.Runtime.Kspace.Pool.Success.Outside
