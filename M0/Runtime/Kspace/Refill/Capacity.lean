import M0.Runtime.Kspace.Pool.Transfer.Eval.Counter
import M0.Runtime.Kspace.Refill.View

/-! The next split can allocate fresh list IDs in either pool.
The bound includes both children of every recursive transfer. -/
namespace M0.Runtime.Kspace.Refill
open MachCSL M0.Early Allocation Metadata FrameAllocator
open Pool.Transfer.Pools (current_source execute_source)

set_option maxRecDepth 65536
set_option maxHeartbeats 1400000

theorem Source.sourceBound {img : Image} {b : BootConfig} {s : State}
    (src : Source img b s) (ordinary : ¬ recursive b) :
    (view b).g.source.toNat ≤ 65 + 33 * 2^31 := by
  have issued : (model b).source.toNat ≤ 33 := src.published.stored.issued.source.2
  have top := (Pool.GlobalSearch.selected_spec (model b) (req := 3) (by decide)).upper
  have upper : (current b).source.toNat ≤ 65 :=
    Nat.le_trans (current_source (model b) 3 (by omega)) (by omega)
  unfold view
  split
  · next move =>
      have small : order b < 32 := Nat.lt_of_not_ge (fun bad => ordinary ⟨move,bad⟩)
      have bound : 2^(order b) ≤ 2^31 := Nat.pow_le_pow_right (by decide) (by omega)
      have prev : (Pool.Transfer.Pools.initial (current b)).g.source.toNat ≤ 65 := upper
      have final := execute_source (Pool.Transfer.Pools.initial (current b)) (order b) small (by omega)
      omega
  change (current b).source.toNat ≤ _
  omega

theorem Source.capacity {img : Image} {b : BootConfig} {s : State}
    (src : Source img b s) (ordinary : ¬ recursive b) :
    (view b).g.source.toNat + 32 ≤ 2^63-1 := by
  have := src.sourceBound ordinary
  omega

end M0.Runtime.Kspace.Refill
