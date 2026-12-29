import M0.Code.PoolImage
import M0.Runtime.Metadata.Borrow.Initial

/-! CPU-local list counters read by the order-three search. -/
namespace M0.Runtime.Kspace.Pool.Miss
open MachCSL M0.Early

def countVA (i : Nat) := KA.localPool + 8 + BitVec.ofNat 64 (32 * i + 16)
def countPA (i : Nat) := physical (countVA i)
def Empty (m : Memory) := ∀ i, 3 ≤ i → i < 18 → Report.Word m (countPA i) 8 0

end M0.Runtime.Kspace.Pool.Miss
