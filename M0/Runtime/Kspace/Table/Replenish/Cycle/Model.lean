import M0.Runtime.Kspace.Table.Replenish.Admissible
import M0.Runtime.Kspace.Refill.Capacity

/-! The constructor needs at most sixty-four order-three batches.
Each split consumes at most 32 shared list IDs. The check therefore
inspects only the branch direction and the chosen physical block;
the ID bound follows from the boot allocation and split depths. -/
namespace M0.Runtime.Kspace.Table.Replenish.Cycle
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open Pool.Transfer.Pools (View)

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

variable {img : Image} {b : BootConfig} {s : State} {y : View} {d k : Nat}

def Budget (y : View) (k : Nat) := y.g.source.toNat + 32*k ≤ 2^63 - 1

theorem initial (src : Refill.Source img b s) (ordinary : ¬ Refill.recursive b)
    (bound : k ≤ 64) : Budget (Refill.view b) k := by
  have := src.sourceBound ordinary
  unfold Budget
  omega

theorem Budget.room (h : Budget y (k+1)) : y.g.source.toNat + 32 ≤ 2^63 - 1 := by
  unfold Budget at h
  omega

theorem Budget.step (h : Budget y (k+1)) (shared : y.g.source = y.l.source) :
    Budget (after y) k := by
  have room := h.room
  have step : (after y).g.source.toNat ≤ y.g.source.toNat + 32 := by
    rw [after]
    split
    · rename_i hit
      rw [shared] at room ⊢
      have cost : y.l.source.toNat + (order y - 3) ≤ 2^63 - 1 := by omega
      have bound := Pool.Transfer.Global.Advanced.distribute
        (m := Pool.Stock.pop y.l (order y)) (req := 3) (k := order y) (localBlock y) cost
      exact Nat.le_trans bound.upper (show y.l.source.toNat + (order y - 3) ≤ _ from by omega)
    have top := (Pool.GlobalSearch.selected_spec y.g (req := 3) (by decide)).upper
    exact Nat.le_trans (Pool.Transfer.Pools.current_source y.g 3 (by omega)) (by omega)
  unfold Budget at *
  omega

/-- Number of order-three requests still needed, including the partial last batch. -/
def rounds (i : Nat) := (512 - i + 7) / 8

def prefixLength (b : BootConfig) (d : Nat) (y : View) : Nat → Nat
  | 0 => 0
  | k+1 => if Eligible b d y then prefixLength b d (after y) k + 1 else 0

def check (b : BootConfig) (d : Nat) (y : View) (k : Nat) :=
  prefixLength b d y k == k

theorem check_succ : check b d y (k+1) =
    (decide (Eligible b d y) && check b d (after y) k) := by
  by_cases h : Eligible b d y <;> simp [check,prefixLength,h]

theorem checked (ok : check b d y (k+1) = true) (room : Budget y (k+1)) :
    Admissible b d y ∧ check b d (after y) k = true := by
  rw [check_succ,Bool.and_eq_true] at ok
  exact ⟨⟨room.room,of_decide_eq_true ok.1⟩,ok.2⟩

end M0.Runtime.Kspace.Table.Replenish.Cycle
