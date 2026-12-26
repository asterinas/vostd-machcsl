import M0.Runtime.Transport.Suffix
import M0.Runtime.TailMemoryBudget

/-! The RAM layout places both variable spans after the hart slot. The
remaining saved words and ELF spans have fixed linker addresses. -/
namespace M0.Runtime.Input
open MachCSL LeanRV64D M0.Early M0.Regions.Normalize

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw)

theorem body_clear (img : Image) (ra : PAddr) (r q : RegMap)
    (layout : (layoutFor i.config).Valid) :
    Simulation.clear Rust.hartPA 4 (i.tailBody img ra r q) := by
  have ap : Rust.hartPA.toNat < Tail.apPA.toNat := by decide +kernel
  have addr : Rust.hartPA.toNat < pa.toNat := by
    have hp : pa.toNat = i.config.dtbStart :=
      (congrArg BitVec.toNat i.address.symm).trans i.supported.valid.dtb_toNat
    rw [hp]
    rw [Tail.apStart i.config] at ap
    exact Nat.lt_trans ap layout.gap
  intro s hs
  simp only [tailBody, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [Span.covers, ne_eq, Bool.and_eq_true, decide_eq_true_eq]
  all_goals try decide +kernel
  · exact fun h => (Nat.not_le.mpr addr) h.1
  · exact fun h => (Nat.not_le.mpr ap) h.1

end M0.Runtime.Input
