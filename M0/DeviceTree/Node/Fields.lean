import M0.DeviceTree.Structure

/-! Recover facts about the beginning of the structure block directly
from the device tree parser in the input contract. -/

namespace M0.Runtime.Node
open MachCSL

private theorem fields {dt : File} {h : Fdt.Header} (hh : Fdt.header dt = some h) :
    h.start = Fdt.word dt 8 ∧ h.stop = Fdt.word dt 8 + Fdt.word dt 36 := by
  unfold Fdt.header at hh
  obtain ⟨_, _, hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨_, _, hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨_, _, hh⟩ := Option.bind_eq_some_iff.mp hh
  cases hh
  exact ⟨rfl, rfl⟩

private theorem first {dt : File} {h : Fdt.Header} {tree : Fdt.Tree} {fuel : Nat}
    (hw : Fdt.walk dt h h.start [] {} fuel = some tree) :
    2 ≤ fuel ∧ (Fdt.word dt h.start = 1 ∨ Fdt.word dt h.start = 4) := by
  cases fuel with
  | zero => contradiction
  | succ fuel =>
    rw [Fdt.walk] at hw
    obtain ⟨_, _, hw⟩ := Option.bind_eq_some_iff.mp hw
    split at hw
    · rename_i htok
      refine ⟨?_, .inl htok⟩
      obtain ⟨_, _, hw⟩ := Option.bind_eq_some_iff.mp hw
      obtain ⟨_, _, hw⟩ := Option.bind_eq_some_iff.mp hw
      cases fuel
      · contradiction
      omega
    · contradiction
    · contradiction
    · rename_i htok
      refine ⟨?_, .inr htok⟩
      cases fuel
      · contradiction
      omega
    · contradiction
    · contradiction
    all_goals simp

theorem firstToken {m : MachineConfig} {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input m dt pa fw) :
    8 ≤ Fdt.word dt 36 ∧
    (Fdt.word dt (Fdt.word dt 8) = 1 ∨ Fdt.word dt (Fdt.word dt 8) = 4) := by
  obtain ⟨_, ht, _⟩ := Option.bind_eq_some_iff.mp i.decoded
  obtain ⟨_, hh, hw⟩ := Option.bind_eq_some_iff.mp ht
  have hp := first hw
  rw [(fields hh).1, (fields hh).2] at hp
  exact ⟨by omega, hp.2⟩

end M0.Runtime.Node
