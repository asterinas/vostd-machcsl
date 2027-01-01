import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Regions.Loop

/-! Link the initial capacity check, optional empty exit and each
repeated tag test. No memory changes along either exit. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap.Regions
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open M0.Regions.Normalize
open PadIntegral (Read)
open Report (Word)
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

variable {b : BootConfig} {s t u v z : State} {a lo hi : PAddr}
    {n i j : Nat} {rs : List Region} {m : Memory}

theorem execute (h : Ready s.mem n i) :
    ∃ u, Route sites entry s (target n i) u ∧ Post s u n i := by
  have start := beginRun h
  by_cases empty : n = 0
  · have absent : ¬i < n := by omega
    rw [ite_eq_left (by simp [empty])] at start
    rw [target,ite_eq_right absent]
    exact ⟨_,(Route.exactRun start).left _,rfl,fun k other => (measuredKeeps s n k other).1,
      fun impossible => False.elim (absent impossible)⟩
  rw [ite_eq_right (by simp [empty])] at start
  have initState : Active s (seeded s n) n 0 :=
    ⟨rfl,fun k other => (measuredKeeps s n k other).2,rfl,rfl,rfl⟩
  obtain ⟨u,path,out⟩ := loop h initState (by omega) (by omega)
  exact ⟨u,(Route.exactRun start).append ((Route.exactRun (initRun h)).append path),out⟩

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Regions
