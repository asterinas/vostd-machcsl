import M0.Runtime.Transport.Route
import M0.Runtime.Geometry.Merge
import M0.Runtime.Geometry.Selection

/-! Match both normalization and allocator selection to the blocks in
the boot dispatcher. The source schedules include all repeated visits.
Equality of all sites also checks the boundaries of the final blocks. -/

namespace M0.Runtime.Geometry
open MachCSL LeanRV64D M0.Early M0.Regions.Normalize

set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

private def entries (table : Blocks) (indices : List Nat) : List PAddr :=
  indices.filterMap fun k => ((table[k]?).bind List.head?).map Site.pc

def mergeEntries := entries Merge.all Merge.indices

theorem mergeSites : program.flatten mergeEntries = some Merge.program := by kernel_rfl
theorem selectSites (p : Selection.Route) :
    program.flatten (Selection.entries p) = some (Selection.sites p) := by
  cases p <;> kernel_rfl

theorem mergeCount : mergeEntries.length = 180 := by decide +kernel

theorem mergeRoute {bank : RamBank} {s t : State} (covered : View.backed bank s.mem)
    (exec : Early.run afterCopy s Merge.program = some (Copy.entry,t)) :
    program.run bank afterCopy s 180 = some (Copy.entry,t) := by
  rw [← mergeCount]
  exact Replay.Program.of_sites mergeSites (View.sites_bank covered exec)

theorem selectRoute (p : Selection.Route) {bank : RamBank} {s t : State} (covered : View.backed bank s.mem)
    (exec : Early.run Allocator.checkPC s (Selection.sites p) = some (Allocator.retPC,t)) :
    program.run bank Allocator.checkPC s (Selection.entries p).length = some (Allocator.retPC,t) := by
  exact Replay.Program.of_sites (selectSites p) (View.sites_bank covered exec)

end M0.Runtime.Geometry
