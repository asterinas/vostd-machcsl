import M0.Runtime.Kspace.Table.Boot.KernelMap.Return
import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Allocate.Finish
import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Outcome

/-! The kernel cursor reuses existing machine-code sites of the
descriptor cursor, with a different root index and source address. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelMap
open DescriptorMap

theorem included : fullRows ⊆ DescriptorMap.openRows := by
  have inProbe : rows ⊆ DescriptorMap.probeRows := by
    intro x hit
    simp only [rows,probeRows,Linear.Fill.selectionRows,Linear.Fill.lookupRows,
      List.mem_append] at hit ⊢
    grind only
  intro x hit
  have transfers := @Allocate.transferIncluded x
  have second := @Allocate.secondIncluded x
  simp only [fullRows,program,requestRows,allocationRows,Allocate.stageRows,List.mem_append] at hit
  apply List.mem_append.mpr
  by_cases seen : x ∈ rows
  · exact .inl (inProbe seen)
  right
  apply DescriptorMap.more
  simp only [List.mem_append]
  grind only

end M0.Runtime.Kspace.Table.Boot.KernelMap
