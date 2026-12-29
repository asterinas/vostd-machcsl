import M0.Runtime.Search
import M0.Code.LinkedProgram
import M0.DeviceTree.FindArgs

/-! Block entry keys are distinct. The allocator epilogue, the root NOP
loop, string and property loops, and the ISA intersection share
123 instruction addresses.
The static union contains each address once,
and any selected subset retains that property. -/

namespace M0.Runtime.Coverage
open MachCSL M0.Runtime.Replay

set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

variable {bank : RamBank} {pc : PAddr} {s : Early.State} {n : Nat}
    {out : PAddr × Early.State} {last : Seen}

theorem linkedKeys : (Keys program).Nodup :=
  distinctKeys 0 _ (by decide +kernel)

theorem linkedRows : program.rows.length = 4764 ∧
    (Find.pcs ++ allPCs program).Nodup :=
  ⟨by decide +kernel, (Early.fresh_sound 0 _ (by decide +kernel)).1⟩

theorem distinctCount : (allPCs program).length = 4641 := by decide +kernel

theorem checked (h : run program bank pc s n = some (out, last)) :
    program.run bank pc s n = some out ∧
    (Find.pcs ++ pcs program last).Nodup ∧
    (Find.pcs ++ pcs program last).length = 478 + count program last ∧
    ∀ q, q ∈ pcs program last ↔ Visited program bank pc s n q := by
  refine ⟨?_, ?_, ?_, exact_pcs linkedKeys h⟩
  · rw [← run_eq, h]; rfl
  · exact linkedRows.2.sublist ((subset_all program last).append_left _)
  · rw [List.length_append, Find.count.1]
    rfl

end M0.Runtime.Coverage
