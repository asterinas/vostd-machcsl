import M0.Runtime.Input
import M0.DeviceTree.Capacity

/-! The decoder already proves lossless ID conversion and a lower
bound on the file size per hart. Transfer these results to the
machine input without repeating the structural walk. -/
namespace M0.Runtime
open MachCSL

theorem Input.fileHeader {m : MachineConfig} {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input m dt pa fw) :
    40 ≤ dt.size ∧ Fdt.word dt 0 = 0xd00dfeed ∧ Fdt.word dt 4 = dt.size := by
  obtain ⟨_,tree,_⟩ := Option.bind_eq_some_iff.mp i.decoded
  obtain ⟨_,hd,_⟩ := Option.bind_eq_some_iff.mp tree
  obtain ⟨_,first,_⟩ := Option.bind_eq_some_iff.mp hd
  simp only [guard,Pure.pure] at first
  split at first <;> try contradiction
  rename_i ok
  simpa only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,and_assoc] using ok

theorem Input.hartId_bound {m : MachineConfig} {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input m dt pa fw) (k : Fin i.config.harts) : (i.hart k).val < 2^32 :=
  (discover_limits i.decoded).2.2 _ (List.get_mem _ _)

theorem Input.count {m : MachineConfig} {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input m dt pa fw) : 0 < i.config.harts ∧ i.config.harts < 2^32 := by
  refine ⟨i.supported.valid.hartsPos, ?_⟩
  change i.resources.ids.length < _
  have size : dt.size < 2^32 := i.fileHeader.2.2 ▸ (show Fdt.word dt 4 < 2^32 from Fdt.be_lt dt 4 4)
  have bytes := discover_bytes i.decoded
  omega

end M0.Runtime
