import M0.Runtime.FrameAllocator.PushChunk.More.Code
import M0.Runtime.FrameAllocator.PushChunk.Support

/-! Reuse the first insertion's ELF windows. Only the comparison
after a tracked lookup and the occupied-list branch are new. -/
namespace M0.Runtime.FrameAllocator.PushChunk.More
open MachCSL M0.Early

set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

private theorem probe (b : BootConfig) (lo : PAddr) (k : Nat) :
    ∀ x ∈ Probe.Existing.route b lo k, x ∈ Probe.route b lo k ++ Probe.Existing.rows := by
  intro x hx
  unfold Probe.Existing.route at hx
  unfold Probe.route
  split at hx
  · rename_i yes
    rw [ite_eq_left yes]
    exact (List.mem_append.mp hx).elim
      (fun old => List.mem_append_left _ (List.mem_append_left _ old)) (List.mem_append_right _)
  rename_i no
  rw [ite_eq_right no]
  exact List.mem_append_left _ hx

private theorem front :
    ∀ x ∈ PushFront.More.rows, x ∈ PushFront.rows ++ PushFront.More.extra := by
  have back : PushFront.More.replace = PushFront.empty.drop 3 := by kernel_rfl
  intro x hx
  simp only [PushFront.More.rows,PushFront.rows,PushFront.endRows,List.mem_append] at hx ⊢
  rcases hx with (((((head | tag) | extra) | edit) | links) | finish)
  · exact .inl (.inl (.inl head))
  · exact .inl (.inl (.inr (.inl tag)))
  · exact .inr extra
  · refine .inl (.inr (.inl (.inl ?_)))
    obtain ⟨site,mem,rfl⟩ := List.mem_map.mp edit
    rw [back] at mem
    exact List.mem_map_of_mem (List.mem_append_left _ ((List.drop_sublist _ _).subset mem))
  · exact .inl (.inr (.inl (.inr links)))
  exact .inl (.inr (.inr finish))

theorem support (b : BootConfig) (lo : PAddr) (k : Nat) :
    ∀ x ∈ (Insert.rows ++ Enlist.rows) ++ Probe.Existing.route b lo k ++ PushFront.More.rows,
      x ∈ rows := by
  intro x hx
  have original := PushChunk.support b lo k x
  simp only [List.mem_append] at original hx
  rw [rows,extra,List.mem_append,List.mem_append]
  rcases hx with ((start | inspect) | push)
  · exact .inl (original (.inl (.inl start)))
  · exact (List.mem_append.mp (probe b lo k x inspect)).elim
      (fun old => .inl (original (.inl (.inr old)))) (fun add => .inr (.inl add))
  exact (List.mem_append.mp (front x push)).elim (fun old => .inl (original (.inr old)))
    (fun add => .inr (.inr add))

end M0.Runtime.FrameAllocator.PushChunk.More
