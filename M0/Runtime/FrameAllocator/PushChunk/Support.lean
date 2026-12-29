import M0.Runtime.FrameAllocator.PushChunk.Code

/-! The second lookup reuses code fetched for the first one. Every
dynamic branch trace is backed by one unique set of ELF sites. -/
namespace M0.Runtime.FrameAllocator.PushChunk
open MachCSL M0.Early

set_option maxHeartbeats 850000
set_option maxRecDepth 65536

private theorem resolve (b : BootConfig) (a : PAddr) (x : Site)
    (h : x ∈ Resolve.trace b a) : x ∈ Resolve.sites false false ∨ x ∈ Resolve.error := by
  unfold Resolve.trace Resolve.sites at *
  split at h
  · simp only [Bool.false_eq_true,ite_false,List.mem_append] at h ⊢
    exact h.elim (fun first => .inl (.inl first)) .inr
  split at h
  · simp only [Bool.false_eq_true,ite_false,List.mem_append] at h ⊢
    exact h.elim (fun first => .inl (.inl first))
      (fun rest => rest.elim (fun second => .inl (.inr (.inl second))) .inr)
  exact .inl h

private def extra :=
  Probe.maximal ++ Probe.selectPool ++ Probe.locate ++ Resolve.error ++ Probe.status

private theorem lookup (b : BootConfig) (lo : PAddr) (k : Nat) (x : Site)
    (h : x ∈ Probe.lookup b lo k) : x ∈ Insert.after ∨ x ∈ extra := by
  simp only [Probe.lookup,Probe.untilLookup,List.mem_append] at h
  simp only [Insert.after,extra,List.mem_append]
  rcases h with (((first | locate) | find) | last)
  · right; left; left; left
    unfold Probe.selectSites at first
    split at first
    · exact .inl (List.mem_append_left _ first)
    exact List.mem_append.mp first
  · exact .inr (.inl (.inl (.inr locate)))
  · exact (resolve b _ x find).elim (fun old => .inl (.inl (.inr old)))
      (fun err => .inr (.inl (.inr err)))
  exact .inr (.inr last)

private theorem route_eq (b : BootConfig) (lo : PAddr) (k : Nat) :
    Probe.route b lo k =
      if k = 31 then code Probe.maximal else
        if Probe.assigned b lo k then code (Probe.lookup b lo k) ++ Probe.hit
        else code (Probe.lookup b lo k) := by
  unfold Probe.route Probe.trace Probe.approach Probe.hit
  by_cases top : k = 31
  · subst k; simp only [Probe.assigned,bne_self_eq_false,Bool.false_and,Bool.false_eq_true,
      ite_false,ite_true]
  rw [ite_eq_right top,ite_eq_right top]
  cases Probe.assigned b lo k <;> simp only [Bool.false_eq_true,ite_false,ite_true,List.append_assoc]

theorem contains (b : BootConfig) (lo : PAddr) (k : Nat) :
    ∀ x ∈ Probe.route b lo k, x ∈ Insert.rows ++ Probe.rows := by
  intro x hx
  change x ∈ (Insert.before ++ code Insert.after) ++ (code extra ++ Probe.hit)
  simp only [List.mem_append]
  have contained (run : x ∈ code (Probe.lookup b lo k)) :
      (x ∈ Insert.before ∨ x ∈ code Insert.after) ∨ (x ∈ code extra ∨ x ∈ Probe.hit) := by
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp run
    rcases lookup b lo k y hy with old | new
    · exact .inl (.inr (List.mem_map_of_mem old))
    exact .inr (.inl (List.mem_map_of_mem new))
  rw [route_eq] at hx
  split at hx
  · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    refine .inr (.inl (List.mem_map_of_mem ?_))
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ hy)))
  split at hx
  · exact (List.mem_append.mp hx).elim contained (fun h => .inr (.inr h))
  exact contained hx

theorem support (b : BootConfig) (lo : PAddr) (k : Nat) :
    ∀ x ∈ (Insert.rows ++ Enlist.rows) ++ Probe.route b lo k ++ PushFront.rows, x ∈ rows := by
  intro x hx
  simp only [rows,List.mem_append] at hx ⊢
  rcases hx with ((start | probe) | last)
  · exact .inl (.inl start)
  · exact (List.mem_append.mp (contains b lo k x probe)).elim
      (fun old => .inl (.inl (.inl old))) (fun r => .inl (.inr r))
  exact .inr last

end M0.Runtime.FrameAllocator.PushChunk
