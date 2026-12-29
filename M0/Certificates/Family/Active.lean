import M0.Certificates.Family.Coverage

/-! Reuse one executed ISA traversal on a compatible file whenever a
possible launch forces the same active set. A single CPU slot is the
simplest example. An all-disabled tree has no launch to certify. -/
namespace M0.Runtime.Reloc.Family
open MachCSL Feature Feature.Canonical

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

def StatusFields (src : File) : Prop :=
  ∀ h ∈ (scanMask src).fields,
    h ∈ (probeMask src).fields ∨ h ∈ (offsets src).map (fun i => (⟨i,5⟩ : Hole))

theorem statusFields_of_inventory {src : File} (ok : Raw.inventory src = true) :
    StatusFields src := by
  obtain ⟨tree,parsed,checks⟩ := (Option.any_eq_true _ _).mp ok
  obtain ⟨valid,order⟩ := Bool.and_eq_true_iff.mp checks
  intro h member
  simp only [scanMask,probeMask,editableFields,cpuFields,parsed,List.mem_append] at member ⊢
  rcases member with (shared | node) | payload
  · exact .inl (.inl (.inl shared))
  · obtain ⟨x,hx,found⟩ := List.mem_flatMap.mp node
    cases named : x.named "cpu" with
    | false => simp [named] at found
    | true =>
      simp only [named,ite_true,List.mem_append] at found
      rcases found with reg | status
      · exact .inl (.inl (.inr (List.mem_flatMap.mpr ⟨x,hx,by simp [named,reg]⟩)))
      have test := List.all_eq_true.mp valid x hx
      simp only [Raw.binding,named,Bool.not_true,Bool.false_eq_true,ite_false,Bool.and_eq_true] at test
      obtain ⟨p,loc,len⟩ := (Option.any_eq_true _ _).mp test.1.1.1.1.1.1
      change h ∈ ((x.get "status").map fun v => Hole.mk v.off v.len).toList at status
      have size := beq_iff_eq.mp len
      simp [loc,size] at status
      refine .inr (List.mem_map.mpr ⟨Census.position x,?_,?_⟩)
      · rw [← beq_iff_eq.mp order]
        exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hx,named⟩)
      · simpa [Census.position,loc] using status.symm
  · exact .inl (.inr payload)

namespace FixedStatuses
variable {img : Image} {src dt : File} {n : Nat} {ms : Feature.Masks}
    {c : Family.Certificate img src n ms}
    (cache : FixedStatuses c)

include cache in
theorem sameProbe (ok : Raw.compatible src dt = true)
    (same : ∀ i ∈ offsets src, Raw.on dt i = Raw.on src i) :
    Agreement (probeMask src) src dt := by
  obtain ⟨valid,status⟩ := Bool.and_eq_true_iff.mp ok
  have a := Agreement.check valid
  rw [Raw.offsets_eq a cache.checks.parser,List.all_eq_true] at status
  refine ⟨a.size,a.header,?_⟩
  intro j hj out
  by_cases clear : ∀ i ∈ offsets src, (⟨i,5⟩ : Hole).outside j 1
  · refine a.bytes j hj ⟨out.1,?_⟩
    intro h hh
    rcases statusFields_of_inventory cache.checks.inventory h hh with masked | slot
    · exact out.2 h masked
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp slot
    exact clear i hi
  obtain ⟨i,bad⟩ := Classical.not_forall.mp clear
  obtain ⟨mem,overlap⟩ := Classical.not_forall.mp bad
  have left := Raw.hit_of_encoded (status i mem) (cache.checks.samples i mem)
  have right := Raw.hit_of_encoded (cache.encoded i mem).1 (cache.checks.samples i mem)
  rw [same i mem] at left
  simp only [hit,StatusWidth.size,List.all_eq_true,List.mem_range,beq_iff_eq] at left right
  simp only [Hole.outside] at overlap
  have eq := (left (j - i) (by omega)).symm.trans (right (j - i) (by omega))
  rwa [Nat.add_sub_of_le (show i ≤ j by omega)] at eq

include cache in
theorem singleton {i : Nat}
    (one : offsets src = [i]) (on : Raw.on src i = true)
    (ok : Raw.compatible src dt = true) : Certifies img dt := by
  intro r read active
  have a := Agreement.check (Bool.and_eq_true_iff.mp ok).1
  have count := Raw.decoded cache.checks.parser cache.checks.inventory ok read
  have enabled : Raw.on dt i = true := by
    rw [count,Raw.count,Raw.offsets_eq a cache.checks.parser,one] at active
    cases h : Raw.on dt i with
    | false => simp [h] at active
    | true => rfl
  have matchesOn : ∀ j ∈ offsets src, Raw.on dt j = Raw.on src j := by
    rw [one]
    simpa only [List.mem_singleton,forall_eq] using enabled.trans on.symm
  exact cache.file a (cache.sameProbe ok matchesOn) r read active

end FixedStatuses
end M0.Runtime.Reloc.Family
