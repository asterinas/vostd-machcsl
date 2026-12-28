import M0.Runtime.Early.EarlyObserve

/-! The ELF table and name, and the DTB structure and strings,
are four independent byte samples. Each call site supplies its samples. -/
namespace M0.Early

structure Samples where
  table : Sample
  names : Sample
  structureBlock : Sample
  strings : Sample

namespace Samples

variable (s : Samples)

def projectRO (ro : Bytes) := s.names.overlay (s.table.overlay ro)
def projectDT (dt : Bytes) := s.strings.overlay (s.structureBlock.overlay dt)

def matchesBytes (ro dt : Bytes) : Bool :=
  s.table.matchesBytes ro && s.names.matchesBytes ro &&
    s.structureBlock.matchesBytes dt && s.strings.matchesBytes dt

theorem project_eq (ro dt : Bytes) (h : s.matchesBytes ro dt = true) :
    s.projectRO ro = ro ∧ s.projectDT dt = dt := by
  simp only [matchesBytes, Bool.and_eq_true] at h
  obtain ⟨⟨⟨ht, hn⟩, ha⟩, hb⟩ := h
  simp only [projectRO, projectDT, Sample.overlay_eq _ _ ht, Sample.overlay_eq _ _ hn,
    Sample.overlay_eq _ _ ha, Sample.overlay_eq _ _ hb, and_self]

end Samples
end M0.Early
