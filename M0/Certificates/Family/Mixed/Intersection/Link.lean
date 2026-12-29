import M0.Certificates.Family.Mixed.Intersection.Proof

/-! The ordinary program executes the intersection and increments
the diagnostic counter, independent of the preceding CPU choices. -/
namespace M0.Runtime.Reloc.Feature.Mixed.Intersection
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped Family

set_option maxHeartbeats 4800000
set_option maxRecDepth 32768

theorem Valid.path {img : Image} {src dt : File} {tail resume : Cut} {cpu : Masks}
    (ok : Valid img src tail resume cpu) (a : Agreement (scanMask src) src dt)
    (incoming : Masks) :
    Path (data img dt) (masked tail incoming) (masked resume (cpu.meet incoming)) 4 := by
  have hit := ok incoming
  rw [transition,firstBlock_eq,contribution_eq] at hit
  obtain ⟨_,first,last⟩ := Option.bind_eq_some_iff.mp hit
  intro e bank m st
  exact Path.trans (Path.trans (Path.ofAdvance ((a.features img).advance_ok first))
    (Counter.valid dt last)) (reorder _ _ _ _)

end M0.Runtime.Reloc.Feature.Mixed.Intersection
