import M0.Certificates.Family.Mixed.Selected.Spec

/-! Join consecutive selected ISA probes with the actual code that
intersects their extension words. RAM size, timebase and hart IDs may
vary under the usual masked-byte agreement. -/
namespace M0.Runtime.Reloc.Feature.Mixed.Selected
open MachCSL Family

set_option maxHeartbeats 4400000
set_option maxRecDepth 32768

variable {img : Image} {src dt : File} {c : Cut}

theorem Chain.run {book : List Scan} {masks : Masks} {tail : Pieces} {vs : List Visit}
    (code : book.all Scan.checked = true) (fixed : Agreement (probeMask src) src dt)
    (ok : Chain img src book tail masks c vs) :
    ∃ t, Path (data img dt) c t ((vs.map Visit.blocks).sum + length tail) ∧
      FinalFor masks t := by
  induction ok with
  | done last =>
    rw [List.map_nil,List.sum_nil,Nat.zero_add]
    exact part (fixed.features img) last
  | more head _ ih =>
    obtain ⟨u,first,entry⟩ := part (fixed.features img) head
    obtain ⟨t,rest,post⟩ := ih
    rw [List.map_cons,List.sum_cons,Nat.add_assoc]
    exact ⟨t,Path.trans (Path.trans first (unframe (ScanRef.path code fixed entry))) rest,post⟩

end M0.Runtime.Reloc.Feature.Mixed.Selected
