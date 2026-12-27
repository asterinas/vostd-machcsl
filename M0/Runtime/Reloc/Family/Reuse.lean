import M0.Runtime.Reloc.Family.Choices
import M0.Runtime.Reloc.Family.CheckLoop

/-! Reuse the ISA plan already checked by the launch certificate.
Both the file-derived proof and a checked plan establish both branches.
A single trace cannot yield a LoopProof. Building a layout from it checks file properties
and the ordered correspondence with the processor census. -/
namespace M0.Runtime.Reloc
open MachCSL Family

def Feature.Evidence.loop? {img : Image} {src : File} :
    (e : Feature.Evidence) → e.Valid img src → Option (LoopProof img src)
  | .derived, ok => some ⟨Feature.Canonical.layout src,Feature.Canonical.sound ok.1⟩
  | .shared p, ok => some ⟨p,ok.1⟩
  | .trace _, _ => none

namespace Family

/-- A matching base may contain different memory and CPU properties.
The caller can prove agreement by the field update lemmas or byte checks. -/
def LoopProof.layout? {img : Image} {src base : File} (proof : LoopProof img src)
    (a : Agreement (scanMask src) src base) : Option (CpuLayout img src base) :=
  match h : Fdt.parse src, d : Runtime.discover base with
  | some tree, some resources =>
    let _ : Decidable (Edit.packed src) := by unfold Edit.packed; infer_instance
    let _ : Decidable (Edit.packed base) := by unfold Edit.packed; infer_instance
    if ok : Edit.packed src ∧ Edit.packed base ∧ parserClear (scanMask src) src = true ∧
        Feature.Slots src proof.plan.rounds ∧
        Feature.Census.layout src base proof.plan.rounds tree = true then
      some ⟨proof,tree,resources,ok.1,ok.2.1,a,ok.2.2.1,h,ok.2.2.2.1,ok.2.2.2.2,d⟩
    else none
  | _, _ => none

end Family
end M0.Runtime.Reloc
