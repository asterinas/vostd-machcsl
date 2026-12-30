import M0.Certificates.Family.Coverage
import M0.Certificates.Family.Nodes

/-! Reuse all parser paths except the ISA probe when CPU statuses change.
The target's processor count is checked against both the compiled CPU
classifier and the independent resource decoder. The new ISA execution
can have any length and final mask. -/
namespace M0.Runtime.Reloc.Family
open MachCSL

theorem Certificate.certifyWith {img : Image} {src dt : File} {n blocks : Nat}
    {old current : Feature.Masks} (c : Certificate img src n old)
    (scan : Agreement (scanMask src) src dt) (field : bankSignature dt = bankSignature src)
    (cpu : metadata img dt (schedule img dt c.route.children) (FromFile.harts dt) = true)
    (isa : Feature.Verified img dt blocks current) : Certifies img dt := by
  intro r read _
  rw [← FromFile.harts_eq read]
  exact ⟨c.reconfigure scan field cpu isa⟩

end M0.Runtime.Reloc.Family
