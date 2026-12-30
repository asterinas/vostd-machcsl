import M0.Certificates.Family.Observed

/-! A selected execution may itself serve as an observed profile.
A failed eligibility or parser check simply leaves this certificate
available for its own input. No ISA branch is inferred on a miss. -/
namespace M0.Runtime.Reloc.Family.Observed
open MachCSL Feature.Choices

def Profile.extract {img : Image} {src : File} {ms : Feature.Masks}
    (c : Family.Certificate img src (FromFile.harts src) ms) :
    Option (Profile img src) := do
  let q := c.route.children
  if ok : parserClear (scanMask src) src = true ∧ Payloads.protects src = true ∧
      (Fdt.parse src).any (fun t => t.children.all (Payloads.eligibility (probeMask src))) = true ∧
      (probeMask src).before (Fdt.word src 12) ∧
      fixedReads img src (probeMask src) q.items q.start = true then
    return Profile.of_certificate (c := c) ⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1,ok.2.2.2.2⟩
  none

end M0.Runtime.Reloc.Family.Observed
