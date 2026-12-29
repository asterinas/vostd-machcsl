import M0.Certificates.Family.PayloadProfile

/-! A selected CPU path is enough for a cache when the target preserves the
bytes that control that path. In particular no editable status slot, one-to-one
correspondence between probed and counted CPUs, or common ISA mask is needed. -/
namespace M0.Runtime.Reloc.Family.Observed
open MachCSL

def accepts (src dt : File) : Bool := agrees (probeMask src) src dt

/-- Keep the traversal schedule, instruction counts and selected ISA masks
inside the source proof. The caller only supplies two DTBs. -/
structure Profile (img : Image) (src : File) : Prop where
  certifies : ∀ {dt : File}, accepts src dt = true → Certifies img dt

theorem Profile.of_certificate {img : Image} {src : File} {ms : Feature.Masks}
    {c : Family.Certificate img src (FromFile.harts src) ms}
    (p : Payloads.Profile img src c.route.children) : Profile img src := by
  constructor
  intro dt hit
  have same : Agreement (probeMask src) src dt := Agreement.check hit
  exact p.reuse (c := c) same.toScan same

end M0.Runtime.Reloc.Family.Observed
