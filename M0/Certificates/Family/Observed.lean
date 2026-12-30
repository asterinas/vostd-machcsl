import M0.Certificates.Family.PayloadProfile
import M0.Certificates.Family.Reprobe

/-! A selected CPU path is enough for a cache when the target preserves the
bytes that control that path. In particular no editable status slot, one-to-one
correspondence between probed and counted CPUs, or common ISA mask is needed. -/
namespace M0.Runtime.Reloc.Family.Observed
open MachCSL

def accepts (src dt : File) : Bool := agrees (probeMask src) src dt

/-- Changes to status payloads may alter both the ISA path and the number
of allocated CPU-local pages. The child cursors, names and call lengths
remain reusable under the scan mask. -/
def sameLayout (src dt : File) : Bool := agrees (scanMask src) src dt

structure Profile (img : Image) (src : File) where
  children : Child.Schedule
  certifies : ∀ {dt : File}, accepts src dt = true → Certifies img dt
  reprobe : ∀ {dt : File} {blocks : Nat} {ms : Feature.Masks},
    sameLayout src dt = true →
    metadata img dt (schedule img dt children) (FromFile.harts dt) = true →
    Feature.Verified img dt blocks ms → Certifies img dt

def Profile.of_certificate {img : Image} {src : File} {ms : Feature.Masks}
    {c : Family.Certificate img src (FromFile.harts src) ms}
    (p : Payloads.Profile img src c.route.children) : Profile img src := by
  refine ⟨c.route.children,?_,?_⟩
  · intro dt hit
    have same : Agreement (probeMask src) src dt := Agreement.check hit
    exact p.reuse (c := c) same.toScan same
  intro dt blocks masks hit cpu isa
  have a : Agreement (scanMask src) src dt := Agreement.check hit
  exact c.certifyWith a (a.offset p.parser) cpu isa

end M0.Runtime.Reloc.Family.Observed
