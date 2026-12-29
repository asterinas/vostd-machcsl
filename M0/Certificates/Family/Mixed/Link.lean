import M0.Certificates.Family.Mixed.Proof
import M0.Certificates.Family.Coverage
import M0.Certificates.Family.Nodes

/-! Transport the parser and ISA execution to a new board of the same
layout. Recompute the inexpensive property checks and the hart count
from the target. No instruction interpreter occurs in `accepts`. -/
namespace M0.Runtime.Reloc.Family.Mixed
open MachCSL Feature.Mixed

set_option maxHeartbeats 4400000
set_option maxRecDepth 32768

def accepts (img : Image) (src dt : File) (q : Child.Schedule) (p : Script) : Bool :=
  agrees (scanMask src) src dt && agrees (mask src p.steps) src dt &&
  bankSignature dt == bankSignature src &&
  p.supports src dt && metadata img dt (schedule img dt q) (FromFile.harts dt)

def Profile (img : Image) (src : File) (q : Child.Schedule) (p : Script) : Prop :=
  ∀ {dt : File}, accepts img src dt q p = true → Certifies img dt

theorem profile {img : Image} {src : File} {n : Nat} {p : Script}
    {ms : Feature.Masks} (c : Certificate img src n ms) (valid : p.valid img src) :
    Profile img src c.route.children p := by
  intro dt ok r read _
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨scan,fixed⟩,field⟩,allowed⟩,cpu⟩ := ok
  rw [← FromFile.harts_eq read]
  have a := Agreement.check scan
  exact ⟨c.reconfigure a field cpu (Script.verify valid a (Agreement.check fixed) allowed)⟩

end M0.Runtime.Reloc.Family.Mixed
