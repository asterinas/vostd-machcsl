import M0.Runtime.Reloc.Family.Statuses
import M0.Runtime.Reloc.Family

/-! Lift a shared CPU loop proof to the two M0 entry contracts.
The target file contributes byte checks and boot constraints only. -/

namespace M0.Runtime
open MachCSL LeanRV64D Reloc Metadata Iris

namespace Reloc.Family

variable {img : Image} {src dt : File} {n target : Nat}

/-- The per-layout ISA proof is independent of the target active set. -/
structure LoopProof (img : Image) (src : File) where
  plan : Feature.Plan
  valid : plan.valid img src

namespace Certificate

variable (c : Certificate img src n) (proof : LoopProof img src)

def acceptsLoop (dt : File) (target : Nat) : Bool :=
  c.accepts dt target && proof.plan.supports src dt

def reuseLoop (ok : c.acceptsLoop proof dt target = true) : Reloc.Certificate img dt target := by
  simp only [acceptsLoop,accepts,Bool.and_eq_true,decide_eq_true_eq] at ok
  have scans := Agreement.check ok.1.1.1
  exact c.reconfigure scans ok.1.1.2 ok.1.2 (Feature.Plan.verify proof.valid scans ok.2)

/-- Build a certificate directly from symbolic choices. The CPU file check
establishes the enabled count for the ordinary allocation path. -/
def forStatuses (enabled : Nat → Bool)
    (a : Agreement (scanMask src) src dt) (hs : Edit.packed src) (hp : Edit.packed dt)
    (bounds : Feature.Slots src proof.plan.rounds)
    (active : ∃ r ∈ proof.plan.rounds, enabled r.pos = true)
    (parser : parserClear (scanMask src) src = true)
    (cpu : let file := Feature.assign enabled dt proof.plan.rounds
           metadata img file (schedule img file c.route.children) target = true) :
    Reloc.Certificate img (Feature.assign enabled dt proof.plan.rounds) target :=
  let scans := Feature.unchanged enabled a bounds
  c.reconfigure scans (scans.offset parser) cpu
    (Feature.Plan.forAllStatuses enabled proof.valid a hs hp bounds active)

end Certificate
end Reloc.Family

open Reloc.Family
variable [platform : Board] {dt src : File} {pa : PAddr} {fw hid harts target : Nat}
    {img : Image} {a : Reset.Args} [Reset.StubWindow] {hlc : HasLC}
    {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cert : Family.Certificate img src harts) (proof : LoopProof img src)

theorem fromLoopDevice (ok : cert.acceptsLoop proof dt target = true) (linked : Linked img)
    (fits : deviceFits machine img dt pa fw hid target = true) :
    ∃ (s : Selection machine dt pa fw hid) (ap : Nat),
      let n := ap+suffixBlocks s.input.config
      s.input.supervisorTo s.index img (s.input.formatPoint (GF := GF) s.index img n) ∧
        (∃ count, s.input.Result s.index img n count) ∧ s.input.CopiesFrom s.index img ap :=
  fromCertifiedDevice (cert.reuseLoop proof ok) linked fits

theorem fromLoopStub (ok : cert.acceptsLoop proof dt target = true) (linked : Linked img)
    (fits : stubFits machine img dt fw a target = true) :
    ∃ (s : Selection machine dt a.blob fw a.hid.toNat) (ap : Nat),
      let n := ap+suffixBlocks s.input.config
      s.input.bootTo s.index a img (s.input.formatPoint (GF := GF) s.index img n) ∧
        (∃ count, s.input.Result s.index img n count) ∧ s.input.CopiesFrom s.index img ap :=
  fromCertifiedStub (cert.reuseLoop proof ok) linked fits

end M0.Runtime
