import Verification.M0.Boot

/-! Prove both launch contracts for every selection of enabled CPUs
using the same file certificate and the same metadata checks. -/
namespace M0.FileChecks
open Lean MachCSL M0.Runtime M0.Runtime.Reloc
open M0.Artifact (image code)
open Family.FromFile

set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

def choices : Family.Selections ready.certificate dt :=
  (ready.selections? (Family.Agreement.refl _ _)).get (by kernel_rfl)

theorem discovered (on : Nat → Bool) :
    Runtime.discover (choices.layout.file on) =
      some ⟨choices.layout.resources.ram,choices.layout.ids on⟩ ∧
      (choices.layout.ids on).length = choices.layout.harts on :=
  choices.layout.decoded on

section
variable [Board] [Reset.StubWindow] {hlc : Iris.HasLC}
    {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {pa : PAddr} {fw hid : Nat} {a : Reset.Args}

variable (on : Nat → Bool)

theorem supervisorFor
    (fits : deviceFits machine image (choices.layout.file on) pa fw hid (choices.layout.harts on) = true) :
    ∃ (s : Selection machine (choices.layout.file on) pa fw hid) (ap : Nat),
      let n := ap+Metadata.suffixBlocks s.input.config
      s.input.supervisorTo s.index image (s.input.formatPoint (GF := GF) s.index image n) ∧
        (∃ count, s.input.Result s.index image n count) ∧ s.input.CopiesFrom s.index image ap :=
  choices.supervisor on code.onBoard fits

theorem resetFor
    (fits : stubFits machine image (choices.layout.file on) fw a (choices.layout.harts on) = true) :
    ∃ (s : Selection machine (choices.layout.file on) a.blob fw a.hid.toNat) (ap : Nat),
      let n := ap+Metadata.suffixBlocks s.input.config
      s.input.bootTo s.index a image (s.input.formatPoint (GF := GF) s.index image n) ∧
        (∃ count, s.input.Result s.index image n count) ∧ s.input.CopiesFrom s.index image ap :=
  choices.reset on code.onBoard fits

end

run_cmd do
  for (name,basis) in [(``supervisor,``Runtime.fromCertifiedDevice),
                       (``reset,``Runtime.fromCertifiedStub),
                       (``supervisorFor,``Runtime.fromCertifiedDevice),
                       (``resetFor,``Runtime.fromCertifiedStub)] do
    let deps ← Lean.collectAxioms name
    let allowed ← Lean.collectAxioms basis
    let extra := deps.filter fun n => n == ``sorryAx || !allowed.contains n
    unless extra.isEmpty do throwError "{name} added proof dependencies {extra}"
  logInfo m!"Checked reset and supervisor paths to fmt::write for all valid selections (enabled in file = {harts dt}, CPU slots = {choices.layout.isa.plan.rounds.length})"

end M0.FileChecks
