import Verification.M0.Regression.SkipComparison
import M0.Certificates.Family.Queries.FindNext.Read

/-! Derive the call on the CPU subtree from the header and the DTB.
An extra child moves the call to a different offset. Both trees use
the same comparison proofs and the same root path. -/
namespace M0.SkipCpusEntry
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family Family.Queries FindNext M0.SkipComparison
open M0.Artifact (image)
open M0.RelocatedSuffix (long)

local instance : Stack.Window := .whole
set_option maxHeartbeats 64000000
set_option maxRecDepth 65536

def shifted : File := extra_child% long

theorem resources : Runtime.discover shifted = some ⟨⟨0x80000000,0x08000000⟩,[3,0]⟩ := by kernel_rfl
theorem acceptedShifted : accepted shifted = true := by kernel_rfl
theorem routeShifted : scan shifted = some (284,1036,1) := by kernel_rfl

theorem fits : Fits site image long (Opening.limit long) := by
  constructor <;> first | decide +kernel | unfold SkipReturn.MaskLiteral;kernel_rfl

theorem fitsShifted : Fits site image shifted (Opening.limit shifted) := by
  constructor <;> first | decide +kernel | unfold SkipReturn.MaskLiteral;kernel_rfl

theorem entry :
    ∃ n sample, At site image long 1228 268 (opening.blocks+n) sample ∧
      Node site image long (scanMask long) 1228 268 1020 1 :=
  (Library.entry checked acceptedLong routeLong fits).2.2

run_cmd do
  let allowed ← Lean.collectAxioms ``Runtime.fromCertifiedStub
  for name in [``SkipProperty.Valid.parse,``SkipProperty.argsDescriptor,``FindNext.Extends.run,
      ``FindNext.Called.sibling,``Ordinary.Prologue.reject,``Opening.enter,``Library.sound,
      ``Chain.enter,``Library.entry,``resources,``routeShifted,``entry] do
    let deps ← Lean.collectAxioms name
    let extra := deps.filter fun n => n == ``sorryAx || !allowed.contains n
    unless extra.isEmpty do throwError "{name} added proof dependencies {extra}"
end M0.SkipCpusEntry
