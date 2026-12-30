import Verification.M0.Automatic
import Verification.M0.Regression.QuerySuffix

/-! The reservation search has to inspect the nested node headers,
but skips the value of the timer property. Use the ordinary payload
mask for this call and the broader suffix mask for both /chosen calls. -/
namespace M0.QuerySuffix
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family M0.FileChecks
open Traversal.Fields

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

-- Three padded node headers (8, 12, 16) and a 12-byte property header.
def payload : Hole := ⟨suffix.start + 8 + 12 + 16 + 12, 8⟩

def edited : File := Edit.write target payload.start payload.size 0x0123456789abcdef

example : Fdt.word target (payload.start-12) = 3 ∧
    Fdt.word target (payload.start-8) = 8 ∧
    Fdt.word edited payload.start = 0x01234567 ∧
    Fdt.word edited (payload.start+4) = 0x89abcdef := by decide +kernel

example : accepts target edited [] = true := by kernel_rfl
example : accepts source edited [] = false := by kernel_rfl
example : accepts source edited [suffix] = true := by kernel_rfl
example : accepts target source [] = false := by kernel_rfl

check_guarded_query target, reservations hiding [] as regions

verify_input edited as mixed

run_cmd do
  for (name,proof) in [(``mixedArguments,``args),(``mixedInitrd,``rd),(``mixedReservations,``regions)] do
    let some body := (← getConstInfo name).value? (allowOpaque := true)
      | throwError "Missing generated proof {name}"
    unless body.getUsedConstants.contains proof do throwError "{name} missed {proof}"
  let allowed ← Lean.collectAxioms ``Runtime.fromCertifiedStub
  for proof in [``regions,``mixed] do
    unless ← Archive.permitted allowed proof do throwError "{proof} added proof dependencies"

example : mixedPlan.any (fun p => p.supervisor.isSome && p.reset.isSome) = true := by kernel_rfl

end M0.QuerySuffix
