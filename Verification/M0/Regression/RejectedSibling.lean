import Verification.M0.External
import Verification.M0.Regression.Bytes
import M0.Certificates.Rejected

/-! A legal FDT_NOP token separates two CPU children. The specification
still finds two harts. The linked skip_node instead branches to its
unexpected-token diagnostic before the argument parser can return. -/
namespace M0.RejectedSiblingChecks
open Lean MachCSL LeanRV64D M0.Runtime M0.Runtime.Reloc Family M0.ConfigChecks M0.FileChecks
open M0.Artifact (image)
open M0.Regression (rawBytes fileExpr word)

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

elab "between_cpu%" : term => do
  let raw := rawBytes dt2
  let pos := Fdt.word dt2 8 + 968
  let shifted := MachCSL.Binary.File.pack (raw.extract 0 pos ++ word 4 ++ raw.extract pos raw.size)
  return fileExpr (Edit.write (Edit.write (Edit.write shifted 4 4 shifted.size)
    12 4 (Fdt.word dt2 12 + 4)) 36 4 (Fdt.word dt2 36 + 4))

def tree : File := between_cpu%

theorem resources : Runtime.discover tree = some ⟨⟨0x80000000,2^26⟩,[0,1]⟩ := by
  kernel_rfl

local instance : Stack.Window := .whole

elab "diagnostic_trace%" : term =>
  proposeCuts (scanMask tree) (Reloc.Args.data image tree) (Reloc.Args.start tree)
    Diagnostic.sibling

private def proposed : List (Nat × Cut) := diagnostic_trace%

elab "sibling_parts%" : term => do
  let some xs := Rejected.splitLast (Reloc.Args.data image tree) (Reloc.Args.start tree) proposed 6
    | throwError "expected a boundary at the return from the first CPU child"
  return toExpr xs

def parts : List (Nat × Cut) := sibling_parts%

theorem route : Rejected.Prefix .unexpectedChild image tree parts := by
  unfold Rejected.Prefix
  repeat' refine Rejected.checked.cons (by as_aux_lemma => kernel_rfl) ?_
  exact ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl⟩

theorem rejected : ¬ BootFile tree := route.rejects resources (by decide)

theorem reaches [platform : Board] {pa : PAddr} {fw : Nat}
    (i : Input machine tree pa fw) {allowHigh : Bool}
    (geom : Geometry.Suitable i.config allowHigh) (ok : i.tailOK image = true)
    (mapped : pa.toNat + tree.size ≤ 2^39) :
    ∃ t, program.run i.config.ram KA.nodeFind (i.commonStart image) (parts.map Prod.fst).sum =
      some (Diagnostic.sibling,t) ∧ t.regs.get 12 = 1 ∧
        t.regs.get 13 = 0x02000000 ∧ t.regs.get 14 = 0x01000000 :=
  route.reaches i geom ok mapped

run_cmd do
  let allowed ← Lean.collectAxioms ``Runtime.fromCertifiedStub
  for name in [``route,``rejected,``reaches] do
    let deps ← Lean.collectAxioms name
    let extra := deps.filter fun n => n == ``sorryAx || !allowed.contains n
    unless extra.isEmpty do throwError "{name} added proof dependencies {extra}"
end M0.RejectedSiblingChecks
