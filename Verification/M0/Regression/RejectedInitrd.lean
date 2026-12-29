import Verification.M0.External
import Verification.M0.Regression.Bytes
import M0.Certificates.Rejected

/-! Equal initrd bounds describe a module with no bytes. The linked
reader reaches the successful pair branch. It does not reach the
missing-module branch required by the current allocator proof. -/
namespace M0.RejectedInitrdChecks
open Lean MachCSL LeanRV64D M0.Runtime M0.Runtime.Reloc Family M0.ConfigChecks M0.FileChecks
open M0.Artifact (image)
open M0.Regression (rawBytes fileExpr word)

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

elab "empty_initrd%" : term => do
  let pos := Fdt.word dt2 8 + 1796
  let k := Fdt.word dt2 32
  let first := "linux,initrd-start\x00".toUTF8
  let names := first ++ "linux,initrd-end\x00".toUTF8
  let bound := fun key => word 3 ++ word 8 ++ word key ++ word 0 ++ word 0x81000000
  let props := bound k ++ bound (k + first.size)
  let bytes := rawBytes dt2
  let shifted := MachCSL.Binary.File.pack (bytes.extract 0 pos ++ props ++
    bytes.extract pos bytes.size ++ names)
  return fileExpr (Edit.write (Edit.write (Edit.write (Edit.write shifted 4 4 shifted.size)
    12 4 (Fdt.word dt2 12 + props.size)) 32 4 (k + names.size)) 36 4 (Fdt.word dt2 36 + props.size))

def tree : File := empty_initrd%

theorem resources : Runtime.discover tree = some ⟨⟨0x80000000,2^26⟩,[0,1]⟩ := by
  kernel_rfl

local instance : Stack.Window := .whole

elab "initrd_trace%" : term =>
  proposeCuts (scanMask tree) (Reloc.Args.data image tree) (Reloc.Args.start tree)
    Diagnostic.initrd

def parts : List (Nat × Cut) := initrd_trace%

theorem route : Rejected.Prefix (.module 0x81000000 0x81000000) image tree parts := by
  unfold Rejected.Prefix
  repeat' refine Rejected.checked.cons (by as_aux_lemma => kernel_rfl) ?_
  exact ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩

theorem rejected : ¬ BootFile tree := route.rejects resources (by decide)

theorem reaches [platform : Board] {pa : PAddr} {fw : Nat}
    (i : Input machine tree pa fw) {allowHigh : Bool}
    (geom : Geometry.Suitable i.config allowHigh) (ok : i.tailOK image = true)
    (mapped : pa.toNat + tree.size ≤ 2^39) :
    ∃ t, program.run i.config.ram KA.nodeFind (i.commonStart image) (parts.map Prod.fst).sum =
      some (Diagnostic.initrd,t) ∧ t.regs.get 9 = 0x81000000 ∧ t.regs.get 11 = 0x81000000 :=
  route.reaches i geom ok mapped

run_cmd do
  let allowed ← Lean.collectAxioms ``Runtime.fromCertifiedStub
  for name in [``route,``rejected,``reaches] do
    let deps ← Lean.collectAxioms name
    let extra := deps.filter fun n => n == ``sorryAx || !allowed.contains n
    unless extra.isEmpty do throwError "{name} added proof dependencies {extra}"
end M0.RejectedInitrdChecks
