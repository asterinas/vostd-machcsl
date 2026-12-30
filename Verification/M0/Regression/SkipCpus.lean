import M0.Certificates.Family.Queries.SkipEnter.Function.Read
import Verification.M0.Regression.SkipCpusEntry

/-! Skip the complete cpus node, including its three header properties
and the property lists of the CPU children. The ELF prefix ends at the
call. The node and property loops are established by structural
induction from the bytes, without a block count for the function body. -/
namespace M0.SkipCpusCheck
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family Family.Queries
open M0.RelocatedSuffix (long)
open M0.SkipCpusEntry
open M0.Artifact (image)
open M0.SkipEnterCheck (data)

local instance : Stack.Window := .whole
set_option maxHeartbeats 64000000
set_option maxRecDepth 65536

private def sp := Stack.addr 0xcb20
private def cur := Stack.addr 0xce50
private def returnAt := rv_pc% KA.nodeFind [236]

/-- The decoder finds the end token and the maximum additional stack depth
without a list of keys, child offsets, or a budget for the parser loops. -/
theorem shape : SkipEnter.Function.Tree.decode long (scanMask long) 1228 268 true =
    some (1020,1) := by kernel_rfl

theorem returned [Board] {pa : PAddr} {fw : Nat} {high : Bool}
    (i : Input machine long pa fw) (geom : Geometry.Suitable i.config high)
    (ok : i.tailOK image = true) (mapped : pa.toNat + long.size ≤ 2^39) :
    SkipEnter.Function.Agrees long 1228 268 1020 ∧
    ∃ n q e st, Cut.advance data (Reloc.Args.start long) (981+n) = some q ∧
      SkipEnter.Function.Result sample.model q.model sp cur returnAt 1228 1020 ∧
      program.run i.config.ram KA.nodeFind (i.commonStart image) (981+n) =
        some (jumpPc returnAt,q.model.atFrame e st (Reloc.Args.memory i image)) ∧
      (q.model.regs.eval e).get 2 = sp+80 ∧
      Early.read st (offset cur) 8 = e.base + 1024 ∧
      Early.read st (offset (cur+8)) 8 = 204 := by
  have result := SkipEnter.Function.fromBytes (top := 0xcb70) (point := 0xce50)
    (ra := returnAt) i geom ok mapped entry pc (by unfold SkipReturn.MaskLiteral;kernel_rfl)
    (by decide +kernel) (by decide +kernel) (by decide) args arg shape
    (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [show SkipReturn.lower (Stack.addr 0xcb70) = sp by decide +kernel] at result
  exact result

run_cmd do
  let allowed ← Lean.collectAxioms ``Runtime.fromCertifiedStub
  for name in [``SkipEnter.Properties.Items.run,``SkipEnter.Properties.run,``SkipEnter.Function.Tree.walk,
      ``SkipEnter.Function.fromBytes,``shape,``returned] do
    let deps ← Lean.collectAxioms name
    let extra := deps.filter fun n => n == ``sorryAx || !allowed.contains n
    unless extra.isEmpty do throwError "{name} added proof dependencies {extra}"
end M0.SkipCpusCheck
