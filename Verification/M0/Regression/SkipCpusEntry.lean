import Verification.M0.Regression.SkipEnter
import M0.Certificates.Family.Queries.SkipProperty.Args
import M0.Certificates.Family.Queries.SkipProperty.Link

/-! The argument reader reaches skip_current_node on the cpus subtree
after the nested bus. Share the existing prefix and stop before parsing
the first property of cpus. -/
namespace M0.SkipCpusEntry
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family Family.Queries
open M0.RelocatedSuffix (long)
open M0.SkipEnterCheck (data)

local instance : Stack.Window := .whole
set_option maxHeartbeats 64000000
set_option maxRecDepth 65536

elab "skip_cpus_sample%" : term => do
  let some q := Cut.advance data SkipEnterCheck.sample 222
    | throwError "expected the next skip_current_node invocation"
  return toExpr q

def sample : Cut := skip_cpus_sample%

theorem entry : Cut.advance data (Reloc.Args.start long) 981 = some sample :=
  Cut.combine (b := 222) SkipEnterCheck.entry (by kernel_rfl)

theorem pc : sample.pc = KA.skipNode := by kernel_rfl

theorem args : SkipEnter.Function.Input sample.model (Stack.addr 0xcb20) (Stack.addr 0xce50)
    (rv_pc% KA.nodeFind [236]) 268 1228 := by
  refine ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl,?_⟩
  constructor <;> constructor <;> kernel_rfl

theorem arg : sample.model.regs.get 11 = .lit KA.deviceTree := by kernel_rfl

run_cmd do
  let allowed ← Lean.collectAxioms ``Runtime.fromCertifiedStub
  for name in [``SkipProperty.Valid.parse,``SkipProperty.argsDescriptor,``entry,``pc,``args,``arg] do
    let deps ← Lean.collectAxioms name
    let extra := deps.filter fun n => n == ``sorryAx || !allowed.contains n
    unless extra.isEmpty do throwError "{name} added proof dependencies {extra}"

end M0.SkipCpusEntry
