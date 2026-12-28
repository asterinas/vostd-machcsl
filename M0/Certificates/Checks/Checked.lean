import M0.Certificates.Checks.Path

/-! Verify the same code for the initial call and the back edge. Neither
proof takes a device tree, a CPU count, or a concrete node address. -/
namespace M0.Runtime.Reloc.Pattern
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt

set_option maxHeartbeats 3800000
set_option maxRecDepth 32768

def childPath (f : Child.Frame) : Path :=
  .split (Payload.cpu ⟨.body,348⟩ ⟨.remaining,cpuRoom - 348⟩ (Stack.addr f.cursor)) 140

def childReads (f : Child.Frame) (form : Form) := (childPath f).reads (Probe.cpu form)

def check (form : Form) (first : Bool) : Bool :=
  let f := Child.counting first
  match (childPath f).run (childReads f form) (Child.writable f) KA.fdtChild (start f) form.blocks with
  | none => false
  | some (pc,t) => pc == f.ret && decide (Answer form f t)

set_option maxHeartbeats 24000000 in
theorem checked (form : Form) (first : Bool) : check form first = true := by
  cases form <;> cases first <;> kernel_rfl

end M0.Runtime.Reloc.Pattern
