import M0.Runtime.Reloc.Pattern.ISA.Iterator

/-! Reusable paths through the CPU extension loop. Only the masked
loads and cut at the start of each path depend on the tree. -/
namespace M0.Runtime.Reloc.Pattern.ISA
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt

set_option maxHeartbeats 8000000
set_option maxRecDepth 65536

set_option maxHeartbeats 64000000 in
theorem skipChecked (f : Form) : (skip f).checked = true := by
  cases f <;> kernel_rfl

set_option maxHeartbeats 64000000 in
theorem backChecked (f : Form) : (back f).checked = true := by
  cases f <;> kernel_rfl

end M0.Runtime.Reloc.Pattern.ISA
