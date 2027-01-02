import M0.Runtime.Format.KernelFields.Offset
import M0.Runtime.Late.Probe.Code

/-! The RCU monitor and boot info Once flags live in different cleared
BSS gaps. Recover the whole aligned status word of each object at ISA
discovery, before any late initialization. The parser's trace supplies
the frame for these words. -/
namespace M0.Runtime.Input
open MachCSL M0.Early M0.Mapped Reloc Geometry

set_option maxHeartbeats 2800000
set_option maxRecDepth 65536

variable [Board] {dt : File} {pa : PAddr} {fw : Nat} {img : Image}
    (i : Input machine dt pa fw) {allowHigh : Bool} {s : State}

theorem probeFlagsAtExtension (c : Certificate img dt i.config.harts)
    (h : Suitable i.config allowHigh) (ok : i.tailOK img = true)
    (old : i.AtExtension img c.regionCount s) :
    Report.Word s.mem (phys Late.Probe.rcu.flag) 4 0 ∧
    Report.Word s.mem (phys Late.Probe.info.flag) 4 0 := by
  rw [show phys Late.Probe.rcu.flag = KernelFields.rcuPA by decide +kernel]
  exact ⟨i.fieldsAtExtension c h ok old .rcu,
    i.zeroAtExtension c h ok old (by decide +kernel) (by decide +kernel)⟩

end M0.Runtime.Input
