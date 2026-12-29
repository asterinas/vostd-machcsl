import M0.Runtime.Metadata.Unused.Spec

/-! The constructor reuses the same callee-save convention as the
borrower, with offsets relative to its smaller frame. -/
namespace M0.Runtime.Metadata.Unused
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Borrow
open FrameMeta (metaSP)

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

def pushOps (q : SegmentKind) := Callee.pushOps q.base

theorem pushDecoded (q : SegmentKind) : (pushAt q).map Site.instruction = pushOps q := by
  cases q <;> kernel_rfl

abbrev writes := Callee.writes sp
abbrev pushed := Callee.pushed sp

private theorem layout : Callee.Layout sp := by constructor <;> decide +kernel

theorem pushRun (q : SegmentKind) {s : State} (ptr : s.regs.get 2 = metaSP)
    (space : Walk.StackSpace s.mem) :
    Early.run q.base s (pushAt q) imageBank = some (q.base+28,pushed s) :=
  Callee.run (pushDecoded q) (congrArg (· + (-128)) ptr) space layout

theorem pushedWrites (s : State) : Writes s.mem (pushed s).mem (physical (sp+24)) 104 :=
  Callee.footprint s layout

theorem saved {s : State} (space : Walk.StackSpace s.mem) : Saved s.regs (pushed s).mem :=
  Callee.saved space layout

end M0.Runtime.Metadata.Unused
