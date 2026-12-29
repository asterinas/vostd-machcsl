import M0.Memory.FrameMeta.Execute
import M0.Runtime.FrameAllocator.Feed.Code
import M0.Runtime.FrameAllocator.Take.Spec
import M0.Runtime.Kspace.Record.Code

/-! Reuse the existing ELF slices for the logger. Only the calling
context changes when it is reached from allocator initialization. -/
namespace M0.Runtime.FrameAllocator.WriteLog
open MachCSL M0.Early FrameMeta

def fallbackPC := rv_pc% KA.writeLog [19]
def recordPC := rv_pc% KA.writeLog [26]
def pick := Sites.fallback.take 7
def pairs := Sites.fallback.drop 7
def sites := Sites.dispatch ++ Sites.fallback
def rows := code sites ++ logRows

/-- Logger ABI at a range-formatting and a static-string call site.
Both callers use the same 112-byte logger frame. -/
inductive Place where
  | allocator
  | kspace

namespace Place

def caller : Place → PAddr
  | .allocator => Take.stack
  | .kspace => KernelInit.linked.second + Kspace.Record.frameShift

def stack (d : Place) := d.caller + BitVec.signExtend 64 (rv_addi% KA.initSnapshot [KA.writeLog])

def top (d : Place) := (physical d.stack).toNat - initStackPA.toNat

theorem address (d : Place) : initStackPA.toNat + d.top = (physical d.stack).toNat := by
  cases d <;> decide +kernel

end Place

end M0.Runtime.FrameAllocator.WriteLog
