import M0.Runtime.Reloc.Cut

/-! Recognize the register patterns at two stops of the FDT checker.
The proposal generator uses these names only for diagnostics. A failed
search cannot supply a positive boot certificate. -/
namespace M0.Runtime.Reloc.Diagnostic
open MachCSL LeanRV64D

def sibling := rv_pc% KA.skipNode [211]
def initrd := rv_pc% KA.initramfs [79]

inductive Cause where
  | unexpectedChild
  | module (start stop : PAddr)
  deriving DecidableEq

def identify (pc : PAddr) (s : Model) : Option Cause := do
  if pc = sibling then
    guard (s.regs.get 12 = .lit 1 ∧ s.regs.get 13 = .lit 0x02000000 ∧
      s.regs.get 14 = .lit 0x01000000)
    return .unexpectedChild
  guard (pc = initrd)
  let .lit first := s.regs.get 9 | none
  let .lit last := s.regs.get 11 | none
  return .module first last

def Cause.message : Cause → String
  | .unexpectedChild =>
    "skip_node expected FDT_END_NODE but read FDT_BEGIN_NODE. Check for FDT_NOP padding before a child."
  | .module first last =>
    let why := if first == last then
      "Equal bounds still produce a zero-length module record."
    else "The reader returned a module range."
    s!"{why} The checked allocator path requires no initramfs. Observed bounds {first} and {last}."

end M0.Runtime.Reloc.Diagnostic
