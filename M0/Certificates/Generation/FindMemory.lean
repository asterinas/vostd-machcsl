import M0.Certificates.Family.Queries.FindNext.Memory.Spec
import M0.Certificates.Generation.FindChosen

/-! The memory reader retains the unknown word at 0x6c48 copied by the
node iterator. It is represented by the caller's original x1 slot. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.Memory
open MachCSL M0.Early Success

set_option maxRecDepth 65536
set_option maxHeartbeats 5200000

local instance memoryGeneration : Stack.Window := .whole

deriving instance Lean.ToExpr for Path

def propose (img : Image) (dt : File) (j : Nat) (budget : Nat := 4096) : Except String Path := do
  let call ← proposeCall (Discover.data img dt) dt j site start Geometry.DecodeStart.pc
    (fun p t => ⟨Stack.addr 0x6c48,.reg 11⟩ ::
      callerShelf (Stack.addr 0x6ce8) site p t (some savedNames) 2) budget
  return ⟨call⟩

end M0.Runtime.Reloc.Family.Queries.FindNext.Memory
