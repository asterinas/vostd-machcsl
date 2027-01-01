import M0.Certificates.Generation.FindChosen
import M0.Certificates.Family.Queries.FindNext.Initrd.Spec

/-! Propose only the opening and matched part of the standalone
initrd search. All intervening subtrees use the recursive contract. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.Initrd
open MachCSL M0.Early Success

local instance proposedWindow : Stack.Window := .whole

deriving instance Lean.ToExpr for Path

def propose (img : Image) (dt : File) (j : Nat) (budget : Nat := 4096) : Except String Path := do
  let read ← proposeCall (Reserve.initData img dt) dt j site Reserve.initStart Geometry.CollectEnd.pc
    (fun p t => callerShelf (site.cursor+368) site p t (some savedNames)) budget
  return ⟨read⟩

end M0.Runtime.Reloc.Family.Queries.FindNext.Initrd
