import M0.Certificates.Family.Queries.FindNext.Cpus.Spec
import M0.Certificates.Generation.FindChosen

/-! Propose the entry and matched suffix of the direct CPU lookup.
Only reads in the initial caller's spill frame are retained. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.Cpus
open MachCSL M0.Early Allocation.Processors Success

set_option maxRecDepth 65536
set_option maxHeartbeats 4800000

deriving instance Lean.ToExpr for Path

def propose (img : Image) (dt : File) (j : Nat) (budget : Nat := 4096) : Except String Path := do
  let call ← proposeCall (Enter.data dt (roBytes img)) dt j site start Buffer.startPC
    (fun p t => callerShelf (site.cursor+288) site p t (some savedNames) 7) budget
  return ⟨call⟩

end M0.Runtime.Reloc.Family.Queries.FindNext.Cpus
