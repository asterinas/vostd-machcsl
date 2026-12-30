import M0.Certificates.Generation.Proposals
import M0.Certificates.Generation.Observation
import M0.Certificates.Family.Mixed.ISA.Spec

/-! Untrusted generation of a relocatable extension scan. Whenever the
symbolic run needs a new external byte, record the address, load width
and result from this file. A checked proof later uses only this finite
set of observations. -/
namespace M0.Runtime.Reloc.Feature.Mixed
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped Family Family.Queries
open Pattern Pattern.ISA

set_option maxHeartbeats 4800000
set_option maxRecDepth 32768

deriving instance Lean.ToExpr for Scan

namespace Scan

def generate (img : Image) (src : File) (c : Cut) : Except String Scan := do
  let some (pos,size) := arguments c | throw "missing ISA slice"
  let some p := params src pos | throw "unaligned ISA base"
  let bias := pos % 8
  let list := c.pc == listEntry
  let (n,buckets,final) ← Observation.collect (framed img src) p (writable list)
    (seed size bias list) (proposalBudget src.size) (fun _ pc => pc == listExit || pc == Isa.exitPC)
  return ⟨list,size,bias,n,buckets,final⟩

end Scan
end M0.Runtime.Reloc.Feature.Mixed
