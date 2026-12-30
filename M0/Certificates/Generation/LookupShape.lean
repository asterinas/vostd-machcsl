import M0.Certificates.Checks.LookupShape.Link
import M0.Certificates.Generation.NameBytes

/-! Untrusted discovery of reusable root search paths. Longer searches
retain bounded cuts, avoiding unbounded kernel reductions in one proof. -/
namespace M0.Runtime.Reloc.Pattern
open MachCSL M0.Early Family Allocation.Processors

deriving instance Lean.ToExpr for Family.Queries.Piece
deriving instance Lean.ToExpr for LookupShape

namespace LookupShape

private def generate [Stack.Window] (d : Data) (params : Option Params)
    (pc endPC : PAddr) (s : State) (budget : Nat) (pinned : List Hole) : Except String LookupShape := do
  let some p := params | throw "missing root descriptor parameters"
  let init := ISA.Snapshot.mk pc (List.ofFn (fun i : Fin 32 => s.regs (BitVec.ofFin i))) s.cells
  let (n,buckets,final) ← NameBytes.collect d p d.writable init (budget+1)
    (fun _ pc => pc == endPC) none pinned
  return ⟨n,init,final,buckets,none⟩

def generateCpus (img : Image) (dt : File) (parent pos n : Nat) : Except String LookupShape := do
  let x ← generate (Enter.data dt (roBytes img)) (cpuParams dt pos)
    KA.cpus Buffer.startPC Search.start n []
  unless x.cpus img dt parent pos n do throw "CPU search has incompatible loads or output"
  return x

def generateRam (img : Image) (dt : File) (budget : Nat) : Except String LookupShape := do
  let x ← @generate Stack.Window.deep (Discover.data img dt) (ramParams dt)
    KA.fdtMemory Geometry.DecodeStart.pc Discovery.start budget (NameBytes.compared dt)
  unless x.ram img dt do throw "RAM search has incompatible loads or output"
  return x

end LookupShape
end M0.Runtime.Reloc.Pattern
