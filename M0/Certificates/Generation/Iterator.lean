import M0.Certificates.Family.Queries.Iterator.Schedule
import M0.Certificates.Generation.ChildShape

/-! Generate the bounded header of FdtNode::children once per name
shape. Observation collection stops before any recursive work. -/
namespace M0.Runtime.Reloc.Family.Queries.Iterator
open MachCSL M0.Early Pattern

/-- Scalar reads can share a positive ASCII placeholder. The aligned
validator also reads whole words and an ELF constant, so pass the live
name and read-only image when proposing headers for a specific tree.
The verifier checks all observations again at the target cursor. -/
def header (off len : Nat) (name : Fdt.Name := []) (ro : Bytes := fun _ => 0) :
    Except String ChildShape := do
  let f := Child.counting false
  let span := 4 + Fdt.align4 (len+1)
  let some p := parameters ⟨0,[]⟩ 0 0 0 0 0 0 0 0 | throw "missing iterator parameters"
  let text : Bytes := fun i =>
    if i == off+3 then 1 else if off+4 ≤ i ∧ i < off+4+len then name[i-(off+4)]?.getD 97 else 0
  let d : Data := ⟨text,off+span,ro,Child.writable f,fun _ _ => none⟩
  let (n,buckets,last) ← NameBytes.collect d p (Child.writable f)
    (ChildShape.initial f off span) (128+8*len) (fun _ pc => pc == KA.skipNode)
    (some (off,len))
  return ⟨off,span,n,buckets,last⟩

end M0.Runtime.Reloc.Family.Queries.Iterator
