import M0.Certificates.Checks.ChildShape.Link
import M0.Certificates.Generation.NameBytes

/-! Infer a symbolic shape from one call. This allows noncanonical
CPU records and unrelated subtrees under /cpus to share checked code. -/
namespace M0.Runtime.Reloc.Pattern
open MachCSL M0.Early

deriving instance Lean.ToExpr for ChildShape

namespace ChildShape

def generate (img : Image) (dt : File) (first : Bool) (s : Child.Step) : Except String ChildShape := do
  let off := (Fdt.word dt 8 + s.pos)%8
  let span := s.stop - s.pos
  let some p := inputs dt s off span | throw "missing CPU iterator parameters"
  let f := Child.counting first
  let d := raw dt (roBytes img) (Child.writable f)
  let (n,buckets,final) ← NameBytes.collect d p (Child.writable f)
    (initial f off span) s.blocks (fun k _ => k+1 == s.blocks) (some (off,s.length))
  let x : ChildShape := ⟨off,span,n,buckets,final⟩
  unless x.fits img dt f s do throw "CPU iterator does not match its symbolic loads and output"
  return x

end ChildShape
end M0.Runtime.Reloc.Pattern
