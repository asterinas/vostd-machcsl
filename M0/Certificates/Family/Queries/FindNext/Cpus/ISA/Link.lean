import M0.Certificates.Family.Queries.FindNext.Cpus.ISA.Proof

/-! The structural /cpus lookup ends at the real return to
extension initialization, including all earlier subtrees. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.Cpus.ISA
open MachCSL

variable {lib : FindNext.Library} {s : Path} {img : Image} {dt : File}
  {target : Cut} {rs : Resources}
  {params : File → Nat → Nat → Option Pattern.Params} {fill : Fdt.Format.Fill}

theorem accepted (abi : Fdt.Format.Library.Site site img)
    (code : s.checked = true) (hit : Runtime.discover dt = some rs)
    (ok : accepts lib s img dt target params fill = true) :
    ∃ n, Prefix img dt target n := by
  obtain ⟨_,_,_,_,pre,post⟩ := Fdt.Format.Library.component_sound abi hit ok
  exact trace pre code post

end M0.Runtime.Reloc.Family.Queries.FindNext.Cpus.ISA
