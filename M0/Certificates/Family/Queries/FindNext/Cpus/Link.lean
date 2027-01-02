import M0.Certificates.Family.Queries.FindNext.Cpus.Proof
import M0.DeviceTree.Format.Component

/-! Instantiate a checked CPU lookup at the two cursors requested by
the caller. The proof does not prescribe the number or contents of CPUs. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.Cpus
open MachCSL M0.Early Allocation.Processors Success

set_option maxRecDepth 65536
set_option maxHeartbeats 4800000

open Fdt.Format

def accepts (lib : FindNext.Library) (s : Path) (img : Image) (dt : File)
    (parent pos : Nat) (params : File → Nat → Nat → Option Pattern.Params) (fill : Fill := .zero) :=
  Fdt.Format.Library.component lib site img dt "cpus" fill params
    (fun p body fields j => s.accepts img dt p body fields j parent pos)

theorem accepted {lib : FindNext.Library} {s : Path} {img : Image} {dt : File}
    {parent pos : Nat} {params : File → Nat → Nat → Option Pattern.Params} {fill : Fill} {rs : Resources}
    (abi : Fdt.Format.Library.Site site img) (code : s.checked = true)
    (hit : Runtime.discover dt = some rs)
    (ok : accepts lib s img dt parent pos params fill = true) :
    ∃ n, ∀ xs, Family.enter img dt ⟨n,⟨parent,pos,xs⟩⟩ = true := by
  obtain ⟨_,_,_,p,pre,post⟩ := Fdt.Format.Library.component_sound abi hit ok
  exact Path.trace (p:=p) pre code post

end M0.Runtime.Reloc.Family.Queries.FindNext.Cpus
