import M0.Certificates.Family.Queries.FindNext.Memory.Proof
import M0.DeviceTree.Format.Component

/-! Connect the first /memory match, including a unit address, to the
hardware-independent machine-code contract of the RAM decoder. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.Memory
open MachCSL M0.Early Success

set_option maxRecDepth 65536
set_option maxHeartbeats 5200000

local instance memoryLink : Stack.Window := .whole

def accepts (lib : Library) (s : Path) (img : Image) (dt : File)
    (params : File → Nat → Nat → Option Pattern.Params) (fill : Fdt.Format.Fill := .zero) :=
  Fdt.Format.Library.component lib site img dt "memory" fill params
    (fun p body fields j => s.accepts img dt p body fields j)

theorem accepted {lib : Library} {s : Path} {img : Image} {dt : File}
    {params : File → Nat → Nat → Option Pattern.Params} {fill : Fdt.Format.Fill} {rs : Resources}
    (abi : Fdt.Format.Library.Site site img) (code : s.checked = true)
    (hit : Runtime.discover dt = some rs)
    (ok : accepts lib s img dt params fill = true) :
    ∃ n, Family.discover img dt n = true := by
  obtain ⟨_,_,_,p,pre,post⟩ := Fdt.Format.Library.component_sound abi hit ok
  exact Path.trace (p:=p) pre code post

end M0.Runtime.Reloc.Family.Queries.FindNext.Memory
