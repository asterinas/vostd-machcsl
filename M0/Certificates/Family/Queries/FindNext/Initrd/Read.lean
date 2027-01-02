import M0.Certificates.Family.Queries.FindNext.Initrd.Link
import M0.DeviceTree.Format.Component

/-! Resolve the standalone initrd search from one checked DTB and the shared prefix contract. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.Initrd
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open Success
set_option maxRecDepth 65536
set_option maxHeartbeats 3400000

local instance activeRead : Stack.Window := .whole

open Fdt.Format
variable {dt : File} {img : Image} {rs : Resources} {fill : Fill}
  {lib : FindNext.Library} {s : Path} {params : File → Nat → Nat → Option Pattern.Params}

def accepts (lib : FindNext.Library) (s : Path)
    (img : Image) (dt : File) (params : File → Nat → Nat → Option Pattern.Params) (fill : Fill := .zero) :=
  Fdt.Format.Library.component lib site img dt "chosen" fill params
    (fun p body fields j => s.accepts img dt (scanMask dt) p body fields j)

theorem accepted (abi : Fdt.Format.Library.Site site img) (code : s.checked = true)
    (hit : Runtime.discover dt = some rs)
    (ok : accepts lib s img dt params fill = true) :
    ∃ n, @Family.Trace Stack.Window.deep (scanMask dt) (Reserve.initData img dt)
      (fun t => Reserve.noInitrd t = true) Reserve.initStart n := by
  obtain ⟨_,_,_,p,pre,post⟩ := Fdt.Format.Library.component_sound abi hit ok
  exact Path.trace (p:=p) pre code post

end M0.Runtime.Reloc.Family.Queries.FindNext.Initrd
