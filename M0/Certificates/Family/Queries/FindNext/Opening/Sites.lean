import M0.Certificates.Family.Queries.FindNext.Opening.Chosen
import M0.Certificates.Family.Queries.FindNext.Success.Sites

/-! Discharge every writable slot in the two nested parser calls once.
The stack calculation does not depend on the file or its location. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.RootFields
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
set_option maxHeartbeats 6400000
set_option maxRecDepth 65536
local instance siteWindow : Stack.Window := .whole

theorem argumentsSpace (img : Image) (dt : File) :
    Space (Reloc.Args.data img dt) Success.arguments := by
  check_root_space (simp only [Reloc.Args.data])

theorem initrdSpace (img : Image) (dt : File) :
    Space (Reloc.Args.data img dt) Success.initrd := by
  check_root_space (simp only [Reloc.Args.data])

end M0.Runtime.Reloc.Family.Queries.FindNext.RootFields
