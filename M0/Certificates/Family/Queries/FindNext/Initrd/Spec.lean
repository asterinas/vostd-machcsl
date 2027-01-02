import M0.Certificates.Family.Queries.FindNext.Success.Sites
import M0.Certificates.Family.Queries.FindNext.Success.Call
import M0.Certificates.Family.Queries.FindNext.Deep

/-! Structural contract for the independent initrd lookup after the reservation scan. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.Initrd
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open Success
set_option maxRecDepth 65536
set_option maxHeartbeats 3400000

local instance activeSpec : Stack.Window := .whole

/-- The same path string is used by the standalone call, but this time
the stack starts below the region arrays. -/
def site : SiteInfo := ⟨0x68d0,0x6b70,Stack.addr 0x6c38,⟨initrdKey+1,6⟩⟩

theorem scope : Scope site 0x6d10 := by
  unfold Scope
  decide +kernel

/-- Here the caller still owns the original s2 rather than s4. -/
def savedNames : Regs := labels.set 8 (.reg 18)

theorem space (img : Image) (dt : File) : RootFields.Space (Reserve.initData img dt) site := by
  check_root_space (simp only [Reserve.initData,Discover.data])

structure Path extends Success.Call

def Path.checked (s : Path) := s.valid site deepWrite

def Path.accepts (s : Path) (img : Image) (dt : File) (mask : Mask)
    (p : Pattern.Params) (body fields j : Nat) : Bool :=
  s.observed site savedNames (Reserve.initData img dt) Reserve.initStart mask p body fields j
    (Opening.limit dt) && Reserve.noInitrd (s.matched.final.cut p)

end M0.Runtime.Reloc.Family.Queries.FindNext.Initrd
