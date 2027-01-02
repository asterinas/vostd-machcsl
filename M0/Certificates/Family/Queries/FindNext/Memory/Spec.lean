import M0.Certificates.Family.Queries.FindNext.Success.Call
import M0.Certificates.Family.Queries.FindNext.Deep
import M0.Certificates.Family.Traversal
import M0.Layout.FdtKeys

/-! The memory search starts with one unknown word in the deep stack.
Its result is the iterator at the start of RAM tuple decoding. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.Memory
open MachCSL M0.Early Success

set_option maxRecDepth 65536
set_option maxHeartbeats 5200000

local instance memorySpec : Stack.Window := .whole

def site : SiteInfo := ⟨0x6950,0x6bf0,Stack.addr 0x6cb8,⟨FdtKeys.memory+1,6⟩⟩

def start := Cut.freeze KA.fdtMemory Discover.start

/-- Spill slots retain the incoming s0 and the original stack word. -/
def savedNames := labels.set 10 (.reg 8) |>.set 11 (.reg 1)

theorem space (img : Image) (dt : File) : RootFields.Space (Discover.data img dt) site := by
  check_root_space (simp only [Discover.data])

structure Path extends Success.Call

def Path.checked (s : Path) := s.valid site deepWrite

def Path.accepts (s : Path) (img : Image) (dt : File) (p : Pattern.Params) (body fields j : Nat) :=
  s.observed site savedNames (Discover.data img dt) start (scanMask dt) p
    body fields j (Opening.limit dt) &&
  decide (s.matched.final.pc = Geometry.DecodeStart.pc ∧
    Discover.Answer dt (s.matched.final.state.eval p))

theorem policy (img : Image) (dt : File) :
    Policy site img dt (Discover.data img dt) 0x6d10 true := by
  refine ⟨?_,rfl,fun _ h => h,discover_independent img dt⟩
  unfold Scope
  decide +kernel

end M0.Runtime.Reloc.Family.Queries.FindNext.Memory
