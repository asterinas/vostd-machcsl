import M0.Certificates.Family.Queries.FindNext.Success.Call
import M0.Certificates.Family.Traversal
import M0.Certificates.Checks.Search

/-! Direct /cpus lookup from the early CPU-counting routine.
The component matcher runs in the original, smaller initial stack.
The two returned cursors and descriptor are consumed by the iterator. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.Cpus
open MachCSL M0.Early Allocation.Processors Success

set_option maxRecDepth 65536
set_option maxHeartbeats 4800000

def site : SiteInfo := ⟨0x3920,0x3bc0,Stack.addr 0x3c80,⟨FdtKeys.cpus+1,4⟩⟩

def start := Cut.freeze KA.cpus Enter.initial

/-- The three registers overwritten at the recursive call carry the
remaining unknown s1, s2 and s6 words of the suspended caller. -/
def savedNames := labels.set 10 (.reg 9) |>.set 11 (.reg 18) |>.set 12 (.reg 22)

theorem space (img : Image) (dt : File) : RootFields.Space (Enter.data dt (roBytes img)) site := by
  check_root_space (simp only [Enter.data])

structure Path extends Success.Call

def Path.checked (s : Path) := s.valid site Pattern.Search.room

def Path.accepts (s : Path) (img : Image) (dt : File) (p : Pattern.Params)
    (body fields j parent pos : Nat) : Bool :=
  s.observed site savedNames (Enter.data dt (roBytes img)) start (scanMask dt) p
    body fields j (Opening.limit dt) &&
  decide (s.matched.final.pc = Buffer.startPC ∧
    Enter.Answer dt parent pos (s.matched.final.state.eval p))

theorem policy (img : Image) (dt : File) :
    Policy site img dt (Enter.data dt (roBytes img)) 0x3db0 true := by
  refine ⟨?_,rfl,fun _ h => h,discover_independent img dt⟩
  unfold Scope
  decide +kernel

end M0.Runtime.Reloc.Family.Queries.FindNext.Cpus
