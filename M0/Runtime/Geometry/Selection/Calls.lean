import M0.Runtime.Geometry.Selection.Published
import M0.Runtime.Geometry.Selection.Cursors
import M0.Runtime.Geometry.Selection.Fields

/-! Compose initialization and page requests on the returned memory.
The caller supplies the AP stack pointer and return address between
functions. No intervening caller instructions are claimed here. -/
namespace M0.Runtime.Geometry.Selection
open MachCSL M0.Bare M0.Early M0.Regions.Normalize M0.Runtime.Allocation

set_option maxHeartbeats 1400000
set_option maxRecDepth 32768

def caller (s : Early.State) (ra : PAddr) : Early.State :=
  ⟨(s.regs.set 1 ra).set 2 apFrame.sp,s.mem⟩

theorem Backed.initialize {rs : List Region} {bank : RamBank} (b : Backed rs bank)
    (fits : rs.length ≤ 512) (image : imageBank.Within bank) (lo : 4096 ≤ bank.base)
    (r : RegMap) (xs d vs : Bytes) (enc : encodes (slice vs 0x38) rs)
    (ra : PAddr) (ns : List Nat) (bounded : ∀ n ∈ ns, Batch.Bounded n) :
    let pools := vacant.select rs
    ∃ t, Early.run Allocator.checkPC (entryState r xs d vs)
      ((pre ++ trace vacant rs) ++ (finish pools.hasHigh).flatten) bank = some (Allocator.retPC,t) ∧
      inspectFor pools t = some (Allocator.tableMem vs) ∧
      Batch.Result b.arena (caller t ra) pools.cursors ns (freeRows rs) bank := by
  have ne : rs ≠ [] := by
    obtain ⟨x,m,_⟩ := b.low
    exact List.ne_nil_of_mem m
  obtain ⟨t,exec,h⟩ := runTable image (soundRows b.rows) ne fits r xs d vs enc
  refine ⟨t,exec,h,?_⟩
  exact b.calls (pre := caller t ra) image (Nat.le_trans lo b.valid.low.lower)
    (payloadAtReturn (s := t) b.arena h) rfl ns bounded

end M0.Runtime.Geometry.Selection
