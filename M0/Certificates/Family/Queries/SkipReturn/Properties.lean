import M0.Certificates.Family.Queries.SkipReturn.NameSpec
import M0.Certificates.Family.Queries.SkipEnter.Dispatch

/-! Inspect the first token following a node name. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipReturn
open MachCSL M0.Early M0.Bare M0.Mapped SkipTail
set_option maxHeartbeats 4800000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s : Model} {r : Regs} {cs : Cells} {p n sp cur : PAddr} {j len k stop limit : Nat}

variable {caller : Value}

private def code := rv_sites% KA.snapshot [property,rv_pc% KA.skipNode [89]]

open private M0.Runtime.Reloc.Family.Queries.Nop.byteStep from M0.Certificates.Family.Queries.Nop

def firstProperty := rv_pc% KA.skipNode [89]

theorem propertyWord (src : Source d dt) (h : SkipEnter.Parent s sp cur caller)
    (read : fetch d s.cells .ld (.lit (cur+0)) = some (.ptr (addr j)))
    (word : Word dt mask j k) (tag : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) :
    ∃ t, Family.step mask d property s = some (if k = 3 then firstProperty else SkipEnter.inspect,t) ∧
      SkipEnter.Parent t sp cur caller ∧ t.regs.get 18 = .lit 0x03000000 ∧
        t.regs.get 10 = s.regs.get 10 ∧ t.cells = s.cells := by
  obtain ⟨one,two,three,zero⟩ := SkipTail.bytesFor src s.cells word tag
  cases s with
  | mk r cs =>
    change ∃ t, Family.sites mask d property ⟨r,cs⟩ code = _ ∧ _
    unfold code
    rw [SkipEnter.load 11 8 0 (.ptr (addr j)) h.cursor read,
      M0.Runtime.Reloc.Family.Queries.Nop.byteStep .lbu 12 1 (.lit 0) one,
      M0.Runtime.Reloc.Family.Queries.Nop.byteStep .lbu 13 2 (.lit 0) two,
      M0.Runtime.Reloc.Family.Queries.Nop.byteStep .lb 14 3 (.lit (addr k)) three,
      M0.Runtime.Reloc.Family.Queries.Nop.byteStep .lbu 11 0 (.lit 0) zero]
    rcases tag with rfl|rfl|rfl|rfl <;>
      exact ⟨_,rfl,⟨h.stack,h.cursor,h.arg⟩,rfl,rfl,rfl⟩

/-- A child's BEGIN_NODE, a closing END_NODE and NOP all skip the
property parser. The same word is reloaded at the next dispatch. -/
theorem noProperties (src : Source d dt) (h : SkipEnter.Parent s sp cur caller)
    (read : fetch d s.cells .ld (.lit (cur+0)) = some (.ptr (addr j)))
    (word : Word dt mask j k) (tag : k = 1 ∨ k = 2 ∨ k = 4) :
    ∃ t, Family.step mask d property s = some (SkipEnter.inspect,t) ∧
      SkipEnter.Parent t sp cur caller ∧ t.regs.get 10 = s.regs.get 10 ∧ t.cells = s.cells := by
  obtain ⟨t,step,ready,_,same,eq⟩ := propertyWord src h read word (by omega)
  rw [ite_eq_right (show k ≠ 3 by omega)] at step
  exact ⟨t,step,ready,same,eq⟩

end M0.Runtime.Reloc.Family.Queries.SkipReturn
