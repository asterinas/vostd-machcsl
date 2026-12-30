import M0.Certificates.Family.Queries.SkipEnter.Validate.Memory

/-! Store the pointer, length and success discriminant from the linked
validator, ending just before the first callee-saved register reload. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipEnter.Validate
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Writable storeStep)
open SkipReturn (Slot)

set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {s t : Model} {r : Regs} {cs : Cells}
  {sp cur p n a dst high ra : PAddr} {caller v : Value} {j len size i : Nat}

open private M0.Runtime.Reloc.Family.Queries.SkipTail.update from M0.Certificates.Family.Queries.SkipTail.Close

def success := rv_pc% KA.fromUtf8 [155]
def restoring := rv_pc% KA.fromUtf8 [156]
def restoreCode := rv_sites% KA.snapshot [restoring,rv_pc% KA.fromUtf8 [170]]
private def code := rv_sites% KA.snapshot [Ascii.resultPC,rv_pc% KA.fromUtf8 [144]]

def payload (cs : Cells) (dst : PAddr) (j size : Nat) :=
  (Cell.mk (offset (dst+16)) 8 (.lit (addr size))).put
    ((Cell.mk (offset (dst+8)) 8 (.ptr (addr j))).put cs)

theorem fill (h : Live r sp dst ra j size) (area : Buffer d sp dst high) :
    Family.step mask d Ascii.resultPC ⟨r,cs⟩ =
      some (success,⟨r.set 13 (.lit 0),payload cs dst j size⟩) := by
  have out : (r.set 13 (.lit 0)).get 10 = .lit dst := h.out
  change Family.sites mask d Ascii.resultPC ⟨r,cs⟩ code = _
  unfold code
  rw [M0.Runtime.Reloc.Family.Queries.SkipTail.update 13 0,
    storeStep .sd 10 11 8 (.ptr (addr j)) area.ptr (by rw [out];rfl) (by exact h.ptr),
    storeStep .sd 10 12 16 (.lit (addr size)) area.size (by rw [out];rfl) (by exact h.len)]
  rfl

private def last := rv_sites% KA.snapshot [success,rv_pc% KA.fromUtf8 [170]]

theorem mark (h : Live r sp dst ra j size) (area : Buffer d sp dst high) :
    Family.step mask d success ⟨r.set 13 (.lit 0),payload cs dst j size⟩ =
    Family.sites mask d restoring ⟨r.set 13 (.lit 0),filled cs dst j size⟩ restoreCode := by
  have out : (r.set 13 (.lit 0)).get 10 = .lit dst := h.out
  change Family.sites mask d success ⟨r.set 13 (.lit 0),payload cs dst j size⟩ last = _
  unfold last
  rw [storeStep .sd 10 13 0 (.lit 0) area.tag (by rw [out];rfl)]
  rw [show dst+(0:PAddr) = dst from BitVec.add_zero _]
  rfl

end M0.Runtime.Reloc.Family.Queries.SkipEnter.Validate
