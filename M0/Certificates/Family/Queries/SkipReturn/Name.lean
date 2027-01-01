import M0.Certificates.Family.Queries.SkipReturn.Properties
import M0.Certificates.Family.Queries.SkipReturn.Spend
import M0.Certificates.Family.Queries.SkipEnter.Memory

/-! Link the validated name to the first property guard and expose its two cursor words. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipReturn
open MachCSL M0.Early M0.Bare M0.Mapped SkipTail
set_option maxHeartbeats 4800000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s : Model} {r : Regs} {cs : Cells} {p n sp cur : PAddr} {j len k stop limit : Nat}

variable {caller : Value} {size : Nat}

open private M0.Runtime.Reloc.Family.Queries.SkipReturn.putSelf from M0.Certificates.Family.Queries.SkipReturn.Memory

theorem savedPosition (frame : Frame d sp cur) (ok : Layout sp cur) :
    SkipEnter.Position (saved cs cur (addr j) (addr len)) cur j len := by
  constructor
  · apply Slot.put
    · exact M0.Runtime.Reloc.Family.Queries.SkipReturn.putSelf frame.pointer
    simp only [Cell.disjoint,Bool.or_eq_true,decide_eq_true_eq]
    exact Or.inr ok.cursor
  exact M0.Runtime.Reloc.Family.Queries.SkipReturn.putSelf frame.length

/-- Advance over the NUL-terminated name and its padding. No assumed register values from a concrete replay. -/
theorem nameAdvance (frame : Frame d sp cur) (ok : Layout sp cur)
    (h : NameInput s sp cur caller j len size) (room : Fdt.align4 (size+1)+4 ≤ len)
    (small : len < 2^64) :
    ∃ t, Family.run mask d utfReturn s 3 = some (property,t) ∧
      SkipEnter.Parent t sp cur caller ∧
      t.regs.get 10 = .lit (addr (len-Fdt.align4 (size+1))) ∧
      SkipEnter.Position t.cells cur (j+Fdt.align4 (size+1)) (len-Fdt.align4 (size+1)) ∧
      High s.regs t.regs ∧ t.cells = saved s.cells cur (addr (j+Fdt.align4 (size+1))) (addr (len-Fdt.align4 (size+1))) := by
  let u := Model.mk (sized s.regs size) s.cells
  have args : SkipEnter.Parent u sp cur caller := ⟨h.stack,h.cursor,h.arg⟩
  obtain ⟨v,spent,call,count,cells⟩ := consumeName (mask := mask) (j := j) (len := len)
    (k := Fdt.align4 (size+1)) args frame h.ptr h.left rfl room small
  have pos : SkipEnter.Position v.cells cur (j+Fdt.align4 (size+1)) (len-Fdt.align4 (size+1)) := by
    rw [cells]; exact savedPosition frame ok
  refine ⟨v,?_,call,count,pos,High.trans (by constructor <;> rfl)
    (High.step spent (by kernel_rfl)),cells⟩
  rw [show 3 = 2+1 by decide,run_split,nameSize h (by omega) small,Option.bind_some]
  change Family.run mask d spend u 1 = _
  rw [Family.run,spent,Option.bind_some,Family.run]

end M0.Runtime.Reloc.Family.Queries.SkipReturn
