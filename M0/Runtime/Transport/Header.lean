import M0.Runtime.Transport.Start
import M0.Runtime.Transport.Contain
import Batteries.Tactic.OpenPrivate

/-! Only bytes 0 through 39 of the FDT enter the parsed header, the
saved register file, and the initial stack for find_node. In particular
the parser does not fix any fields inside the structure block. -/
namespace M0.Runtime
open MachCSL LeanRV64D M0.Early M0.Rust.Fdt M0.Rust.PostFdt
open private M0.Runtime.Find.before from M0.DeviceTree.FindCall

def SameHeader (d e : File) := ∀ j < 40, Dtb.byte d j = Dtb.byte e j

namespace SameHeader

set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

variable {d e : File} (h : SameHeader d e)
include h

theorem move (r : RegMap) (xs : List Move) :
    Rust.Fdt.run (Dtb.byte d) r xs = Rust.Fdt.run (Dtb.byte e) r xs := by
  induction xs generalizing r with
  | nil => rfl
  | cons m xs ih =>
    have v : m.x.value (Dtb.byte d) r = m.x.value (Dtb.byte e) r := by
      cases m.x <;> try rfl
      rename_i u i
      simp only [Expr.value, h i.val i.isLt]
    rw [Rust.Fdt.run, Rust.Fdt.run, ih, Move.next, v]
    rfl

theorem result (r : RegMap) : returnRegs r (Dtb.byte d) = returnRegs r (Dtb.byte e) := by
  simp only [returnRegs, bodyRegs, parseRegs, sizeRegs, move h]

theorem headerWord (i : Nat) (hi : i < 10) :
    word (Dtb.byte d) i = word (Dtb.byte e) i := by
  unfold Rust.Fdt.word
  rw [h _ (show 4 * i < 40 by omega),h _ (show 4 * i+1 < 40 by omega),
    h _ (show 4 * i+2 < 40 by omega),h _ (show 4 * i+3 < 40 by omega)]

theorem record (pa : PAddr) (i : Nat) (hi : i < 7) :
    Input.record pa d i = Input.record pa e i := by
  unfold Input.record packAt
  rw [headerWord h 1 (by decide), headerWord h (2 * i - 3) (by omega),
    headerWord h (2 * i - 4) (by omega)]

theorem packed (pa : PAddr) (j : Nat) (hj : j < 56) :
    Find.raw pa d j = Find.raw pa e j := by
  unfold Find.raw
  rw [record h pa (j/8) (by omega)]

theorem chosen (pa : PAddr) (f : RegFile) : Input.atChosen pa d f = Input.atChosen pa e f := by
  unfold Input.atChosen Input.atOnce
  rw [result h]
  simp only [exitRegs, acquired2, enter2Regs, fast2Regs, earlyRegs, releaseRegs,
    publishRegs, acquired, enterRegs, fastRegs, copyRegs, record h pa 0 (by decide),
    record h pa 1 (by decide), record h pa 2 (by decide), record h pa 3 (by decide),
    record h pa 4 (by decide), record h pa 5 (by decide), record h pa 6 (by decide)]

theorem fields (pa : PAddr) :
    Find.start pa d = Find.start pa e ∧ Find.size pa d = Find.size pa e ∧
      Find.length pa d = Find.length pa e := by
  unfold Find.start Find.size Find.length
  rw [Allocation.read_ext _ (Find.raw pa e) 24 4 (fun j hj => packed h pa _ (by omega)),
      Allocation.read_ext _ (Find.raw pa e) 8 8 (fun j hj => packed h pa _ (by omega)),
      Allocation.read_ext _ (Find.raw pa e) 52 4 (fun j hj => packed h pa _ (by omega))]
  exact ⟨rfl,rfl,rfl⟩

theorem regs (pa : PAddr) (r : RegMap) : Find.regs pa d r = Find.regs pa e r := by
  obtain ⟨start,size,len⟩ := fields h pa
  simp only [Find.regs,M0.Runtime.Find.before,Find.ptr,start,size,len,Find.base_eq]

theorem stack (img : Image) (pa : PAddr) (r : RegMap) :
    Find.stack img pa d r = Find.stack img pa e r := by
  obtain ⟨start,_,len⟩ := fields h pa
  simp only [Find.stack,Find.ptr,start,len,Find.base_eq]

end SameHeader
end M0.Runtime
