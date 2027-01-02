import M0.Certificates.Family.Queries.SkipFeature.Walk.Space

/-! Only the name slice and return address are live in the temporary
storage. The original stream and FDT context are outside those writes. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipFeature.Walk
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Source Word Writable)
open SkipReturn (Slot)
open SkipReturn (body Label)

set_option maxHeartbeats 5600000
set_option maxRecDepth 65536

variable {f : Frame} {img : Image} {dt : File} {mask : Mask} {d : Data}
  {s t u : Model} {r : Regs} {cs ys : Cells} {a b pc pf : PAddr} {v : Value}
  {j limit stop len n k : Nat} {key : Fdt.Name}

open private M0.Runtime.Reloc.Family.Queries.SkipReturn.putSelf from M0.Certificates.Family.Queries.SkipReturn.Memory

def temp (f : Frame) (cs : Cells) (j n : Nat) : Cells :=
  (Cell.mk (offset (f.sp+480)) 8 (.lit (addr n))).put
    ((Cell.mk (offset (f.sp+472)) 8 (.ptr (addr (j+4)))).put cs)

def stash (f : Frame) (cs : Cells) : Cells :=
  (Cell.mk (offset (f.localSP+24)) 8 (.lit checked)).put cs

theorem Space.tempSlots (h : Space f d) (cs : Cells) (j n : Nat) :
    Slot (stash f (Walk.temp f cs j n)) (f.tmp+0) (.ptr (addr (j+4))) ∧
    Slot (stash f (Walk.temp f cs j n)) (f.tmp+8) (.lit (addr n)) := by
  have low := h.low
  have p : offset (f.sp+472) = f.top+472 := h.atOffset 472 rfl (by decide)
  have l : offset (f.sp+480) = f.top+480 := h.atOffset 480 rfl (by decide)
  rw [Frame.tmp,show f.sp+472+(0:PAddr) = f.sp+472 from BitVec.add_zero _,BitVec.add_assoc,show (472 : PAddr)+8 = 480 by decide]
  unfold stash Walk.temp
  constructor
  · apply Slot.put
    · apply Slot.put
      · exact M0.Runtime.Reloc.Family.Queries.SkipReturn.putSelf h.name
      simp only [Cell.disjoint,Bool.or_eq_true,decide_eq_true_eq]; omega
    simp only [Cell.disjoint,Bool.or_eq_true,decide_eq_true_eq]; omega
  apply Slot.put
  · exact M0.Runtime.Reloc.Family.Queries.SkipReturn.putSelf h.size
  simp only [Cell.disjoint,Bool.or_eq_true,decide_eq_true_eq]; omega

theorem Space.above (h : Space f d) (old : Opened f s j len)
    (preserve : ∀ a v, offset (f.localSP+24) ≤ offset a →
      Slot (stash f (temp f s.cells j n)) a v → Slot ys a v) :
    Saved f ys ∧ Cursor f ys (j+4) len := by
  have low := h.low
  have keep (k : Nat) (al : k%8 = 0) (hi : k ≤ 248) {v : Value}
      (old : Slot s.cells (f.sp+addr k) v) : Slot ys (f.sp+addr k) v := by
    have p : offset (f.sp+472) = f.top+472 := h.atOffset 472 rfl (by decide)
    have l : offset (f.sp+480) = f.top+480 := h.atOffset 480 rfl (by decide)
    have inside := h.atOffset k al (by omega)
    apply preserve _ _ (by omega)
    unfold stash temp
    apply Slot.put
    · apply Slot.put
      · apply old.put
        simp only [Cell.disjoint,Bool.or_eq_true,decide_eq_true_eq]; omega
      simp only [Cell.disjoint,Bool.or_eq_true,decide_eq_true_eq]; omega
    simp only [Cell.disjoint,Bool.or_eq_true,decide_eq_true_eq]; omega
  exact ⟨⟨keep 232 rfl (by decide) old.saved.tree,keep 240 rfl (by decide) old.saved.parent,
    keep 248 rfl (by decide) old.saved.len⟩,
    ⟨keep 200 rfl (by decide) old.pos.ptr,keep 208 rfl (by decide) old.pos.left⟩⟩

theorem Space.returnSlot (h : Space f d) (cs : Cells) :
    Slot (stash f cs) (f.localSP+24) (.lit checked) :=
  M0.Runtime.Reloc.Family.Queries.SkipReturn.putSelf h.ra

end M0.Runtime.Reloc.Family.Queries.SkipFeature.Walk
