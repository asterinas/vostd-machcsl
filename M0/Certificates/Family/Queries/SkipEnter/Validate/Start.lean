import M0.Certificates.Family.Queries.SkipEnter.Validate.Spec

/-! All parent-frame slots above the new frame survive the recursive
entry and the tag store. They need no fixed address or stack depth. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipEnter.Validate
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Writable storeStep)
open SkipReturn (Slot)

set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {s t : Model} {r : Regs} {cs : Cells}
  {sp cur p n a : PAddr} {caller v : Value} {j len size i : Nat}

def Keeps (xs ys : Cells) (sp : PAddr) :=
  ∀ a v, offset (sp+72)+8 ≤ offset a → Slot xs a v → Slot ys a v

theorem Above.saved {xs ys : Cells} {c : SkipReturn.Caller} (above : Above xs ys sp)
    (ord : Order sp) (h : SkipReturn.Saved xs sp c) : SkipReturn.Saved ys sp c := by
  obtain ⟨a,b,c,e⟩ := ord
  exact ⟨above _ _ (by omega) h.ra,above _ _ (by omega) h.s0,above _ _ (by omega) h.s1,
    above _ _ (by omega) h.s2,above _ _ (by omega) h.s3⟩

theorem Above.keeps {xs ys : Cells} (above : Above xs ys sp) (ord : Order sp) :
    Keeps xs ys sp := by
  obtain ⟨a,b,c,e⟩ := ord
  intro p x hi
  exact above p x (by omega)

open private M0.Runtime.Reloc.Family.Queries.SkipEnter.stays from M0.Certificates.Family.Queries.SkipEnter.Memory

theorem startAt {c : SkipReturn.Caller} {dt : File} {key : Fdt.Name}
    (src : SkipTail.Source d dt) (tag : SkipTail.Word dt mask j 1)
    (name : Name dt mask (j+4) len key) (args : Entry s (sp+80) cur caller)
    (regs : SkipReturn.Restored s sp c)
    (frm : Frame d sp) (ord : Order sp) (ok : SkipReturn.Layout sp cur)
    (pos : Position s.cells cur j (len+4)) (area : Area d sp) :
    ∃ u, Family.run mask d KA.skipNode s (blocks key.length) = some (KA.fromUtf8,u) ∧
      Utf8 u sp cur caller (j+4) len key.length ∧
      SkipReturn.Saved u.cells sp c ∧ High s.regs u.regs ∧ Keeps s.cells u.cells sp := by
  obtain ⟨u,body,out,high,cells⟩ := nameCall src tag name args frm ok pos
  refine ⟨u,body,out,by rw [cells];exact savedAt regs frm ord ok,high,?_⟩
  rw [cells]
  obtain ⟨a,b,c,e⟩ := ord
  intro q x hi slot
  apply Slot.put
  · apply M0.Runtime.Reloc.Family.Queries.SkipEnter.stays slot
    intro k mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl <;>
      simp only [Cell.disjoint,Bool.or_eq_true,decide_eq_true_eq] <;> omega
  have := area.ordered
  have := area.tail
  have := area.clear
  simp only [Cell.disjoint,Bool.or_eq_true,decide_eq_true_eq]
  omega

end M0.Runtime.Reloc.Family.Queries.SkipEnter.Validate
