import M0.Certificates.Family.Queries.SkipEnter.Validate.Spec

/-! Disjointness of the twelve saved registers, the return payload
and all older frames, for any permitted aligned stack location. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipEnter.Validate
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Writable storeStep)
open SkipReturn (Slot)

set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {s t : Model} {r : Regs} {cs : Cells}
  {sp cur p n a dst high ra : PAddr} {caller v : Value} {j len size i : Nat}

open private M0.Runtime.Reloc.Family.Queries.SkipReturn.putSelf from M0.Certificates.Family.Queries.SkipReturn.Memory

private theorem spillSlot (area : Buffer d sp dst high) (k : Fin 12) (xs : List (Fin 12)) (mem : k ∈ xs) :
    Slot (xs.foldr (fun i ys => (entry sp r i).put ys) cs) (base sp + addr (8*k.val)) (r.get (reg k)) := by
  induction xs with
  | nil => contradiction
  | cons i xs ih =>
    rw [List.foldr_cons]
    by_cases same : i = k
    · subst i
      exact M0.Runtime.Reloc.Family.Queries.SkipReturn.putSelf (area.spill k)
    apply Slot.put (ih ((List.mem_cons.mp mem).resolve_left (Ne.symm same)))
    simp only [Cell.disjoint,entry,Bool.or_eq_true,decide_eq_true_eq,area.off]
    omega

private theorem writes (old : Slot cs a v)
    (low : offset a + 8 ≤ offset dst ∨ offset (dst+16)+8 ≤ offset a)
    (area : Buffer d sp dst high) : Slot (filled cs dst j size) a v := by
  have x := area.ordered
  have y := area.tail
  refine Slot.put (Slot.put (Slot.put old _ ?_) _ ?_) _ ?_
  all_goals simp only [Cell.disjoint,Bool.or_eq_true,decide_eq_true_eq]; omega

theorem stored (area : Buffer d sp dst high) : Stored (filled (spill cs sp r) dst j size) sp r := by
  constructor
  intro k
  apply writes _ _ area
  · exact spillSlot area k _ (by simp)
  left
  rw [area.off]
  have x := area.before
  omega

theorem untouched (area : Buffer d sp dst high)
    (lower : offset (base sp)+96 ≤ offset a)
    (clear : offset a+8 ≤ offset dst ∨ offset (dst+16)+8 ≤ offset a)
    (old : Slot cs a v) : Slot (filled (spill cs sp r) dst j size) a v := by
  apply writes _ clear area
  unfold spill
  generalize List.finRange 12 = xs
  induction xs with
  | nil => exact old
  | cons i xs ih =>
    apply Slot.put ih
    simp only [Cell.disjoint,entry,Bool.or_eq_true,decide_eq_true_eq,area.off]
    omega

theorem keep (area : Buffer d sp dst high) : ∀ a v, offset high ≤ offset a → Slot cs a v →
    Slot (filled (spill cs sp r) dst j size) a v := by
  intro p x hi old
  have f := area.before
  have g := area.ordered
  have h := area.tail
  have l := area.clear
  exact untouched area (by omega) (.inr (by omega)) old

theorem result (area : Buffer d sp dst high) :
    Slot (filled cs dst j size) dst (.lit 0) ∧
    Slot (filled cs dst j size) (dst+8) (.ptr (addr j)) ∧
    Slot (filled cs dst j size) (dst+16) (.lit (addr size)) := by
  have tag := area.tag
  have len := area.size
  rw [show dst+(0:PAddr) = dst from BitVec.add_zero _] at tag
  refine ⟨M0.Runtime.Reloc.Family.Queries.SkipReturn.putSelf tag,
    Slot.put (Slot.put (M0.Runtime.Reloc.Family.Queries.SkipReturn.putSelf area.ptr) _ ?_) _ ?_,
    Slot.put (M0.Runtime.Reloc.Family.Queries.SkipReturn.putSelf len) _ ?_⟩
  all_goals have x := area.ordered; have y := area.tail
  all_goals simp only [Cell.disjoint,Bool.or_eq_true,decide_eq_true_eq]; omega

end M0.Runtime.Reloc.Family.Queries.SkipEnter.Validate
