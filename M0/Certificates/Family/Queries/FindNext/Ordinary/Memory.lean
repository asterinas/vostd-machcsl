import M0.Certificates.Family.Queries.FindNext.Ordinary.Spec

/-! Offsets and frame conditions shared by the name scan, UTF-8 call,
comparison, split and stream restoration. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Writable storeStep)
open SkipReturn (Slot assign)
open SkipEnter (load move)
open SkipReturn.Search (slot value)
open Pattern (Arg Params)
set_option maxHeartbeats 5800000
set_option maxRecDepth 65536

variable [Stack.Window] {img : Image} {dt : File} {mask : Mask} {w : Window} {d : Data}
  {j limit len n m k size : Nat} {s t u : Model} {r : Regs} {xs ys zs : Cells}
  {p a : PAddr} {v : Value} {name : Fdt.Name}

open private M0.Runtime.Reloc.Family.Queries.SkipReturn.putSelf from M0.Certificates.Family.Queries.SkipReturn.Memory

theorem writeWord (h : Writable d p 8) : Slot ((Cell.mk (offset p) 8 v).put xs) p v :=
  M0.Runtime.Reloc.Family.Queries.SkipReturn.putSelf h

theorem apart {q : PAddr} {x : Value} {k : Nat}
    (h : Slot xs p v) (sep : offset q+k ≤ offset p ∨ offset p+8 ≤ offset q) :
    Slot ((Cell.mk (offset q) k x).put xs) p v := by
  apply Slot.put h
  simp only [Cell.disjoint,Bool.or_eq_true,decide_eq_true_eq]
  exact sep

theorem Kept.trans (a : Kept w xs ys) (b : Kept w ys zs) : Kept w xs zs :=
  fun i v h => b i v (a i v h)

theorem Kept.push (h : Kept w xs ys) (area : Area d w) {q : PAddr} {k : Nat} {x : Value}
    (below : offset q+k ≤ offset (high w)) :
    Kept w xs ((Cell.mk (offset q) k x).put ys) :=
  fun i v hv => apart (h i v hv) (.inl (Nat.le_trans below (area.upper i)))

theorem Kept.refl (w : Window) (xs : Cells) : Kept w xs xs := fun _ _ h => h

theorem Area.high (area : Area d w) : offset (Ordinary.high w) = offset (bp w)+232 :=
  area.off 29

theorem Area.atOff (area : Area d w) (n : Nat) (ok : n%8 = 0 ∧ n < 240 := by decide) :
    offset (bp w + (OfNat.ofNat n : PAddr)) = offset (bp w) + n := by
  have gap : n/8*8 = n := by omega
  have eq := area.off ⟨n/8,by omega⟩
  change offset (bp w + addr (n/8*8)) = offset (bp w) + n/8*8 at eq
  rw [gap] at eq
  exact eq

/-- Interval of slots between local scratch and the shared cursor. -/
def Retains (w : Window) (lo : Nat) (xs ys : Cells) :=
  ∀ a v, offset (bp w)+lo ≤ offset a → offset a+8 ≤ offset (w.cursor+0) →
    Slot xs a v → Slot ys a v

theorem Retains.refl (w : Window) (lo : Nat) (xs : Cells) : Retains w lo xs xs :=
  fun _ _ _ _ h => h

theorem Retains.below (h : Retains w n xs ys) {q : PAddr} {k : Nat} {x : Value}
    (before : offset q+k ≤ offset (bp w)+n) :
    Retains w n xs ((Cell.mk (offset q) k x).put ys) :=
  fun _ _ a b hv => apart (h _ _ a b hv) (.inl (Nat.le_trans before a))

theorem Retains.past (h : Retains w n xs ys) {q : PAddr} {k : Nat} {x : Value}
    (after : offset (w.cursor+0) ≤ offset q) :
    Retains w n xs ((Cell.mk (offset q) k x).put ys) :=
  fun _ _ a b hv => apart (h _ _ a b hv) (.inr (Nat.le_trans b after))

theorem Retains.kept (h : Retains w n xs ys) (area : Area d w) (fit : n ≤ 232 := by decide) :
    Kept w xs ys := by
  intro i v
  apply h _ _ _ (area.under i)
  have hi := area.upper i
  rw [area.high] at hi
  omega

theorem Retains.atSlot (h : Retains w n xs ys) (area : Area d w) (k : Nat)
    (hv : Slot xs (bp w + (OfNat.ofNat k : PAddr)) v)
    (ok : n ≤ k ∧ k+8 ≤ 232 ∧ k%8 = 0 := by decide) :
    Slot ys (bp w + (OfNat.ofNat k : PAddr)) v := by
  have eq := area.atOff k (by omega)
  have tail := area.before
  rw [area.high] at tail
  exact h _ _ (by omega) (by omega) hv

omit [Stack.Window] in
theorem va {b : BitVec 5} {k : BitVec 12} (h : r.get b = .lit p) :
    (r.get b).add (.lit (k.signExtend 64)) = some (.lit (p+k.signExtend 64)) := by
  rw [h]; rfl

end M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary
