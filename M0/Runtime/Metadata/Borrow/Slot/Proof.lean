import M0.Runtime.Metadata.Borrow.Slot.Spec

/-! From a tracked physical frame to its descriptor page and word.
Page and word indices are computed relative to the rounded-down
tracked base. The metadata VA uses the absolute frame number. -/
namespace M0.Runtime.Metadata.Borrow.Slot
open MachCSL M0.Early FrameMeta Allocation Captured

def page (b : BootConfig) (a : PAddr) := BitVec.ofNat 64 (index b a / 64)
def offset (b : BootConfig) (a : PAddr) (j : Nat) := index b a % 64 * 64 + j * 8

variable {b : BootConfig} {a a' : PAddr} {m t : Memory} {j : Nat}

namespace Frame

variable (h : Frame b a)
include h

theorem position (p : Plan b) :
    a.toNat = trackedBase b.ram + index b a * 4096 ∧ index b a < frameCount b.ram := by
  have base := (trackedBounds b.ram).1
  have align := (trackedBounds b.ram).2.2
  have top := p.valid.top
  have bot := p.bottom
  have start : (trackedStart b).toNat = trackedBase b.ram := by
    rw [trackedStart,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have lo : (trackedStart b).toNat ≤ a.toNat := h.lower
  have hi : a.toNat < b.limit.toNat := h.upper
  have upper := (endpoints p.valid).2
  have exactEnd := (countBounds p.valid).2.1
  have al := h.aligned
  unfold index
  omega

theorem pageBound (p : Plan b) : page b a < Descriptor.pages b := by
  have count := (h.position p).2
  change (page b a).toNat < (Descriptor.pages b).toNat
  rw [page,BitVec.toNat_ofNat,(Descriptor.sizes p.valid).2.2.1,pageCount]
  omega

theorem pa_eq (p : Plan b) (j : Nat) (hj : j < 8) :
    (pa b a j).toNat = (selectedCursor b).tail.toNat + 64 * index b a + 8 * j :=
  (descriptorRegion p).offset (h.position p).2 hj

theorem afterDataAt (p : Plan b) (j : Nat) (hj : j < 8) :
    Input.Tail.apPA.toNat ≤ (pa b a j).toNat := by
  rw [h.pa_eq p j hj]
  have low := Descriptor.above p
  omega

theorem afterData (p : Plan b) : Input.Tail.apPA.toNat ≤ (pa b a 5).toNat :=
  h.afterDataAt p 5 (by decide)

theorem apart (h' : Frame b a') (p : Plan b) (diff : a ≠ a') (j : Nat) (hj : j < 8) :
    M0.apart (pa b a 5) 16 (pa b a' j) 8 := by
  have neq : a.toNat ≠ a'.toNat := fun eq => diff (BitVec.eq_of_toNat_eq eq)
  have here := (h.position p).1
  have there := (h'.position p).1
  unfold M0.apart
  rw [h.pa_eq p 5 (by decide),h'.pa_eq p j hj]
  omega

theorem va_eq (p : Plan b) (covered : Descriptor.covered b) (j : Nat) :
    va a j = target b (page b a) + BitVec.ofNat 64 (offset b a j) := by
  have address := Captured.address p covered (h.pageBound p)
  have bound := Captured.pageBound p covered (h.pageBound p)
  have valid := (Descriptor.sizes p.valid).2.1
  have hi := (Descriptor.frames b).isLt
  obtain ⟨eq,prior⟩ := h.position p
  unfold pageNo page at address bound
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at address bound
  unfold trackedBase at eq
  apply BitVec.eq_of_toNat_eq
  rw [va,BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
    show Setup.metaBase.toNat = 0xffffe00000000000 by decide,BitVec.toNat_ofNat,
    BitVec.toNat_add,BitVec.toNat_ofNat,page,address,offset]
  omega

theorem cell_eq (p : Plan b) (j : Nat) (hj : j < 8) :
    pa b a j = pagePA b (page b a) + BitVec.ofNat 64 (offset b a j) := by
  have bound := (descriptorRegion p).endFits
  have valid := (Descriptor.sizes p.valid).2.1
  have hi := (Descriptor.frames b).isLt
  have prior := (h.position p).2
  apply BitVec.eq_of_toNat_eq
  rw [h.pa_eq p j hj,BitVec.toNat_add,(pageWithin p (h.pageBound p)).1,
    page,BitVec.toNat_ofNat,BitVec.toNat_ofNat,offset]
  omega

theorem inRam [Board] (p : Plan b) (ram : b.ram.Within machine.ram) (j : Nat) (hj : j < 8) :
    MachCSL.inRam (pa b a j) 8 := by
  have count := (h.position p).2
  have size := Descriptor.used b
  obtain ⟨lo,hi⟩ := (descriptorRegion p).inside
  apply ram.contains
  rw [RamBank.contains,h.pa_eq p j hj]
  omega

theorem vaAligned (j : Nat) : (va a j).toNat % 8 = 0 := by
  have aligned := h.aligned
  rw [va,BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
    show Setup.metaBase.toNat = 0xffffe00000000000 by decide,BitVec.toNat_ofNat]
  omega

theorem paAligned (p : Plan b) (j : Nat) (hj : j < 8) : (pa b a j).toNat % 8 = 0 := by
  rw [h.pa_eq p j hj]
  have aligned := (descriptorRegion p).aligned
  omega

end Frame

theorem offsetBound (b : BootConfig) (a : PAddr) (hj : j < 8) : offset b a j < 4096 := by
  unfold offset
  omega

theorem Side.zero (h : Side b m a) (j : Nat) (bound : j < 8 := by decide)
    (count : j ≠ 5 := by decide) (table : j ≠ 6 := by decide) :
    Report.Word m (pa b a j) 8 0 :=
  h j bound count table

theorem Side.has (h : Side b m a) (j : Nat) (bound : j < 8 := by decide)
    (count : j ≠ 5 := by decide) (table : j ≠ 6 := by decide) : Has m (pa b a j) 8 :=
  ⟨_,h.zero j bound count table⟩

theorem Side.keep (h : Side b m a) {x : PAddr} {n : Nat} (writes : Writes m t x n)
    (sep : ∀ j, j < 8 → apart x n (pa b a j) 8) : Side b t a :=
  fun j hj nc nt => writes.keep (h j hj nc nt) (sep j hj)

theorem Side.claim (h : Side b m a) (p : Plan b) (frame : Frame b a)
    (writes : Writes m t (pa b a 5) 16) : Side b t a := by
  intro j hj count table
  apply writes.keep (h j hj count table)
  rw [apart,frame.pa_eq p 5 (by decide),frame.pa_eq p j hj]
  omega

theorem Frame.below (h : Frame b a) (p : Plan b) {x : PAddr} {n : Nat}
    (lo : x.toNat + n ≤ Input.Tail.apPA.toNat := by decide +kernel) :
    ∀ j, j < 8 → M0.apart x n (pa b a j) 8 :=
  fun j hj => .inl (Nat.le_trans lo (h.afterDataAt p j hj))

theorem Cell.keep (cell : Cell b m a) {x : PAddr} {n : Nat} (write : Writes m t x n)
    (sep : ∀ j, j < 8 → apart x n (pa b a j) 8) : Cell b t a :=
  ⟨write.keep cell.unused (sep 5 (by decide)),write.has cell.vtable,cell.side.keep write sep⟩

theorem Cell.other (cell : Cell b m a') (p : Plan b) (h : Frame b a) (h' : Frame b a')
    (diff : a ≠ a') (writes : Writes m t (pa b a 5) 16) : Cell b t a' :=
  cell.keep writes (h.apart h' p diff)

end M0.Runtime.Metadata.Borrow.Slot
