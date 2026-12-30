import M0.Runtime.Kspace.Table.Boot.Linear.Fill.Finish

/-! Decode the installed tables through the exclusive physical limit,
and locate an empty entry at every higher address in the same root slot. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear.Fill
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {b : BootConfig} {s t u v z w y j : State} {a word : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32} {real : BootImage} {i k : Nat}

def endPC (b : BootConfig) :=
  if b.limit.toNat % 2^30 = 0 then KA.cursorNew else Loop.finishedPC

/-- Compute the first uncovered address from the installed leaf counts. -/
def endAt (b : BootConfig) := through b (slots b) + childSlots b * 4096

structure Final (img : Image) (b : BootConfig) (s z : State) (r : FreeRAM)
    (a : PAddr) (x : BitVec 32) (word : PAddr) : Prop where
  bounds : Cursor.Range b.limit
  trace : ∃ t, Advanced img b s t r a x word ∧
    if b.limit.toNat % 2^30 = 0 then z = t else Exit img b z r a word ∧ savedBounds z = savedBounds t

theorem Final.aligned (h : Final img b s z r a x word) (zero : b.limit.toNat % 2^30 = 0) :
    endPC b = KA.cursorNew ∧ ∃ u, Reached img b s u r a x word ∧ ReadyNext b u z a word := by
  obtain ⟨t,first,eq⟩ := h.trace
  rw [ite_eq_left zero] at eq
  subst z
  exact ⟨ite_eq_left zero,(first.aligned zero).2⟩

theorem Final.complete (h : Final img b s z r a x word) (rest : b.limit.toNat % 2^30 ≠ 0) :
    endPC b = Loop.finishedPC ∧ z.regs.get 10 = b.limit ∧ Exit img b z r a word := by
  obtain ⟨_,_,out⟩ := h.trace
  rw [ite_eq_right rest] at out
  exact ⟨ite_eq_right rest,out.1.limit h.bounds,out.1⟩

theorem Final.mixed (h : Final img b s z r a x word) (more : residue b ≠ 0) :
    ∃ t, Ready img b t r a word (slots b) ∧ ChildComplete img b t z r a word := by
  have rest : b.limit.toNat % 2^30 ≠ 0 := by
    have := medium more
    omega
  obtain ⟨_,_,out⟩ := h.complete rest
  obtain ⟨t,state,after⟩ := out.trace
  rw [ite_eq_right more] at after
  exact ⟨t,state,after⟩

theorem Final.account (h : Final img b s z r a x word) : endAt b = b.limit.toNat := by
  rw [endAt,childSize h.bounds,through]
  split
  · rename_i zero
    simp [residue,zero]
  have exactEnd := (range h.bounds (Nat.le_refl (slots b))).account
  rw [posNat (Nat.le_refl _),(endFacts h.bounds).1] at exactEnd
  exact exactEnd

theorem Final.mapped (h : Final img b s z r a x word) (small : Cursor.wide b.limit = false)
    {pa : PAddr} (covered : pa.toNat < b.limit.toNat) :
    if pa.toNat < count b * 2^30 then Resolves (finalTable b r a word) b r a word pa
    else if pa.toNat < through b (slots b) then
      TailResolvesIn (activeTable b r a word) b r a word pa (slots b)
    else TailWalk (childPages b word (childSlots b)) b r a word pa (slots b) (pa.toNat / 4096 % 512) 0
      (linkedTable b r a word) := by
  rw [← h.account] at covered
  obtain ⟨_,first,_⟩ := h.trace
  by_cases lt : pa.toNat < through b (slots b)
  · rw [ite_eq_left lt]
    have old := first.mappedThrough small (i := slots b) (Nat.sub_le _ 1) lt
    split at old
    · rw [ite_eq_left (by assumption)]
      exact old
    rw [ite_eq_right (by assumption)]
    exact earlier old
  have more : residue b ≠ 0 := by
    intro done
    rw [endAt,childSize h.bounds,done,Nat.add_zero] at covered
    exact lt covered
  have after := Nat.le_of_not_gt lt
  have high : pa.toNat < 2^39 := by
    have := h.account
    simp only [Cursor.wide,decide_eq_false_iff_not] at small
    omega
  have old := first.missingThrough small after high
  obtain ⟨_,_,out⟩ := h.mixed more
  obtain ⟨_,pub⟩ := out.published
  have late : ¬ pa.toNat < count b * 2^30 := by rw [atMedium more] at after; omega
  rw [ite_eq_right late,ite_eq_right lt]
  exact pub.mapped h.bounds small more old after covered

theorem Final.missing (h : Final img b s z r a x word) (small : Cursor.wide b.limit = false)
    {pa : PAddr} (lo : b.limit.toNat ≤ pa.toNat) (hi : pa.toNat < 2^39) :
    if residue b = 0 then MissingAt b r a word pa (slots b)
    else MissingIn (linkedTable b r a word) b r a word pa (some (slots b)) (childPages b word (childSlots b)) := by
  obtain ⟨_,first,_⟩ := h.trace
  rw [← h.account,endAt] at lo
  have old := first.missingThrough (i := slots b) small (by omega) hi
  split
  · exact old
  rename_i more
  obtain ⟨_,_,out⟩ := h.mixed more
  obtain ⟨_,pub⟩ := out.published
  exact pub.absent more old lo hi

end M0.Runtime.Kspace.Table.Boot.Linear.Fill
