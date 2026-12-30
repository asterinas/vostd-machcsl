import M0.Runtime.Kspace.Table.Boot.Linear.Spec

/-! After the complete GiB leaves, the loop either reaches the cursor
destructor setup or sends the first smaller leaf to CursorMut::map.
The request at the call site still refers to the old physical offset,
while the saved iterator registers already account for the new leaf. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open DirectMap
open PadIntegral (Read)

set_option maxRecDepth 65536
set_option maxHeartbeats 3600000

variable {origin : Memory} {gp : PAddr} {b : BootConfig} {t : State} {a word : PAddr}

theorem left_eq_zero_iff (b : BootConfig) :
    left b (count b) = 0 ↔ b.limit.toNat % 2^30 = 0 := by
  rw [←rest]
  exact ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩

theorem terminal_eq (b : BootConfig) :
    terminal b = if b.limit.toNat % 2^30 = 0 then Loop.finishedPC else DirectMap.exitPC := by
  simp only [terminal,Loop.targetPC,left_eq_zero_iff]

def tailPage (b : BootConfig) : Page :=
  if 2^21 ≤ b.limit.toNat % 2^30 then .large .second else .base

/-- For a sub-GiB suffix, only the 2 MiB alignment test can still
affect the choice. This applies both before and after the first store. -/
theorem selectSmaller {pa n : PAddr} (short : n.toNat < 2^30)
    (alignment : 2^21 ≤ n.toNat → pa.toNat % 2^21 = 0 ∧ (direct pa).toNat % 2^21 = 0) :
    Loop.selected pa n = if 2^21 ≤ n.toNat then .large .second else .base := by
  have miss (l : Page) (width : 2^30 ≤ l.width) : ¬l.Fits pa (direct pa) n :=
    fun fit => (Nat.not_le.mpr short) (Nat.le_trans width (Page.fits_iff.mp fit).1)
  have second : (Page.large .second).Fits pa (direct pa) n ↔ 2^21 ≤ n.toNat := by
    rw [Page.fits_iff]
    exact ⟨And.left, fun h => ⟨h,alignment h⟩⟩
  simp only [Loop.selected,largest,ite_eq_right (miss (.large .fourth) (by decide +kernel)),
    ite_eq_right (miss (.large .third) (by decide +kernel)),second]

theorem selectedTail (base : Cursor.Range b.limit) :
    Loop.selected (offset (count b)) (left b (count b)) = tailPage b := by
  rw [tailPage,← rest]
  apply selectSmaller
  · rw [rest]
    exact Nat.mod_lt _ (by decide)
  intro _
  have phys := offset_nat (Nat.le_refl (count b))
  have virt := aligned base (Nat.le_refl _)
  exact ⟨by omega,by omega⟩

structure TailRequest (b : BootConfig) (t : State) (l : Page) : Prop where
  stack : t.regs.get 2 = Stack.addr cursorDepth
  cursor : t.regs.get 10 = Stack.addr cursorDepth + 48
  arg : t.regs.get 11 = Stack.addr cursorDepth + 208
  ra : t.regs.get 1 = DirectMap.returnPC
  width : t.regs.get 12 = l.word
  size : t.regs.get 19 = left b (count b) - l.word
  target : t.regs.get 20 = direct (offset (count b)) + l.word
  following : t.regs.get 25 = offset (count b) + l.word
  present : Read imageBank t.mem (Stack.addr cursorDepth + 208) 1 1
  level : Read imageBank t.mem (Stack.addr cursorDepth + 209) 1 l.level
  flags : Read imageBank t.mem (Stack.addr cursorDepth + 210) 2 0x304
  kind : Read imageBank t.mem (Stack.addr cursorDepth + 212) 1 2
  address : Read imageBank t.mem (Stack.addr cursorDepth + 216) 8 (offset (count b))
  space : Walk.StackSpace t.mem
  fits : l.Fits (offset (count b)) (direct (offset (count b))) (left b (count b))
  balance : (t.regs.get 19).toNat + l.width = b.limit.toNat % 2^30
  range : Loop.Range b.limit (t.regs.get 25) (t.regs.get 19)

theorem Done.finished (h : Done origin b t a word gp) (zero : b.limit.toNat % 2^30 = 0) :
    terminal b = Loop.finishedPC ∧ Loop.Ready t cursorDepth b.limit 0 ∧
    t.regs.get 10 = b.limit := by
  obtain ⟨s,ready,out⟩ := h.trace
  have empty := (left_eq_zero_iff b).mpr zero
  have last : offset (count b) = b.limit := by
    rw [eq_comm,←BitVec.zero_add (offset (count b)),←BitVec.sub_eq_iff_eq_add]
    exact empty
  have loop := ready.loop
  rw [Loop.Post,ite_eq_left empty,last] at out
  rw [empty,last] at loop
  rw [out,terminal_eq,ite_eq_left zero]
  exact ⟨rfl,⟨loop.room,loop.space,loop.stack,loop.address,loop.size,loop.target,
    loop.stride,loop.flags,loop.kind,loop.present⟩,rfl⟩

theorem Done.tailRequest (h : Done origin b t a word gp) (base : Cursor.Range b.limit)
    (nonzero : b.limit.toNat % 2^30 ≠ 0) :
    terminal b = DirectMap.exitPC ∧ TailRequest b t (tailPage b) := by
  obtain ⟨_,_,out⟩ := h.trace
  have more := mt (left_eq_zero_iff b).mp nonzero
  rw [Loop.Post,ite_eq_right more] at out
  have r := range base (Nat.le_refl (count b))
  obtain ⟨after,_,_,_,balance⟩ := out.progress r more
  obtain ⟨_,_,_,_,post⟩ := out
  rw [terminal_eq,ite_eq_right nonzero,←selectedTail base]
  rw [rest] at balance
  exact ⟨rfl,⟨post.stack,post.cursor,post.arg,post.ra,post.width,post.size,post.target,
    post.following,post.present,post.level,post.flags,post.kind,post.address,post.space,
    largest_fits (r.base more),balance,after⟩⟩

theorem Done.tail (h : Done origin b t a word gp) (base : Cursor.Range b.limit) :
    if b.limit.toNat % 2^30 = 0 then
      terminal b = Loop.finishedPC ∧ Loop.Ready t cursorDepth b.limit 0 ∧ t.regs.get 10 = b.limit
    else if 2^21 ≤ b.limit.toNat % 2^30 then
      terminal b = DirectMap.exitPC ∧ TailRequest b t (.large .second)
    else
      terminal b = DirectMap.exitPC ∧ TailRequest b t .base := by
  split
  · exact h.finished (by assumption)
  next nonzero =>
    have sent := h.tailRequest base nonzero
    unfold tailPage at sent
    split
    · rw [ite_eq_left (by assumption)] at sent
      exact sent
    · rw [ite_eq_right (by assumption)] at sent
      exact sent

end M0.Runtime.Kspace.Table.Boot.Linear
