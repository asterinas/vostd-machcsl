import M0.Runtime.Kspace.Table.DirectMap.PTE.Count.Client

/-! A valid-count update touches precisely the first two bytes of
the target descriptor. Every other descriptor, including a parent
or sibling, is preserved in full. The stack loses only one byte. -/
namespace M0.Runtime.Kspace.Table.DirectMap.PTE.Count
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

variable {b : BootConfig} {s t u : State} {a dst pte : PAddr}
    {n : BitVec 16}

variable {z limit q : PAddr} {k d : Nat} {value : BitVec (8*k)}

theorem Post.descriptor (h : Post b s t a dst n) (p : Plan b) (frame : Slot.Frame b a)
    (low : (physical dst).toNat + 1 ≤ initStackPA.toNat + initStackSize)
    (f : Slot.Frame b z) (word : Word s.mem q k value)
    (lo : (Slot.pa b z 0).toNat ≤ q.toNat)
    (hi : q.toNat + k ≤ (Slot.pa b z 0).toNat + 64)
    (tail : z = a → (Slot.pa b z 0).toNat + 2 ≤ q.toNat) : Word t.mem q k value := by
  have above := Nat.le_trans low (Nat.le_trans Cursor.Dfs.Root.stackBelow
    (Nat.le_trans (f.afterDataAt p 0 (by decide)) lo))
  apply h.keep word (.inl above)
  by_cases eq : z = a
  · subst z; exact .inl (tail rfl)
  have sep := PushFront.distinct p f frame eq 0
  unfold apart at *
  omega

theorem Post.other (h : Post b s t a dst n) (p : Plan b) (frame : Slot.Frame b a)
    (low : (physical dst).toNat + 1 ≤ initStackPA.toNat + initStackSize)
    (f : Slot.Frame b z) (diff : z ≠ a) (word : Word s.mem q k value)
    (lo : (Slot.pa b z 0).toNat ≤ q.toNat)
    (hi : q.toNat + k ≤ (Slot.pa b z 0).toNat + 64) : Word t.mem q k value :=
  h.descriptor p frame low f word lo hi fun eq => False.elim (diff eq)

theorem Post.tail (h : Post b s t a dst n) (p : Plan b) (frame : Slot.Frame b a)
    (low : (physical dst).toNat + 1 ≤ initStackPA.toNat + initStackSize)
    (word : Word s.mem q k value)
    (lo : (Slot.pa b a 0).toNat + 2 ≤ q.toNat)
    (hi : q.toNat + k ≤ (Slot.pa b a 0).toNat + 64) : Word t.mem q k value :=
  h.descriptor p frame low frame word (by omega) hi fun _ => lo

theorem Post.sibling (h : Post b s t a dst n) (p : Plan b) (frame : Slot.Frame b a)
    (low : (physical dst).toNat + 1 ≤ initStackPA.toNat + initStackSize)
    (f : Slot.Frame b z) (diff : z ≠ a) (word : Word s.mem (Slot.pa b z 0) k value)
    (inside : k ≤ 64 := by decide) : Word t.mem (Slot.pa b z 0) k value :=
  h.other p frame low f diff word (Nat.le_refl _) (Nat.add_le_add_left inside _)

theorem Post.stack (h : Post b s t a dst n) (p : Plan b) (frame : Slot.Frame b a)
    (word : Word s.mem q k value) (ret : apart (physical dst) 1 q k)
    (high : q.toNat + k ≤ initStackPA.toNat + initStackSize) : Word t.mem q k value :=
  h.keep word ret (.inr (Nat.le_trans high (Nat.le_trans Cursor.Dfs.Root.stackBelow
    (frame.afterDataAt p 0 (by decide)))))

theorem resultAt (room : Cursor.Room d) (lower : 304 ≤ d) :
    (physical (Setup.parent d + 8)).toNat = initStackPA.toNat + (Replace.depth d + 8) :=
  ((parentRoom room lower).slot 8).2

theorem resultLow (room : Cursor.Room d) (lower : 304 ≤ d) :
    (physical (Setup.parent d + 8)).toNat + 1 ≤ initStackPA.toNat + initStackSize := by
  rw [resultAt room lower]
  have := (parentRoom room lower).upper
  omega

theorem Post.record (h : Post b s t a (Setup.parent d + 8) n) (p : Plan b)
    (frame : Slot.Frame b a) (room : Cursor.Room d) (lower : 304 ≤ d)
    {guard idx : PAddr} (old : Replace.Pass.Record s.mem (Replace.depth d) guard pte idx) :
    Replace.Pass.Record t.mem (Replace.depth d) guard pte idx := by
  have r := parentRoom room lower
  have keep (i : Nat) {x : PAddr}
      (w : PadIntegral.Read imageBank s.mem (Setup.parent d + BitVec.ofNat 64 i) 8 x)
      (al : i % 8 = 0 := by decide) (lo : 24 ≤ i := by decide)
      (hi : i + 8 ≤ 48 := by decide) :
      PadIntegral.Read imageBank t.mem (Setup.parent d + BitVec.ofNat 64 i) 8 x := by
    have pos : (physical (Setup.parent d + BitVec.ofNat 64 i)).toNat =
        initStackPA.toNat + (Replace.depth d + i) := (r.slot i al (by omega)).2
    have := r.upper
    exact ⟨w.1,h.stack p frame w.2 (.inl (by rw [pos,resultAt room lower]; omega)) (by omega)⟩
  exact ⟨keep 24 old.guard,keep 32 old.pte,keep 40 old.slot⟩

end M0.Runtime.Kspace.Table.DirectMap.PTE.Count
