import M0.Runtime.Kspace.Table.Boot.Linear.Siblings
import M0.Runtime.Kspace.Table.Pages.Resume

/-! The permanent root has one live reference. Track its word at offset
40 independently of child occupancy at offset 0 and lock state at offset
4. A newly claimed cache page cannot alias this root. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

structure RootRef (b : BootConfig) (m : Memory) (a : PAddr) : Prop where
  frame : Slot.Frame b a
  count : Word m (Slot.pa b a 5) 8 1

variable {b : BootConfig} {m n : Memory} {a q addr : PAddr} {k d : Nat}

namespace RootRef

theorem keep (h : RootRef b m a) (edit : Writes m n q k)
    (sep : apart q k (Slot.pa b a 5) 8) : RootRef b n a :=
  ⟨h.frame,edit.keep h.count sep⟩

theorem below (h : RootRef b m a) (p : Plan b) (edit : Writes m n q k)
    (lo : q.toNat + k ≤ initStackPA.toNat + initStackSize := by decide +kernel) :
    RootRef b n a :=
  h.keep edit (.inl (Nat.le_trans lo (Nat.le_trans Cursor.Dfs.Root.stackBelow (h.frame.afterData p))))

theorem separate (h : RootRef b m a) (p : Plan b) (frame : Slot.Frame b addr)
    (lo : (Slot.pa b addr 0).toNat ≤ q.toNat) (hi : q.toNat + k ≤ (Slot.pa b addr 0).toNat + 8) :
    apart q k (Slot.pa b a 5) 8 := by
  have pos := h.frame.pa_eq p 5 (by decide)
  have base := h.frame.pa_eq p 0 (by decide)
  by_cases eq : addr = a
  · subst addr
    exact .inl (by omega)
  have gap := AllocEntry.Success.slotsApart p h.frame frame eq
  unfold apart at gap ⊢
  omega

theorem descriptor (h : RootRef b m a) (p : Plan b) (frame : Slot.Frame b addr)
    (edit : Writes m n q k) (lo : (Slot.pa b addr 0).toNat ≤ q.toNat)
    (hi : q.toNat + k ≤ (Slot.pa b addr 0).toNat + 8) : RootRef b n a :=
  h.keep edit (h.separate p frame lo hi)

theorem other (h : RootRef b m a) (p : Plan b) (frame : Slot.Frame b addr) (diff : addr ≠ a)
    (edit : Writes m n q k) (lo : (Slot.pa b addr 0).toNat ≤ q.toNat)
    (hi : q.toNat + k ≤ (Slot.pa b addr 0).toNat + 64) : RootRef b n a := by
  have gap := AllocEntry.Success.slotsApart p h.frame frame diff
  have pos := h.frame.pa_eq p 5 (by decide)
  have base := h.frame.pa_eq p 0 (by decide)
  exact h.keep edit (by unfold apart at gap ⊢; omega)

theorem preserved (h : RootRef b m a) (p : Plan b)
    (effect : AllocEntry.Success.Preserved b a d m n) : RootRef b n a := by
  have pos := h.frame.pa_eq p 5 (by decide)
  have base := h.frame.pa_eq p 0 (by decide)
  exact ⟨h.frame,effect.keep h.count (.inr (.inl ⟨by omega,by omega⟩))⟩

theorem fresh (h : RootRef b m a) (input : Insertion.Released b m addr) : addr ≠ a := by
  intro eq
  subst addr
  have bad := (Prod.mk.inj (Option.some.inj (input.unused.symm.trans h.count))).1
  contradiction

theorem install {s src t z : State} {pa word : PAddr} {i : Nat} {count : BitVec 16}
    (h : RootRef b s.mem a) (p : Plan b) (frame : Slot.Frame b addr)
    (post : Install.Post b s t addr pa word i count)
    (fin : Install.Finished b src s t z addr pa i) : RootRef b z.mem a := by
  obtain ⟨_,prior,write⟩ := post.splitCall
  obtain ⟨_,_,before,inc,after,_⟩ := write.edits p frame
  have prev := (h.below p prior.writes).below p before (Nat.le_refl _)
  have stored := prev.descriptor p frame inc (Nat.le_refl _) (by omega)
  exact (stored.below p after (Nat.le_refl _)).below p fin.stackWrites (Nat.le_refl _)

end RootRef

end M0.Runtime.Kspace.Table.Boot.Linear
