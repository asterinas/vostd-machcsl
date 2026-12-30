import M0.Runtime.Kspace.Table.Boot.Edits
import M0.Runtime.Kspace.Table.Boot.Held

/-! In the ordinary direct-map case the first kernel child still
has the zero count installed by alloc_if_none. The count follows
from the archived initialization word, separately from PTE contents. -/
namespace M0.Runtime.Kspace.Table.Boot
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

variable {img : Image} {b : BootConfig} {m n : Memory} {s t u v : State}
    {r : FreeRAM} {a z q : PAddr} {x : BitVec 32} {k : Nat}

theorem Completed.header (h : Completed img b s r a x) :
    Word s.mem (Slot.pa b (a+4096) 0) 4 (AllocEntry.Claimed.data 4) := by
  obtain ⟨_,_,_,closed,installed,page⟩ := h
  have hit := List.mem_reverse.mp (page.member 0)
  rw [neighbour installed page] at hit
  obtain ⟨l,level,word⟩ := (closed.archive.children _ hit).1.data
  have eq : l = 4 := congrArg Prod.fst (Option.some.inj (level.symm.trans closed.level))
  rw [eq] at word
  exact word

/-- The first four bytes of every descriptor survive this call,
including those of the descriptor whose lock word was exchanged. -/
theorem Edits.header (e : Edits b a m n) (p : Plan b)
    (locked : Slot.Frame b a) (f : Slot.Frame b z) {value : BitVec (8*k)}
    (word : Word m q k value)
    (lo : (Slot.pa b z 0).toNat ≤ q.toNat)
    (hi : q.toNat + k ≤ (Slot.pa b z 0).toNat + 4) : Word n q k value := by
  have above := Nat.le_trans (f.afterDataAt p 0 (by decide)) lo
  apply e.keep word (.inl (Nat.le_trans Cursor.Dfs.Root.stackBelow above))
    (.inl (Nat.le_trans (by decide +kernel) above))
  rw [apart,Cursor.Lock.fieldAt p locked]
  by_cases eq : a = z
  · subst a; omega
  have different := PushFront.distinct p locked f eq 0
  unfold apart at different
  omega

theorem Inspected.firstFrame (h : Inspected img b v r a x) (p : Plan b)
    (cov : Descriptor.covered b) (narrow : Cursor.wide b.limit = false) :
    Slot.Frame b (a+4096) := by
  have frame := (h.held p cov).frame
  rw [scanTable,Cursor.Find.chosen,narrow,ite_eq_right (by decide : false ≠ true)] at frame
  exact frame

theorem Inspected.header (h : Inspected img b v r a x) (p : Plan b) (cov : Descriptor.covered b)
    (narrow : Cursor.wide b.limit = false) :
    Word v.mem (Slot.pa b (a+4096) 0) 4 (AllocEntry.Claimed.data 4) := by
  have frame := h.firstFrame p cov narrow
  obtain ⟨_,done,edit⟩ := h.edits narrow
  exact edit.header p frame frame done.header (Nat.le_refl _) (Nat.le_refl _)

theorem Inspected.rootCount (h : Inspected img b v r a x) (p : Plan b)
    (cov : Descriptor.covered b) (narrow : Cursor.wide b.limit = false) :
    Word v.mem (Slot.pa b a 0) 2 256 := by
  obtain ⟨_,⟨_,_,_,closed,_⟩,edit⟩ := h.edits narrow
  exact edit.header p (h.firstFrame p cov narrow) closed.frame closed.count
    (Nat.le_refl _) (Nat.add_le_add_left (by decide) _)

theorem Inspected.count [Board] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] (h : Inspected img b v r a x) (p : Plan b)
    (cov : Descriptor.covered b) (narrow : Cursor.wide b.limit = false) :
    owns (GF := GF) v.mem ⊢ ⌜Word v.mem (Slot.pa b (a+4096) 0) 2 0⌝ :=
  Lock.half (h.header p cov narrow)

end M0.Runtime.Kspace.Table.Boot
