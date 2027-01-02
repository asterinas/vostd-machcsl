import M0.Runtime.Kspace.Table.Boot.Install.Series.Spec

/-! Count writes preserve the remaining six bytes of the descriptor
header. The same write history transports the allocator inventory and
the read-only ISA parameters over any number of iterations. -/
namespace M0.Runtime.Kspace.Table.Boot.Install.Series
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open DirectMap Linear Linear.Fill
open Install.Leaf (cursorBase)
open PadIntegral (Read)
open Report (Word)
open Iris Iris.BI Iris.ProofMode

set_option maxHeartbeats 2200000
set_option maxRecDepth 65536

variable {b : BootConfig} {img : Image} {s t u v w z : State} {m o : Memory}
    {pa va n a word : PAddr} {l g : Page} {i k j : Nat}

variable {q : Request}

variable {f : Memory} {x : PAddr}

theorem Preserved.rootRef (h : Preserved b q o m) (p : Plan b) (frame : Slot.Frame b q.node)
    (old : RootRef b o a) : RootRef b m a := by
  have high := Nat.le_trans Cursor.Dfs.Root.stackBelow (old.frame.afterData p)
  exact ⟨old.frame,h.edits.headers old.count high
    (old.separate p frame (Nat.le_refl _) (by omega))⟩

theorem Preserved.refl (b : BootConfig) (q : Request) (m : Memory) : Preserved b q m m :=
  ⟨.refl,fun old _ _ _ _ => old⟩

theorem Preserved.trans (h : Preserved b q o m) (h' : Preserved b q m f) : Preserved b q o f := by
  refine ⟨?_,fun read lo hi av ap => h'.keep (h.keep read lo hi av ap) lo hi av ap⟩
  have effects := h'.edits
  clear h'
  induction effects with
  | refl => exact h.edits
  | stack _ write low ih => exact ih.stack write low
  | count _ write ih => exact ih.count write

theorem Preserved.header (h : Preserved b q o m) (p : Plan b) (frame : Slot.Frame b q.node)
    {k : BitVec 8} (old : Cursor.Lock.HeldAt b o a k) :
    Cursor.Lock.HeldAt b m a k := by
  have high := Nat.le_trans Cursor.Dfs.Root.stackBelow (old.frame.afterDataAt p 0 (by decide))
  apply old.afterCount p
  intro addr sz val word lo hi
  apply h.edits.headers word (by omega)
  by_cases eq : q.node = a
  · rw [eq]; exact .inl lo
  have sep := AllocEntry.Success.slotsApart p old.frame frame eq
  unfold apart at sep ⊢
  omega

theorem Preserved.rank (h : Preserved b q o m) (p : Plan b) (frame : Slot.Frame b q.node)
    (before : Word o (Slot.pa b q.node 0 + 3) 1 q.page.level) :
    Word m (Slot.pa b q.node 0 + 3) 1 q.page.level := by
  have low := Nat.le_trans Cursor.Dfs.Root.stackBelow (frame.afterDataAt p 0 (by decide))
  have three : (Slot.pa b q.node 0 + 3).toNat = (Slot.pa b q.node 0).toNat + 3 :=
    Slot.fieldNat (i := 3) (frame.paAligned p 0 (by decide)) (by decide)
  exact h.edits.headers before (by omega) (.inl (by omega))

theorem Preserved.has (h : Preserved b q o m) (old : Has o a k) : Has m a k := by
  have edits := h.edits
  clear h
  induction edits with
  | refl => exact old
  | stack _ write _ ih | count _ write ih => exact write.has ih

theorem Preserved.isa (h : Preserved b q o m) (p : Plan b) (frame : Slot.Frame b q.node)
    (before : PTE.Encode.ISA o q.word b.harts) : PTE.Encode.ISA m q.word b.harts := by
  have high := frame.afterDataAt p 0 (by decide)
  have effects := h.edits
  clear h
  induction effects with
  | refl => exact before
  | stack _ write low ih => exact ih.stack write (Nat.le_trans low (by decide +kernel))
  | count _ write ih =>
    exact ih.high write high

theorem Preserved.stack (h : Preserved b q o m) (edit : Writes m f x k)
    (below : x.toNat + k ≤ (physical (Stack.addr cursorDepth)).toNat ∨
      (physical (cursorBase + 104)).toNat ≤ x.toNat)
    (high : x.toNat + k ≤ initStackPA.toNat + initStackSize) : Preserved b q o f := by
  refine ⟨h.edits.stack edit high,?_⟩
  intro addr width val read lo hi av ap
  exact ⟨read.1,edit.keep (h.keep read lo hi av ap).2 (by unfold apart; omega)⟩

theorem Preserved.count (h : Preserved b q o m) (p : Plan b) (frame : Slot.Frame b q.node)
    (edit : Writes m f (Slot.pa b q.node 0) 2) : Preserved b q o f := by
  refine ⟨h.edits.count edit,?_⟩
  intro addr width value read lo hi av ap
  exact ⟨read.1,edit.keep (h.keep read lo hi av ap).2
    (.inr (Nat.le_trans hi (Nat.le_trans (by decide +kernel) (frame.afterDataAt p 0 (by decide)))))⟩

end M0.Runtime.Kspace.Table.Boot.Install.Series
