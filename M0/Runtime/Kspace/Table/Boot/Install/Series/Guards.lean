import M0.Runtime.Kspace.Table.Boot.Install.Series.Link
import M0.Runtime.Kspace.Table.DirectMap.Drop.Spec

/-! A series changes counts, the current guard tag and the cursor VA.
The parent pointers and all other active table locks are still live. -/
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

variable {src : State}

open DirectMap.Drop (tag)

def guardIndex (l : Page) := l.tag.toNat - 1

theorem guardTag (l : Page) :
    cursorBase + Check.slotOffset l = tag cursorDepth (guardIndex l) := by
  cases l with
  | base => decide +kernel
  | large g => cases g <;> decide +kernel

theorem slotBounds {i : Nat} (h : i < 4) :
    (physical (Stack.addr cursorDepth)).toNat ≤ (physical (tag cursorDepth i)).toNat ∧
    (physical (tag cursorDepth i)).toNat + 16 ≤ (physical (cursorBase + 80)).toNat ∧
    (physical (tag cursorDepth i + 8)).toNat = (physical (tag cursorDepth i)).toNat + 8 ∧
    (physical (cursorBase + 80)).toNat ≤ (physical (cursorBase + 104)).toNat := by
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl|rfl|rfl|rfl <;> decide +kernel

theorem guardSeparate (l : Page) (h : i < 4) :
    (i ≠ guardIndex l →
      apart (physical (cursorBase + Check.slotOffset l)) 8 (physical (tag cursorDepth i)) 8) ∧
    apart (physical (cursorBase + Check.slotOffset l)) 8 (physical (tag cursorDepth i + 8)) 8 := by
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl|rfl|rfl|rfl <;> cases l with
  | base => decide +kernel
  | large g => cases g <;> decide +kernel

theorem Preserved.tagAt (h : Preserved b q o m) (bound : i < 4) (ne : i ≠ guardIndex q.page)
    {x} (old : Read imageBank o (tag cursorDepth i) 8 x) :
    Read imageBank m (tag cursorDepth i) 8 x := by
  obtain ⟨lo,sz,_,hi⟩ := slotBounds bound
  exact h.keep old lo (by omega) (.inr (by omega)) ((guardSeparate q.page bound).1 ne)

theorem Preserved.ptrAt (h : Preserved b q o m) (bound : i < 4)
    {x} (old : Read imageBank o (tag cursorDepth i + 8) 8 x) :
    Read imageBank m (tag cursorDepth i + 8) 8 x := by
  obtain ⟨lo,sz,by8,hi⟩ := slotBounds bound
  exact h.keep old (by omega) (by omega) (.inr (by omega)) (guardSeparate q.page bound).2

theorem Preserved.beginAt (h : Preserved b q o m)
    {x} (old : Read imageBank o (cursorBase + 88) 8 x) :
    Read imageBank m (cursorBase + 88) 8 x := by
  apply h.keep old (by decide +kernel) (by decide +kernel) (by decide +kernel)
  cases q.page with
  | base => decide +kernel
  | large j => cases j <;> decide +kernel

end M0.Runtime.Kspace.Table.Boot.Install.Series
