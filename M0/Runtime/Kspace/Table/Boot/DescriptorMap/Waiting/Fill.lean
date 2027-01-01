import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Waiting.Spec
import M0.Runtime.Kspace.Table.Boot.Install.Series.Frames

/-! Only the active leaf count changes during the PTE loop. The saved
root and the untouched kernel page survive every iteration. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear Linear.Fill
open Report (Word)

set_option maxHeartbeats 2600000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u v w z : State} {a word child : PAddr}
    {img : Image} {r : FreeRAM} {x y : BitVec 32} {real : BootImage} {i d : Nat}

open Cursor.New
variable {g : Pack.Guard} {inv : Cached.Inventory}

open DirectMap
open Cursor.Dfs.Start (Depth)
variable {parent : PAddr} {l : Depth} {page : Page}

variable {n m o : Memory} {addr q fresh : PAddr} {j k : Nat} {xs : List PAddr}

open Install.Leaf (cursorBase)

theorem Waiting.filled {request : Install.Series.Request}
    (h : Waiting b m a request.node inv) (p : Plan b)
    (frame : Slot.Frame b request.node) (out : Install.Series.Preserved b request m n) :
    Waiting b n a request.node inv := by
  apply h.same
  · have read : PadIntegral.Read imageBank m (Stack.addr cursorDepth) 8 (Slot.va a 0) :=
      ⟨by decide +kernel,h.root⟩
    have gap : apart (physical (cursorBase + Check.slotOffset request.page)) 8
        (physical (Stack.addr cursorDepth)) 8 := by
      cases request.page with
      | base => decide +kernel
      | large j => cases j <;> decide +kernel
    exact (out.keep read (Nat.le_refl _) (by decide +kernel) (by decide +kernel) gap).2
  intro addr ne page
  apply page.transfer p
  intro x k val prior lo hi
  have sep := AllocEntry.Success.slotsApart p page.frame frame ne
  refine out.edits.headers prior (Nat.le_trans Cursor.Dfs.Root.stackBelow (Nat.le_trans
    (page.frame.afterDataAt p 0 (by decide)) lo)) ?_
  unfold apart at sep ⊢
  omega

theorem Waiting.usingPage {request : Install.Series.Request} (h : Waiting b m a child inv)
    (p : Plan b) (frame : Slot.Frame b child) (same : request.node = child)
    (out : Install.Series.Preserved b request m n) : Waiting b n a child inv := by
  subst child
  exact h.filled p frame out


end M0.Runtime.Kspace.Table.Boot.DescriptorMap
