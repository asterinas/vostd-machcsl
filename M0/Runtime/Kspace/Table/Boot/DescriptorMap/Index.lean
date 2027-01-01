import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Entry
import M0.Runtime.Kspace.Table.DirectMap.Check.Index
import M0.Runtime.Kspace.Table.DirectMap.Check.Link

/-! Index the descriptor address by the width of the currently
locked page table. Equality of the tags is enough to use the
target-level branch of CursorMut::map. -/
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

def slot (page : Page) (v : PAddr) := v.toNat / page.width % 512

theorem slotBound (page : Page) (v : PAddr) : slot page v < 512 := Nat.mod_lt _ (by decide)

theorem slotIndex (page : Page) (v : PAddr) :
    Check.shiftedLevel page v &&& 511 = Table.Enter.ord (slot page v) :=
  Check.indexLevel page v

theorem hasChild {q : Page} (lt : page.tag < q.tag) : ∃ j, q = .large j := by
  cases q with
  | large i => exact ⟨i,rfl⟩
  | base =>
    cases page with
    | base => exact False.elim (by revert lt; decide +kernel)
    | large j => cases j <;> exact False.elim (by revert lt; decide +kernel)

abbrev vpn (b : BootConfig) := slot (livePage b) (descriptorStart b)

theorem Entered.fields (h : Entered img b s t z r a x word parent)
    (small : Cursor.wide b.limit = false) :
    Check.Guard z.mem (node b r a parent) cursorDepth (livePage b) (descriptorStart b) :=
  Check.Guard.ofObjectAt h.object (liveTag small)

end M0.Runtime.Kspace.Table.Boot.DescriptorMap
