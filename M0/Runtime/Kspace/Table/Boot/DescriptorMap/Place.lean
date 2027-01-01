import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Index
import M0.Runtime.Kspace.Table.Boot.Install.Leaf.Link

/-! The descriptor allocation and the virtual metadata interval
supply two independent addresses. A matching guard suffices to
install the first selected leaf, with no additional allocation. -/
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

theorem encodable (p : Plan b) (small : Cursor.wide b.limit = false)
    (region : Backed b) : Borrow.Encode.guardMask &&& base b = 0 := by
  have endAt := region.inside.2
  have limit : b.limit.toNat = b.ram.limit := Nat.mod_eq_of_lt p.top.2
  simp only [Cursor.wide,decide_eq_false_iff_not] at small
  exact Borrow.Encode.Fits.guard ⟨by omega,region.aligned⟩

abbrev firstIndex (b : BootConfig) := slot (width b) (descriptorStart b)
abbrev ReadyToWrite (b : BootConfig) (s : State) (child word : PAddr) :=
  Install.Leaf.Ready b s child (width b) (descriptorStart b) (base b) word (firstIndex b) 0

theorem Entered.readyToWrite (h : Entered img b s t z r a x word parent)
    (p : Plan b) (small : Cursor.wide b.limit = false) (region : Backed b)
    (same : width b = livePage b) : ReadyToWrite b z (node b r a parent) word := by
  have guard := h.fields small
  rw [← same] at guard
  have level := h.object.level
  have rank := h.supply.held.level
  rw [← liveLevel small,← same] at rank level
  exact ⟨⟨h.post.cursor,h.post.tag,h.post.factor,h.post.bias⟩,h.post.stack,h.post.arg,guard,
    level,h.supply.held.frame,h.supply.mapped,slotIndex _ _,slotBound _ _,h.post.space,
    h.post.request,rank,h.supply.count,h.supply.stock.isa,encodable p small region⟩

end M0.Runtime.Kspace.Table.Boot.DescriptorMap

