import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Apply

/-! Read back the page contents, allocator inventory, cursor and
occupancy at the first table or page-size boundary. -/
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

open Install.Leaf (cursorBase)
open PadIntegral (Read)

def mappedBytes (b : BootConfig) := mappedLeaves b * (width b).width

theorem progress (p : Plan b) (small : Cursor.wide b.limit = false) (region : Backed b) :
    0 < mappedLeaves b ∧ firstIndex b + mappedLeaves b ≤ 512 ∧
    (bytesLeft b).toNat + mappedBytes b = (length b).toNat ∧
    ((bytesLeft b).toNat < (width b).width ∨ firstIndex b + mappedLeaves b = 512) := by
  have span := initialSpan p small region
  have le : mappedLeaves b ≤ Install.Series.length (width b) (descriptorStart b) (length b) :=
    Nat.le_refl _
  exact ⟨span.nonempty,(Install.Series.extent le).2,(span.addrs le).2.2,span.last⟩

theorem contents (b : BootConfig) (word : PAddr) (k : Nat) :
    Table.Enter.selected (data b word) k =
      if firstIndex b ≤ k ∧ k < firstIndex b + mappedLeaves b then
        PageEntry.value (Install.Series.pos (width b) (base b) (k - firstIndex b)) (Borrow.Leaf.byte word)
      else 0 := by
  rw [data,Install.selectedPages,Table.Enter.selectedZero]

theorem Applied.resources (h : Applied img b t v r a word parent) (p : Plan b) :
    Cursor.Lock.HeldAt b v.mem (destination b r a parent) (width b).level ∧
    Stock img b v.mem (balance b r a).pending.reverse (balance b r a).count word a ∧
    Cached.Usable b a (balance b r a) ∧ 3 ≤ (balance b r a).pending.length ∧
    Word v.mem (Slot.pa b (destination b r a parent) 0) 2 (BitVec.ofNat 16 (mappedLeaves b)) := by
  obtain ⟨_,dest,done⟩ := h.trace
  exact ⟨done.frame.header p dest.held.frame dest.held,
    done.frame.edits.stock p dest.input.frame dest.away dest.stock,dest.usable,dest.enough,
    done.after.count⟩

theorem Applied.position (h : Applied img b t v r a word parent) :
    Read imageBank v.mem (cursorBase + 80) 8 (descriptorStart b + BitVec.ofNat 64 (mappedBytes b)) ∧
    Read imageBank v.mem (cursorBase + 96) 8 (descriptorEnd b) ∧
    Read imageBank v.mem (cursorBase + 105) 1 (livePage b).level ∧
    v.regs.get 3 = KA.cpuLocal := by
  obtain ⟨_,_,done⟩ := h.trace
  exact ⟨done.after.fields.start,done.after.fields.stop,done.after.fields.current,done.after.gp⟩

theorem Applied.again (h : Applied img b t v r a word parent) (more : bytesLeft b ≠ 0) :
    ∃ z, Largest.Next.Post z v cursorDepth
      (base b + BitVec.ofNat 64 (mappedBytes b)) (descriptorStart b + BitVec.ofNat 64 (mappedBytes b))
      (bytesLeft b) := by
  obtain ⟨_,_,done⟩ := h.trace
  obtain ⟨z,iter⟩ := done.after.iterated
  exact ⟨z,iter.again more⟩

end M0.Runtime.Kspace.Table.Boot.DescriptorMap
