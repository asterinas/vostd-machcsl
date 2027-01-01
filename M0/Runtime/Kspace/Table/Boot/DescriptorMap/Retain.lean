import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Entry
import M0.Runtime.Kspace.Table.DirectMap.Drop.Proof

/-! An allocation can change a lower guard slot. Its parent retains
its lock and descriptor pointer until the destructor takes ownership. -/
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

open DirectMap.Drop (tag)
open PadIntegral (Read)
variable {m n : Memory} {root addr : PAddr} {level : BitVec 8}

structure Header (b : BootConfig) (m : Memory) (addr : PAddr) (level : BitVec 8) : Prop where
  held : Cursor.Lock.HeldAt b m addr level
  mapped : Memset.Region b.ram addr 4096

abbrev View (b : BootConfig) (m : Memory) (root : PAddr) :=
  DirectMap.Drop.View m cursorDepth root (guard b) (descriptorStart b) (descriptorEnd b)

structure Anchor (b : BootConfig) (m : Memory) (root : PAddr) : Prop where
  original : Header b m root (livePage b).level
  view : View b m root

def TagWrites (g : Pack.Guard) (m n : Memory) :=
  ∀ i, i < 4 → ∀ {v}, Read imageBank m (tag cursorDepth i) 8 v →
    ∃ w, Read imageBank n (tag cursorDepth i) 8 w ∧ (g.index ≤ i → w = v)

theorem updateView (old : View b m root) (tags : TagWrites (guard b) m n)
    (ptr : Read imageBank n (tag cursorDepth (guard b).index + 8) 8 (Slot.va root 0))
    (lo : Read imageBank n (DirectMap.Drop.base cursorDepth + 88) 8 (descriptorStart b))
    (hi : Read imageBank n (DirectMap.Drop.base cursorDepth + 96) 8 (descriptorEnd b))
    (lock : Read imageBank n (DirectMap.Drop.base cursorDepth + 105) 1 ((guard b).level.setWidth 8)) :
    View b n root := by
  obtain ⟨_,active,eq⟩ := tags _ (guard b).bound old.active
  rw [eq (Nat.le_refl _)] at active
  refine ⟨active,ptr,?_,?_,lo,hi,lock⟩
  · intro i lt
    obtain ⟨_,oldTag⟩ := old.lower i lt
    obtain ⟨_,newTag,_⟩ := tags i (Nat.lt_trans lt (guard b).bound) oldTag
    exact ⟨_,newTag⟩
  intro i gt top
  obtain ⟨_,newTag,same⟩ := tags i top (old.upper i gt top)
  rw [same (Nat.le_of_lt gt)] at newTag
  exact newTag

theorem slotCases (lt : i < 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega

theorem liveHeader (h : Entered img b s t z r a x word parent)
    (small : Cursor.wide b.limit = false) :
    Anchor b z.mem (node b r a parent) := by
  have held := h.supply.held
  rw [← liveLevel small] at held
  exact ⟨⟨held,h.supply.mapped⟩,DirectMap.Drop.View.ofObject h.object⟩

end M0.Runtime.Kspace.Table.Boot.DescriptorMap
