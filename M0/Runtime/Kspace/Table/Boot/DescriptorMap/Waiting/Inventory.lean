import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Waiting.Seed
import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Chain.Run

/-! Track the root child and remaining cache across each allocation.
The page occupying slot 511 is independent of the number of descents. -/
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

def leftover (b : BootConfig) (r : FreeRAM) (a : PAddr) :=
  if Chain.eligible b then (Chain.history b r a).inv else balance b r a

def kernelPage (b : BootConfig) (r : FreeRAM) (a : PAddr) :=
  (result b r a).children[255]?.getD 0

theorem KernelSlot.placed {hist : Chain.History} (slot : KernelSlot hist.inv q)
    (n : Nat) (c : Chain.Chunk) : KernelSlot (Chain.placed n c hist).inv q := by
  induction n generalizing c hist with
  | zero => exact slot
  | succ n ih =>
    rw [Chain.placed]
    split
    · exact ih (hist := hist.push c.advance) (slot.spend 1) _
    exact slot

theorem KernelSlot.left (pos : KernelSlot (result b r a).cache q) :
    KernelSlot (leftover b r a) q := by
  have seed : KernelSlot (reserve b r a) q := pos.spend _
  have start : KernelSlot (inventory b r a) q := by
    rw [inventory]
    split
    · exact seed.spend _
    exact seed
  rw [leftover]
  split
  · exact KernelSlot.placed (hist := Chain.seed b r a) (start.spend 1) _ _
  unfold balance
  dsimp only
  split
  · exact start
  split
  · exact (start.spend 1).spend 1
  exact start.spend 1

theorem KernelSlot.address (slot : KernelSlot (result b r a).cache q) : kernelPage b r a = q := by
  change (result b r a).children[255]? = some q at slot
  rw [kernelPage,slot]
  rfl

structure Linked (b : BootConfig) (r : FreeRAM) (a parent : PAddr) : Prop where
  root : a.toNat % 4096 = 0
  lookup : Cursor.Find.Lookup b.ram a (kernelPage b r a) (result b r a).page 511
  inRest : kernelPage b r a ∈ (otherChildren b r a).erase parent
  slot : KernelSlot (leftover b r a) (kernelPage b r a)

theorem Mapping.linked (h : Mapping img b s t r a x word parent)
    (small : Cursor.wide b.limit = false) : Linked b r a parent := by
  obtain ⟨u,before,rfl⟩ := h.probe
  obtain ⟨q,slot,ne,apart,lookup⟩ := before.kernelSlot small
  obtain ⟨_,selected,_⟩ := before.trace
  obtain ⟨_,_,init,_⟩ := selected.trace
  obtain ⟨_,done,_⟩ := init.trace
  refine ⟨done.rootAligned small,?_,?_,?_⟩
  · rw [slot.address]; exact lookup
  · rw [slot.address]
    exact (List.mem_erase_of_ne (Ne.symm ne)).mpr ((List.mem_erase_of_ne apart).mpr
      (List.mem_reverse.mp (List.mem_of_getElem? slot)))
  rw [slot.address]; exact slot.left


end M0.Runtime.Kspace.Table.Boot.DescriptorMap
