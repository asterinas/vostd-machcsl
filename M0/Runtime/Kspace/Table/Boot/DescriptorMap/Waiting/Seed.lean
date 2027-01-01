import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Waiting.Spec

/-! The descriptor cursor uses root slot 448. Recover the disjoint
kernel child and the stack word before locking that slot. -/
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

theorem Probed.kernelSlot (h : Probed img b s t r a x word)
    (small : Cursor.wide b.limit = false) :
    ∃ q, KernelSlot (result b r a).cache q ∧ t.regs.get 9 ≠ q ∧ q ≠ a+4096 ∧
      Cursor.Find.Lookup b.ram a q (result b r a).page 511 := by
  obtain ⟨z,before,check⟩ := h.trace
  obtain ⟨v,parent,first,index,_,_,rfl⟩ := before.trace
  obtain ⟨page,head,mapped⟩ := first.rootPage small
  have selected : parent = page.child 192 := Option.some.inj (index.symm.trans (page.lookup 192))
  refine ⟨page.child 255,page.lookup 255,?_,?_,Cursor.Find.Lookup.atSlot page mapped 255⟩
  · rw [check.kept 9 (by decide)]
    change parent ≠ _
    rw [selected]
    exact fun eq => (by decide : (192 : Fin 256) ≠ 255) (page.unique eq)
  rw [← head]
  exact fun eq => (by decide : (255 : Fin 256) ≠ 0) (page.unique eq)

theorem Probed.waiting (h : Probed img b s t r a x word)
    (p : Plan b) (cov : Descriptor.covered b) (small : Cursor.wide b.limit = false) :
    Waiting b t.mem a (t.regs.get 9) (reserve b r a) := by
  obtain ⟨q,pos,diff,ne,_⟩ := h.kernelSlot small
  obtain ⟨_,before,check⟩ := h.trace
  obtain ⟨v,parent,first,_,_,_,rfl⟩ := before.trace
  have member := List.mem_reverse.mp (List.mem_of_getElem? pos)
  obtain ⟨away,idle⟩ := first.siblings p cov small q member ne
  obtain ⟨_,done,entered⟩ := first.trace
  rw [check.mem]
  exact ⟨entered.writes.keep (done.request p small).frame (by decide +kernel),
    q,pos.spend _,diff,(fun hit => away (reserveSubset hit)),idle⟩


end M0.Runtime.Kspace.Table.Boot.DescriptorMap
