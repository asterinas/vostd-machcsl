import M0.Runtime.Kspace.Table.Boot.KernelStart.Path
import M0.Runtime.Kspace.Table.Boot.Linear.Fill.ReleaseRange
import M0.Runtime.Kspace.Table.Boot.Linear.TailLookup

/-! Decode the three pointer pages of the new kernel image mapping. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelStart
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
open DescriptorMap
open Cursor.Dfs.Start (Depth)
variable {parent : PAddr} {l : Depth} {page : Page}


private theorem installedLookup (i : Nat) (mapped : Memset.Region b.ram a 4096)
    (frame : Slot.Frame b child) (small : Cursor.wide b.limit = false) :
    Cursor.Find.Lookup b.ram a child (Allocate.installed i child) i := by
  have eq : Table.Enter.selected (Allocate.installed i child) i = Encode.encoded child 0 := by
    rw [Allocate.installed,AllocEntry.Install.updated,← PTE.Write.updated,PTE.Write.selected,ite_eq_left rfl]
  obtain ⟨valid,ptr⟩ := Encode.pointerFlags eq
  exact ⟨mapped,valid,ptr,by rw [eq]; exact (fitsFrame frame small).decode⟩

theorem Reached.constructed (h : Reached img b s z r a x word parent) (yes : prepared b = true) :
    ∃ t v, Ready img b s t r a x word parent ∧ KernelMap.Built img b t v a (kernelPage b r a) word
      (result b r a).page (leftover b r a) := by
  obtain ⟨_,_,_,invoked,_⟩ := h.done yes
  have tr := invoked.trace
  rw [ite_eq_left yes] at tr
  obtain ⟨v,checked,_⟩ := tr
  obtain ⟨last,enough⟩ := Bool.and_eq_true_iff.mp yes
  obtain ⟨t,ready,built⟩ := checked.constructed (of_decide_eq_true last) enough
  exact ⟨t,v,ready,built⟩

theorem Reached.rootFrame (h : Reached img b s z r a x word parent) (yes : prepared b = true) :
    Slot.Frame b a := by
  obtain ⟨_,_,ready,_⟩ := h.constructed yes
  exact ready.layout.rootFrame

theorem Reached.pointers (h : Reached img b s z r a x word parent) (yes : prepared b = true)
    (small : Cursor.wide b.limit = false) :
    let inv := leftover b r a
    Cursor.Find.Lookup b.ram a (kernelPage b r a) (result b r a).page 511 ∧
      Cursor.Find.Lookup b.ram (kernelPage b r a) (Attach.fresh inv) (KernelMap.parentPage inv) 510 ∧
      Cursor.Find.Lookup b.ram (Attach.fresh inv) (KernelMap.leaf inv) (KernelMap.middlePage inv) 1 := by
  obtain ⟨_,_,ready,built⟩ := h.constructed yes
  have enough := (Bool.and_eq_true_iff.mp yes).2
  obtain ⟨_,locked,_⟩ := built.trace
  obtain ⟨_,_,_,one,two⟩ := locked.trace
  have mapped := (Attach.freshAt ready.budget.usable (Nat.le_trans (by decide) (ready.credit.mp enough))).1.2.1
  exact ⟨ready.layout.lookup,installedLookup 510 ready.idle.mapped one.held.frame small,
    installedLookup 1 mapped two.held.frame small⟩

open LeanRV64D.Functions (PPN_of_PTE)

def Resolves (b : BootConfig) (r : FreeRAM) (a word va : PAddr) : Prop :=
  let inv := leftover b r a
  let pte := entryAt (contents inv word) va 0
  PagingMode.sv48.canonical va ∧
    TailPointer (entryAt (result b r a).page va 3) (kernelPage b r a) ∧
    TailPointer (entryAt (KernelMap.parentPage inv) va 2) (Attach.fresh inv) ∧
    TailPointer (entryAt (KernelMap.middlePage inv) va 1) (KernelMap.leaf inv) ∧
    pageAligned 0 (PPN_of_PTE pte) ∧
    paOf (pagePpn 0 (PPN_of_PTE pte) (PagingMode.sv48.vpnOf va)) va = M0.Mapped.phys va ∧
    pte &&& 1023 = if PageEntry.enabled (Borrow.Leaf.byte word) then 0xef else 0x2f

/-- For every byte of the executable interval, the new 4 KiB mapping agrees with
the physical address used by the bootstrap mapping. No SATP switch is assumed. -/
theorem Reached.resolve (h : Reached img b s z r a x word parent) (yes : prepared b = true)
    (small : Cursor.wide b.limit = false) {va : PAddr}
    (lo : KA.kernelBase.toNat ≤ va.toNat) (hi : va.toNat < KernelMap.stop.toNat) :
    Resolves b r a word va := by
  change 0xffffffff80200000 ≤ va.toNat at lo
  change va.toNat < 0xffffffff80290000 at hi
  obtain ⟨canon,idx,_⟩ := M0.Mapped.geometry va lo (by omega)
  obtain ⟨root,second,third⟩ := h.pointers yes small
  let inv := leftover b r a
  let q := KernelMap.batch inv word
  have size : q.steps = 144 := (KernelMap.batchSize inv word).2.1
  have bound : va.toNat < q.va.toNat + q.steps * 4096 := by
    rw [size]
    exact hi
  obtain ⟨aligned,translated,flags⟩ :=
    (KernelMap.batchValid inv word).resolveBase rfl (Nat.le_refl _) lo bound
  unfold Resolves
  dsimp only
  refine ⟨canon,?_,?_,?_,aligned,?_,flags⟩
  · rw [entryAt,← idx 3 (by decide) (by decide)]
    exact ⟨root.valid,root.nonleaf,root.decoded⟩
  · rw [entryAt,← idx 2 (by decide) (by decide)]
    exact ⟨second.valid,second.nonleaf,second.decoded⟩
  · rw [entryAt,← idx 1 (by decide) (by decide)]
    exact ⟨third.valid,third.nonleaf,third.decoded⟩
  apply BitVec.eq_of_toNat_eq
  refine translated.trans ?_
  rw [M0.Mapped.phys,BitVec.toNat_sub]
  change 0x80200000 + (va.toNat - 0xffffffff80200000) =
    (2^64 - 0xffffffff00000000 + va.toNat) % 2^64
  omega

end M0.Runtime.Kspace.Table.Boot.KernelStart
