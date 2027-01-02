import M0.Runtime.Kspace.Table.Boot.KernelStart.Walk
import M0.Runtime.Metadata.Borrow.Slot.Interval
import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Chain.Lookup

/-! Project descriptor translations from every kernel cursor endpoint, including a nonempty request still waiting for more tables. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelStart
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear Linear.Fill
open Report (Word)

set_option maxHeartbeats 400000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u v w z : State} {a word child : PAddr}
    {img : Image} {r : FreeRAM} {x y : BitVec 32} {real : BootImage} {i d : Nat}

open Cursor.New
variable {g : Pack.Guard} {inv : Cached.Inventory}

open DirectMap
open DescriptorMap
open Cursor.Dfs.Start (Depth)
variable {parent : PAddr} {l : Depth} {page : Page}


open LeanRV64D.Functions (PPN_of_PTE)

theorem Reached.descriptorResult (h : Reached img b s z r a x word parent) :
    ∃ v, DescriptorMap.Result img b s v r a x word parent := by
  have before : ∃ t, Checked img b s t r a x word parent := by
    by_cases yes : prepared b = true
    · obtain ⟨_,_,_,invoked,_⟩ := h.done yes
      have tr := invoked.trace
      rw [ite_eq_left yes] at tr
      obtain ⟨t,checked,_⟩ := tr
      exact ⟨t,checked⟩
    have tr := h.trace
    rw [ite_eq_right yes] at tr
    exact ⟨z,tr⟩
  obtain ⟨t,checked⟩ := before
  have tr := checked.trace
  have regions : ∃ v, DescriptorMap.Regions.Checked img b s v r a x word parent := by
    split at tr
    · obtain ⟨v,ready,_⟩ := tr
      exact ⟨v,ready.first⟩
    exact ⟨t,tr⟩
  obtain ⟨_,ready⟩ := regions
  obtain ⟨v,result,_⟩ := ready.trace
  exact ⟨v,result⟩

def DescriptorLookup (b : BootConfig) (r : FreeRAM) (a word va : PAddr) : Prop :=
  if Chain.eligible b then Chain.Resolves b (Chain.history b r a) word va
  else
    let pte := entryAt (DescriptorMap.data b word) va 0
    pageAligned 0 (PPN_of_PTE pte) ∧
    (paOf (pagePpn 0 (PPN_of_PTE pte) (PagingMode.sv48.vpnOf va)) va).toNat =
      (base b).toNat + (va.toNat - (descriptorStart b).toNat) ∧
    pte &&& 1023 = if PageEntry.enabled (Borrow.Leaf.byte word) then 0xe7 else 0x27

theorem Reached.descriptorLookup (h : Reached img b s z r a x word parent)
    (p : Plan b) (small : Cursor.wide b.limit = false) (region : Backed b)
    (size : DescriptorMap.width b = .base) {va : PAddr} (lo : (descriptorStart b).toNat ≤ va.toNat)
    (hi : va.toNat < (descriptorStart b).toNat +
      ((Descriptor.amount b).toNat - (following b).bytes.toNat)) :
    DescriptorLookup b r a word va := by
  unfold DescriptorLookup
  by_cases go : Chain.eligible b = true
  · rw [ite_eq_left go]
    obtain ⟨_,out⟩ := h.descriptorResult
    obtain ⟨_,_,finished⟩ := out.trace
    rw [ite_eq_left go] at finished
    have eligible := Chain.Eligible.ofBool go
    apply finished.lookup eligible p small region lo
    have len := (eligible.geometry p small region r a).length
    rw [following,ite_eq_left go,Chain.remaining] at hi
    omega
  rw [ite_eq_right go]
  have len := (DescriptorMap.progress p small region).2.2.1
  rw [following,ite_eq_right go] at hi
  change va.toNat < (descriptorStart b).toNat + ((length b).toNat - (bytesLeft b).toNat) at hi
  rw [len.symm,Nat.add_sub_cancel_left,mappedBytes,size] at hi
  have valid := batchValid (r := r) (a := a) (word := word) (parent := parent) p small region
  have tbl : DescriptorMap.data b word = (batch b r a word parent).table (mappedLeaves b) := rfl
  dsimp only
  rw [tbl]
  exact valid.resolveBase (va := va) size (j := mappedLeaves b) (Nat.le_refl _) lo hi

/-- Translate a word of any tracked descriptor in the newly built base-page
mapping. This identifies the exact physical offset used by the boot mapping. -/
theorem Reached.descriptorCell (h : Reached img b s z r a x word parent)
    (yes : prepared b = true) (p : Plan b) (small : b.limit.toNat < 2^39) (region : Backed b)
    (size : DescriptorMap.width b = .base) (f : Slot.Frame b child) (hj : i < 8) :
    DescriptorLookup b r a word (Slot.va child i) ∧
    (base b).toNat + ((Slot.va child i).toNat - (descriptorStart b).toNat) =
      (Slot.pa b child i).toNat := by
  obtain ⟨lo,hi,addr⟩ := f.interval p small hj
  have last : (following b).bytes = 0 := of_decide_eq_true (Bool.and_eq_true_iff.mp yes).1
  refine ⟨h.descriptorLookup p (by simp [Cursor.wide,Nat.not_le.mpr small]) region size lo ?_,addr⟩
  rw [last,show (0 : PAddr).toNat = 0 from rfl,Nat.sub_zero]
  exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 8)) hi

end M0.Runtime.Kspace.Table.Boot.KernelStart
