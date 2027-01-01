import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Chain.Partition
import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Chain.Link
import M0.Runtime.Kspace.Table.Boot.Install.Series.Lookup
import M0.Runtime.Kspace.Table.Boot.Linear.TailLookup
import M0.Runtime.Kspace.Table.Boot.Linear.Fill.ReleaseRange

/-! Follow the live descriptor guard and its base-page leaf for every byte of the installed prefix. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap.Chain
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear Linear.Fill
open Report (Word)

set_option maxHeartbeats 180000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u v w z : State} {a word child : PAddr}
    {img : Image} {r : FreeRAM} {x y : BitVec 32} {real : BootImage} {i d : Nat}

open Cursor.New
variable {g : Pack.Guard} {inv : Cached.Inventory}

open DirectMap
open Cursor.Dfs.Start (Depth)
variable {parent : PAddr} {l : Depth} {page : Page}


open LeanRV64D.Functions (PPN_of_PTE)
variable {hist : History} {c : Chunk} {va : PAddr}

def Resolves (b : BootConfig) (hist : History) (word va : PAddr) : Prop :=
  ∃ q part, (q,part) ∈ hist.leaves ∧
    TailPointer (entryAt hist.table va 1) q ∧
    let pte := entryAt (part.table word) va 0
    pageAligned 0 (PPN_of_PTE pte) ∧
    (paOf (pagePpn 0 (PPN_of_PTE pte) (PagingMode.sv48.vpnOf va)) va).toNat =
      (base b).toNat + (va.toNat - (descriptorStart b).toNat) ∧
    pte &&& 1023 = if PageEntry.enabled (Borrow.Leaf.byte word) then 0xe7 else 0x27

theorem Partition.lookup (h : Partition b c hist) (pages : hist.Prefix b s.mem (c.index+1))
    (small : Cursor.wide b.limit = false) (lo : (descriptorStart b).toNat ≤ va.toNat)
    (hi : va.toNat < c.advance.va.toNat) : Resolves b hist word va := by
  obtain ⟨first,last,whereAt⟩ := h.covered va lo hi
  obtain ⟨q,part,mem,idx,eq,held,_⟩ := pages.written _ first (Nat.lt_succ_of_le last)
  obtain ⟨valid,start,stop,shift⟩ := whereAt q part mem idx
  rw [valid.addrs.2.1] at stop
  have tbl : part.table word = (part.request q word).table part.count := by
    unfold Chunk.table Install.Series.Request.table
    rfl
  have resolve := (valid.request (child := q) (word := word)).resolveBase (va := va) rfl (j := part.count)
    (Nat.le_refl _) start stop
  obtain ⟨align,pa,flags⟩ := resolve
  have ptr : TailPointer (Table.Enter.selected hist.table (levelOne va)) q :=
    TailPointer.ofEncoded eq (by rw [eq]; exact (fitsFrame held.frame small).decode)
  refine ⟨q,part,mem,ptr,?_⟩
  dsimp only
  rw [tbl]
  exact ⟨align,pa.trans shift,flags⟩

theorem Finished.lookup (h : Finished img b z r a word parent) (e : Eligible b)
    (p : Plan b) (small : Cursor.wide b.limit = false) (region : Backed b)
    (lo : (descriptorStart b).toNat ≤ va.toNat)
    (hi : va.toNat < (descriptorStart b).toNat + (history b r a).bytes) :
    Resolves b (history b r a) word va := by
  obtain ⟨v,loop,_⟩ := h.trace
  have start := e.valid p small region
  have partition : Partition b (final b) (history b r a) :=
    (Partition.initial start r a).full (Exact.initial start r a) start (fuel b)
  rw [← (e.geometry p small region r a).virtual] at hi
  exact partition.lookup (s := v) loop.pages small lo hi

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Chain
