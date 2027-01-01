import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Chain.Run

/-! Partition the installed descriptor interval by its actual level-one VPN. A table can start and stop at arbitrary base-page slots. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap.Chain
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


variable {hist : History} {c : Chunk} {va : PAddr}

def levelOne (va : PAddr) := (vpnIdx (PagingMode.sv48.vpnOf va) 1).toNat

theorem Chunk.Valid.levelOneAt (ok : Chunk.Valid b c) (lo : c.va.toNat ≤ va.toNat)
    (hi : va.toNat < c.advance.va.toNat) : levelOne va = c.index := by
  have endAt := ok.addrs.2.1
  have room : c.va.toNat / 4096 % 512 + c.count ≤ 512 :=
    (Install.Series.extent (l := .base) (va := c.va) (n := c.bytes) (Nat.le_refl _)).2
  have align : c.va.toNat % 4096 = 0 := ok.span.range.target
  change _ = c.va.toNat / 2097152 % 512
  simp only [levelOne,vpnIdx,PagingMode.vpnOf,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,
    show PagingMode.sv48.vpnBits = 36 by rfl]
  omega

structure Contains (b : BootConfig) (va : PAddr) (c : Chunk) : Prop where
  valid : Chunk.Valid b c
  start : c.va.toNat ≤ va.toNat
  stop : va.toNat < c.advance.va.toNat
  shift : c.pa.toNat + (va.toNat - c.va.toNat) =
    (base b).toNat + (va.toNat - (descriptorStart b).toNat)

structure Partition (b : BootConfig) (c : Chunk) (hist : History) : Prop where
  first : (Chunk.first b).index ≤ c.index
  bound : ∀ q part, (q,part) ∈ hist.leaves → part.index ≤ c.index
  covered : ∀ va : PAddr, (descriptorStart b).toNat ≤ va.toNat → va.toNat < c.advance.va.toNat →
    (Chunk.first b).index ≤ levelOne va ∧ levelOne va ≤ c.index ∧
      ∀ q part, (q,part) ∈ hist.leaves → part.index = levelOne va → Contains b va part

theorem Partition.initial (ok : Chunk.Valid b (Chunk.first b)) (r : FreeRAM) (a : PAddr) :
    Partition b (Chunk.first b) (seed b r a) := by
  constructor
  · exact Nat.le_refl _
  · intro q part mem
    simp only [seed,History.push,History.start,List.mem_singleton,Prod.mk.injEq] at mem
    rw [mem.2]
  intro va lo hi
  rw [ok.levelOneAt lo hi]
  refine ⟨Nat.le_refl _,Nat.le_refl _,?_⟩
  intro q part mem _
  simp only [seed,History.push,History.start,List.mem_singleton,Prod.mk.injEq] at mem
  rw [mem.2]
  exact ⟨ok,lo,hi,rfl⟩

theorem Partition.more (h : Partition b c hist) (e : Exact b c hist) (ok : Chunk.Valid b c)
    (validNext : Chunk.Valid b c.advance) :
    Partition b c.advance (hist.push c.advance) := by
  have step := (ok.climb validNext.positive).1
  have lower := h.first
  constructor
  · omega
  · intro q part mem
    simp only [History.push,List.mem_cons,Prod.mk.injEq] at mem
    rcases mem with ⟨_,rfl⟩ | mem
    · exact Nat.le_refl _
    exact Nat.le_trans (h.bound q part mem) (by omega)
  intro va lo hi
  by_cases early : va.toNat < c.advance.va.toNat
  · obtain ⟨first,last,checked⟩ := h.covered va lo early
    refine ⟨first,by omega,?_⟩
    intro q part mem idx
    simp only [History.push,List.mem_cons,Prod.mk.injEq] at mem
    rcases mem with ⟨_,rfl⟩ | mem
    · omega
    exact checked q part mem idx
  have beginAt := Nat.le_of_not_gt early
  rw [validNext.levelOneAt beginAt hi]
  refine ⟨by omega,Nat.le_refl _,?_⟩
  intro q part mem idx
  simp only [History.push,List.mem_cons,Prod.mk.injEq] at mem
  rcases mem with ⟨_,rfl⟩ | mem
  · have phys := e.physical
    have virt := e.virtual
    exact ⟨validNext,beginAt,hi,by omega⟩
  have old := h.bound q part mem
  omega

theorem Partition.full (h : Partition b c hist) (e : Exact b c hist) (ok : Chunk.Valid b c) (n : Nat) :
    Partition b (last n c) (placed n c hist) := by
  induction n generalizing c hist with
  | zero => exact h
  | succ n ih =>
    rw [last,placed]
    split
    next go =>
      have validNext := ok.next go
      exact ih (h.more e ok validNext) (e.more validNext) validNext
    exact h

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Chain
