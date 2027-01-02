import M0.Runtime.Kspace.Table.Boot.KernelResume.Fence.Geometry

/-! Expose just the four words consumed by the walker. The rest of
each page stays available, as do the inactive boot tree and free pool. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelStart
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear Linear.Fill DescriptorMap KernelResume

set_option maxHeartbeats 3100000
set_option maxRecDepth 65536

variable {b : BootConfig} {s u : State} {img : Image} {r : FreeRAM}
    {a word parent : PAddr} {x : BitVec 32}

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def restOfPage (base : PAddr) (data : Bytes) (j : Nat) (len := 4096) : IProp GF := iprop%
  block base (8*j) data ∗
  block (wordAt base j + 8) (len-(8*j+8)) (fun k => data (8*j+(8+k)))

theorem expose (base : PAddr) (data : Bytes) (j len : Nat) (bound : 8*j+8 ≤ len) :
    block (GF := GF) base len data ⊣⊢
      bytesPointsTo (wordAt base j) 8 (.own 1) (Enter.selected data j) ∗ restOfPage base data j len := by
  let n := len-(8*j+8)
  have size : len = 8*j+(8+n) := by unfold n; omega
  have cell : bytesPointsTo (GF := GF) (wordAt base j) 8 (.own 1) (Enter.selected data j) ⊣⊢
      block (wordAt base j) 8 (fun k => data (8*j+k)) := by
    change block (wordAt base j) 8 (nthByte (read data (8*j) 8)) ⊣⊢ _
    exact ⟨block_congr (nth_read data (8*j) 8),
      block_congr (fun k hk => (nth_read data (8*j) 8 k hk).symm)⟩
  unfold restOfPage wordAt at *
  constructor
  · iintro H
    have split := (block_split (GF := GF) base (8*j) (8+n) data).1
    rw [← size] at split
    icases split $$ H with ⟨Hl,Hr⟩
    icases (block_split (base + BitVec.ofNat 64 (8*j)) 8 n (fun k => data (8*j+k))).1 $$ Hr
      with ⟨Hpte,Hr⟩
    isplitl [Hpte]
    · iapply cell.2 $$ Hpte
    iframe Hl Hr
  iintro ⟨Hpte,Hl,Hr⟩
  ihave Hword := cell.1 $$ Hpte
  have final := (block_split (GF := GF) base (8*j) (8+n) data).2
  rw [← size] at final
  iapply final
  iframe Hl
  iapply (block_split (base + BitVec.ofNat 64 (8*j)) 8 n (fun k => data (8*j+k))).2
  iframe Hword Hr

def rest (b : BootConfig) (r : FreeRAM) (a word : PAddr) (i : Nat) : IProp GF :=
  restOfPage (tableFrame b r a i) (tableData b r a word i) (vpnIdx Fence.vpn i).toNat

theorem Frames.openWord (h : Frames b r a) (word : PAddr) (i : Nat) (hi : i ≤ 3) :
    block (GF := GF) (tableFrame b r a i) 4096 (tableData b r a word i) ⊢
    bytesPointsTo ((permanent b r a).addr Fence.vpn i) 8 (.own 1)
      (Enter.selected (tableData b r a word i) (vpnIdx Fence.vpn i).toNat) ∗ rest b r a word i := by
  rw [h.address i hi]
  have bound := (vpnIdx Fence.vpn i).isLt
  exact (expose _ _ _ 4096 (by omega)).1

def inactive (b : BootConfig) (rsw : Nat → BitVec 2) : IProp GF := iprop%
  (∃ m content, ⌜Tree.Live b m content⌝ ∗ Tree.own m) ∗
    (highWithRSW rsw).words ∗ linearMapping.words

def remainder (b : BootConfig) (real : BootImage) (r : FreeRAM) (a word parent : PAddr)
    (rsw : Nat → BitVec 2) : IProp GF := iprop%
  inactive b rsw ∗ rest b r a word 3 ∗ rest b r a word 2 ∗ rest b r a word 1 ∗
  rest b r a word 0 ∗ real.pool (KernelMap.remaining (leftover b r a)).pool.free ∗
  retained b r a word parent

def afterFence (b : BootConfig) (real : BootImage) (r : FreeRAM) (a word parent : PAddr)
    (cpu : CPU) (rsw : Nat → BitVec 2) : IProp GF := iprop%
  Fence.cleared cpu (permanent b r a) (Tree.ad word) (Tree.ad word) ∗
  remainder b real r a word parent rsw

end M0.Runtime.Kspace.Table.Boot.KernelStart
