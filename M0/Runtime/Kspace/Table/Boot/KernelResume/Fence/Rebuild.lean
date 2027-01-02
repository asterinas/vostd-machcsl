import M0.Runtime.Kspace.Table.Boot.KernelResume.Fence.Leaves

/-! Reassemble a complete level-zero page after a hardware PTE update.
The proof handles the selected entry and both adjacent byte ranges, so
the next access can target a different page in the same table. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelStart
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear Linear.Fill DescriptorMap KernelResume

set_option maxHeartbeats 3100000
set_option maxRecDepth 65536

variable {b : BootConfig} {s u : State} {img : Image} {r : FreeRAM}
    {a word parent : PAddr} {x : BitVec 32}

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {real : BootImage} {rsw : Nat → BitVec 2}

theorem rebuild (base : PAddr) (data : Bytes) (j len : Nat) (bound : 8*j+8 ≤ len) (v : PAddr) :
    bytesPointsTo (GF := GF) (wordAt base j) 8 (.own 1) v ∗ restOfPage base data j len ⊢
      block base len (DirectMap.PTE.Write.updated data j v) := by
  have merge := (expose (GF := GF) base (DirectMap.PTE.Write.updated data j v) j len bound).2
  rw [DirectMap.PTE.Write.selected,ite_eq_left rfl] at merge
  unfold restOfPage at merge ⊢
  iintro ⟨Hword,Hl,Hr⟩
  iapply merge
  iframe Hword
  isplitl [Hl]
  · have before : ∀ i, i < 8*j → data i = DirectMap.PTE.Write.updated data j v i := by
      intro i hi
      unfold DirectMap.PTE.Write.updated Early.write
      rw [ite_eq_right (by omega)]
    iapply block_congr before $$ Hl
  have after : ∀ i, i < len-(8*j+8) →
      data (8*j+(8 + i)) = DirectMap.PTE.Write.updated data j v (8*j+(8 + i)) := by
    intro i _
    unfold DirectMap.PTE.Write.updated Early.write
    rw [ite_eq_right (by omega)]
  iapply block_congr (xs := fun k => data (8*j+(8+k)))
    (ys := fun k => DirectMap.PTE.Write.updated data j v (8*j+(8+k))) after $$ Hr

def leafPage (b : BootConfig) (r : FreeRAM) (a : PAddr) (d : BitVec 1) (writes : Bool) : IProp GF := iprop%
  ∃ f, ⌜Leaves d f writes⌝ ∗ block (tableFrame b r a 0) 4096 f

variable {writes : Bool} {d ad δ : BitVec 1} {f : Bytes} {v : ImageVPN}

theorem Frames.rebuildLeaf (frames : Frames b r a) (ok : Leaves d f writes)
    (inside : underImage v) (old : ad = d ∨ ad = 1) (allowed : dirtyAllowed writes d δ) :
    bytesPointsTo (GF := GF) ((permanent b r a).addr v 0) 8 (.own 1)
      (BootFetch.word (imagePage v) ad δ) ∗
    restOfPage (tableFrame b r a 0) f (vpnIdx v 0).toNat ⊢ leafPage b r a d writes := by
  rw [frames.address 0 (by decide)]
  have bound := (vpnIdx v 0).isLt
  unfold leafPage
  iintro H
  iexists DirectMap.PTE.Write.updated f (vpnIdx v 0).toNat (BootFetch.word (imagePage v) ad δ)
  isplitr [H]
  · ipureintro
    exact ok.set inside old allowed
  iapply rebuild _ _ _ 4096 (by omega) _ $$ H

theorem common (path : OwnedPath) (inside : underImage v) :
    path.ptrs (GF := GF) v 3 = path.ptrs Fence.vpn 3 := by
  simp only [OwnedPath.ptrs,OwnedPath.addr,
    ← inside.1 3 (by decide) (by decide),← inside.1 2 (by decide) (by decide),
    ← inside.1 1 (by decide) (by decide)]

end M0.Runtime.Kspace.Table.Boot.KernelStart
