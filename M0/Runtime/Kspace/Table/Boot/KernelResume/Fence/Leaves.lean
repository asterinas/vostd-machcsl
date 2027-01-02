import M0.Runtime.Kspace.Table.Boot.KernelResume.Fence.Complete
import MachCSL.Supervisor.BootFetch.Resident
import M0.Runtime.Format.KernelFields.Image

/-! All 144 installed kernel leaves map successive image pages. Hardware
reads set A independently on each leaf and preserve D. Stores can also
set D. Other bits never change. Unused slots remain zero. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelStart
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear Linear.Fill DescriptorMap KernelResume

set_option maxHeartbeats 3100000
set_option maxRecDepth 65536

variable {b : BootConfig} {s u : State} {img : Image} {r : FreeRAM}
    {a word parent : PAddr} {x : BitVec 32}

abbrev ImageVPN := BitVec PagingMode.sv48.vpnBits

def imagePage (v : ImageVPN) := pagePpn 1 KA.basePPN v

def underImage (v : ImageVPN) : Prop :=
  sameLeafIndices 1 3 Fence.vpn v ∧ (vpnIdx v 0).toNat < 144

def imageMapping (v : ImageVPN) (p : BitVec 44) : Prop :=
  underImage v ∧ p = imagePage v

def dirtyAllowed (writes : Bool) (initial d : BitVec 1) : Prop :=
  d = initial ∨ writes = true ∧ d = 1

def imageResident (path : OwnedPath) (d : BitVec 1) (writes : Bool) :=
  BootFetch.Resident .sv48 path (dirtyAllowed writes d) imageMapping

def Leaves (d : BitVec 1) (f : Bytes) (writes := false) : Prop :=
  ∀ v : ImageVPN, let j := (vpnIdx v 0).toNat
    if j < 144 then ∃ ad δ, (ad = d ∨ ad = 1) ∧ dirtyAllowed writes d δ ∧
      Enter.selected f j = BootFetch.word (imagePage v) ad δ
    else Enter.selected f j = 0

theorem imageEncoded (inv : Cached.Inventory) (word : PAddr) (v : ImageVPN) :
    Encode.pageBits ((KernelMap.batch inv word).target (vpnIdx v 0).toNat) =
      mkPte (imagePage v) 0 := by
  change Encode.pageBits (KA.linked.physBase +
    BitVec.ofNat 64 ((vpnIdx v 0).toNat * 4096)) = _
  rw [BitVec.ofNat_mul,BitVec.ofNat_toNat]
  rw [show KA.linked.physBase = 0x80200000 by decide +kernel,
    imagePage,show KA.basePPN = 0x80200 by decide +kernel]
  unfold Encode.pageBits Encode.addressMask mkPte pagePpn vpnIdx
  change (((0x80200000 + ((v.extractLsb' 0 9).setWidth 64 * 4096)) >>> 2 : PAddr) &&&
    (0xffffffffffc00000 >>> 12)) =
    (0#10 ++ (BitVec.setWidth 44 (BitVec.extractLsb' 9 35 0x80200#44 ++
      BitVec.extractLsb' 0 9 v)) ++ 0#2 ++ 0#8)
  generalize v.extractLsb' 0 9 = i
  revert i
  decide +kernel

theorem Leaves.initial (inv : Cached.Inventory) (word : PAddr) :
    Leaves (Tree.ad word) (contents inv word) := by
  intro v
  dsimp only
  split
  next inside => exact ⟨_,_,.inl rfl,.inl rfl,imageWord _ _ _ _ inside (imageEncoded inv word v)⟩
  next outside => rw [entryValue,ite_eq_right outside]

variable {writes : Bool} {d ad δ : BitVec 1} {f : Bytes} {v : ImageVPN}

theorem Leaves.lookup (ok : Leaves d f writes) (inside : underImage v) :
    ∃ ad δ, (ad = d ∨ ad = 1) ∧ dirtyAllowed writes d δ ∧
      Enter.selected f (vpnIdx v 0).toNat = BootFetch.word (imagePage v) ad δ := by
  simpa only [ite_eq_left inside.2] using ok v

theorem Leaves.set (ok : Leaves d f writes) (inside : underImage v) (old : ad = d ∨ ad = 1)
    (allowed : dirtyAllowed writes d δ) :
    Leaves d (DirectMap.PTE.Write.updated f (vpnIdx v 0).toNat
      (BootFetch.word (imagePage v) ad δ)) writes := by
  intro q
  dsimp only
  rw [DirectMap.PTE.Write.selected]
  by_cases same : (vpnIdx q 0).toNat = (vpnIdx v 0).toNat
  · have page : imagePage q = imagePage v := by
      have eq := BitVec.eq_of_toNat_eq same
      change q.extractLsb' 0 9 = v.extractLsb' 0 9 at eq
      simp only [imagePage,pagePpn,show 9*1 = 9 from rfl,eq]
    rw [ite_eq_left same,same,ite_eq_left inside.2,page]
    exact ⟨ad,δ,old,allowed,rfl⟩
  rw [ite_eq_right same]
  exact ok q

theorem Leaves.allow (ok : Leaves d f) : Leaves d f true := by
  intro v
  specialize ok v
  dsimp only at ok ⊢
  split
  next hit =>
    rw [ite_eq_left hit] at ok
    obtain ⟨a,δ,old,valid,eq⟩ := ok
    exact ⟨a,δ,old,.inl (valid.resolve_right (by simp)),eq⟩
  next miss =>
    rw [ite_eq_right miss] at ok
    exact ok

theorem imageResident.allow {p : OwnedPath} {t : Tlb} (ok : imageResident p d false t) :
    imageResident p d true t := by
  intro i e get stage
  obtain ⟨v,q,δ,known,prior,eq⟩ := ok i e get stage
  exact ⟨v,q,δ,known,.inl (prior.resolve_right (by simp)),eq⟩

theorem imageAddress (va : PAddr)
    (range : KernelFields.containsVA va) :
    PagingMode.sv48.canonical va ∧ underImage (PagingMode.sv48.vpnOf va) ∧
      paOf (imagePage (PagingMode.sv48.vpnOf va)) va = phys va := by
  rw [KernelFields.containsVA,show KernelFields.length.toNat = 144*4096 by decide +kernel,
    show KA.kernelBase.toNat = 0xffffffff80200000 by decide +kernel] at range
  obtain ⟨can,path,addr⟩ := Mapped.geometry va (by omega) (by omega)
  have back := (Mapped.geometry Activate.fencePC (by decide +kernel) (by decide +kernel)).2.1
  refine ⟨can,⟨fun i lo hi => (back i lo hi).symm.trans (path i lo hi),?_⟩,addr⟩
  simp [vpnIdx,PagingMode.vpnOf,show PagingMode.sv48.vpnBits = 36 from rfl,
    Nat.shiftRight_eq_div_pow]
  omega

end M0.Runtime.Kspace.Table.Boot.KernelStart
