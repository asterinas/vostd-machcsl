import M0.Runtime.Kspace.Table.Boot.Linear.Lookup
import M0.Runtime.Kspace.Table.Boot.Linear.TailWrite

/-! Decode the first smaller direct-map leaf. A 2 MiB leaf takes its
low nine PPN bits from the lookup VPN. A 4 KiB leaf needs one more
non-leaf pointer before the lookup reaches the installed entry. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open DirectMap
open LeanRV64D.Functions (PPN_of_PTE)

set_option maxRecDepth 65536
set_option maxHeartbeats 600000

variable {b : BootConfig} {s u t : State} {a word pa : PAddr} {img : Image} {r : FreeRAM}

/-- The mapper numbers levels starting at one, the Sv48 walk at zero. -/
def tailLevel (b : BootConfig) := (tailPage b).level.toNat - 1

structure TailPointer (pte child : PAddr) : Prop where
  valid : pte &&& 1 = 1
  nonleaf : pte &&& 14 = 0
  decoded : (pte <<< 2) &&& Borrow.Setup.ppnMask = child

def TailResolves (b : BootConfig) (r : FreeRAM) (a word pa : PAddr) : Prop :=
  let va := direct pa
  let vpn := PagingMode.sv48.vpnOf va
  let level := tailLevel b
  let pte := entryAt (tailTable b word) va level
  PagingMode.sv48.canonical va ∧ vpnIdx vpn 3 = 256 ∧
    TailPointer (entryAt (result b r a).page va 3) (a+4096) ∧
    (vpnIdx vpn 2).toNat = count b ∧
    TailPointer (entryAt (extended b r a word) va 2) (newPage b r a) ∧
    (vpnIdx vpn 1).toNat = 0 ∧
    (level = 0 → TailPointer (entryAt (nestedTable b r a) va 1) (nestedPage b r a) ∧
      (vpnIdx vpn 0).toNat = 0) ∧
    pageAligned level (PPN_of_PTE pte) ∧
    paOf (pagePpn level (PPN_of_PTE pte) vpn) va = pa ∧
    pte &&& 1023 = if PageEntry.enabled (Leaf.byte word) then 0xe7 else 0x27

private theorem tag {pte child : PAddr} (eq : pte = Encode.encoded child 0)
    (dec : (pte <<< 2) &&& Borrow.Setup.ppnMask = child) : TailPointer pte child := by
  have low (k : PAddr) (mask : Encode.addressMask &&& k = 0#64) : Encode.pageBits child &&& k = 0#64 := by
    rw [Encode.pageBits,BitVec.and_assoc,mask,BitVec.and_zero]
  refine ⟨?_,?_,dec⟩ <;>
    rw [eq,Encode.encoded,show Encode.flagBits 0 = 0#64 by decide +kernel,BitVec.zero_or,
      BitVec.add_eq_or_of_and_eq_zero _ _ (low 1 (by decide +kernel)),
      BitVec.and_or_distrib_right,low _ (by decide +kernel),BitVec.zero_or] <;> rfl

private theorem shape (b : BootConfig) :
    (tailLevel b = 1 ∧ (tailPage b).width = 2^21) ∨
    (tailLevel b = 0 ∧ (tailPage b).width = 2^12) := by
  unfold tailLevel tailPage
  split <;> decide +kernel

private theorem tailGeometry (small : Cursor.wide b.limit = false)
    (lo : count b * 2^30 ≤ pa.toNat) (hi : pa.toNat < count b * 2^30 + (tailPage b).width) :
    let va := direct pa
    let vpn := PagingMode.sv48.vpnOf va
    let base := BitVec.extractLsb' 12 44 (offset (count b))
    PagingMode.sv48.canonical va ∧ vpnIdx vpn 3 = 256 ∧
      (vpnIdx vpn 2).toNat = count b ∧ (vpnIdx vpn 1).toNat = 0 ∧
      (vpnIdx vpn (tailLevel b)).toNat = 0 ∧
      pageAligned (tailLevel b) base ∧ paOf (pagePpn (tailLevel b) base vpn) va = pa := by
  have bound := count_lt small
  have upper : pa.toNat < count b * 2^30 + 2^21 := by
    rcases shape b with ⟨_,size⟩|⟨_,size⟩ <;> omega
  have low : pa.toNat < 2^39 := by omega
  have addr := direct_at low
  obtain ⟨canon,top,idx⟩ := vpnAt low
  have vpn := vpnNat low
  have base : (BitVec.extractLsb' 12 44 (offset (count b))).toNat = count b * 2^18 := by
    rw [BitVec.extractLsb'_toNat,offset_nat (Nat.le_refl _),Nat.shiftRight_eq_div_pow]
    omega
  dsimp only
  refine ⟨canon,top,idx.trans (by omega),?_,?_,?_,?_⟩
  · rw [vpnIdx,BitVec.extractLsb'_toNat,vpn,Nat.shiftRight_eq_div_pow]
    omega
  · rw [vpnIdx,BitVec.extractLsb'_toNat,vpn,Nat.shiftRight_eq_div_pow]
    rcases shape b with ⟨level,size⟩|⟨level,size⟩ <;> rw [level] <;> omega
  · unfold pageAligned
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat,base,Nat.shiftRight_zero]
    change count b * 2^18 % 2^(9 * tailLevel b) = 0
    rcases shape b with ⟨level,_⟩|⟨level,_⟩ <;> rw [level] <;> omega
  apply BitVec.eq_of_toNat_eq
  unfold paOf pagePpn
  rw [BitVec.toNat_setWidth,BitVec.toNat_append_eq_mul_add,BitVec.toNat_setWidth,
    BitVec.toNat_append_eq_mul_add,BitVec.extractLsb'_toNat,base]
  simp only [BitVec.extractLsb'_toNat,vpn,addr,Nat.shiftRight_eq_div_pow,Nat.pow_zero,Nat.div_one]
  rcases shape b with ⟨level,size⟩|⟨level,size⟩ <;> rw [level] <;> omega

theorem tailLookup (small : Cursor.wide b.limit = false)
    (root : Cursor.Find.Lookup b.ram a (a+4096) (result b r a).page)
    (child : Attached img b s u t r a word)
    (nested : ¬ 2^21 ≤ b.limit.toNat % 2^30 → ∃ w j, Reattached img b w j r a word)
    {pa : PAddr} (lo : count b * 2^30 ≤ pa.toNat)
    (hi : pa.toNat < count b * 2^30 + (tailPage b).width) :
    TailResolves b r a word pa := by
  obtain ⟨canon,top,parent,first,idx,align,addr⟩ := tailGeometry small lo hi
  obtain ⟨decoded,flags⟩ := tailLeaf word small
  refine ⟨canon,top,?_,parent,?_,first,?_,?_⟩
  · rw [entryAt,top]
    exact ⟨root.valid,root.nonleaf,root.decoded⟩
  · rw [entryAt,parent]
    obtain ⟨_,_,_,_,link,_⟩ := child.fields
    exact tag (by rw [extendedSlot,ite_eq_left rfl]; rfl) link
  · intro zero
    have short : ¬ 2^21 ≤ b.limit.toNat % 2^30 := by
      intro enough
      rw [tailLevel,tailPage,ite_eq_left enough] at zero
      contradiction
    obtain ⟨_,_,out⟩ := nested short
    obtain ⟨_,_,_,_,_,_,link,_⟩ := out.fields
    rw [entryAt,first]
    rw [zero] at idx
    exact ⟨tag (by rw [nestedTable,AllocEntry.Install.updated,← PTE.Write.updated,
      PTE.Write.selected,ite_eq_left rfl]; rfl) link,idx⟩
  rw [entryAt,idx,ppn,decoded]
  exact ⟨align,addr,flags⟩

end M0.Runtime.Kspace.Table.Boot.Linear
