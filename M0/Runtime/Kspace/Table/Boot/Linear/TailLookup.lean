import M0.Runtime.Kspace.Table.Boot.Linear.Lookup
import M0.Runtime.Kspace.Table.Boot.Linear.Fill.Geometry

/-! Decode any installed smaller direct-map leaf. A 2 MiB leaf takes its
low nine PPN bits from the lookup VPN. A 4 KiB leaf needs one more
non-leaf pointer before the lookup reaches the installed entry. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open DirectMap
open LeanRV64D.Functions (PPN_of_PTE)

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

variable {b : BootConfig} {s u t : State} {a word pa : PAddr} {img : Image} {r : FreeRAM}

/-- The mapper numbers levels starting at one, the Sv48 walk at zero. -/
def tailLevel (b : BootConfig) := (tailPage b).level.toNat - 1

structure TailPointer (pte child : PAddr) : Prop where
  valid : pte &&& 1 = 1
  nonleaf : pte &&& 14 = 0
  decoded : (pte <<< 2) &&& Borrow.Setup.ppnMask = child

/-- The level-one VPN indexes either the 2 MiB leaf or the single
branch to the 4 KiB table. In the latter case level zero selects the
leaf at the same offset within that table. -/
def TailWalk (page : Bytes) (b : BootConfig) (r : FreeRAM) (a word pa : PAddr)
    (middle bottom : Nat) (level : Nat := tailLevel b) (branch : Bytes := nestedTable b r a) : Prop :=
  let va := direct pa
  let vpn := PagingMode.sv48.vpnOf va
  let pte := entryAt page va level
  PagingMode.sv48.canonical va ∧ vpnIdx vpn 3 = 256 ∧
    TailPointer (entryAt (result b r a).page va 3) (a+4096) ∧
    (vpnIdx vpn 2).toNat = count b ∧
    TailPointer (entryAt (extended b r a word) va 2) (newPage b r a) ∧
    (vpnIdx vpn 1).toNat = middle ∧
    (level = 0 → TailPointer (entryAt branch va 1) (nestedPage b r a) ∧
      (vpnIdx vpn 0).toNat = bottom) ∧
    pageAligned level (PPN_of_PTE pte) ∧
    paOf (pagePpn level (PPN_of_PTE pte) vpn) va = pa ∧
    pte &&& 1023 = if PageEntry.enabled (Leaf.byte word) then 0xe7 else 0x27

def TailResolvesIn (page : Bytes) (b : BootConfig) (r : FreeRAM) (a word pa : PAddr) (i : Nat) : Prop :=
  ∃ k < i, (pa.toNat - count b * 2^30) / (tailPage b).width = k ∧
    TailWalk page b r a word pa (if tailLevel b = 0 then 0 else k) k

abbrev TailResolvesAt (b : BootConfig) (r : FreeRAM) (a word pa : PAddr) (i : Nat) : Prop :=
  TailResolvesIn (Fill.table b word i) b r a word pa i

abbrev TailResolves (b : BootConfig) (r : FreeRAM) (a word pa : PAddr) : Prop :=
  TailWalk (tailTable b word) b r a word pa 0 0

theorem TailResolvesAt.first (h : TailResolvesAt b r a word pa 1) :
    TailResolves b r a word pa := by
  obtain ⟨k,hk,_,out⟩ := h
  rw [show k = 0 by omega,ite_self,(Fill.first b).2.2 word] at out
  exact out

theorem TailPointer.ofEncoded {pte child : PAddr} (eq : pte = Encode.encoded child 0)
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

private theorem tailGeometry {k : Nat} (small : Cursor.wide b.limit = false)
    (slot : k ≤ Fill.slots b) (lo : count b * 2^30 ≤ pa.toNat)
    (index : (pa.toNat - count b * 2^30) / (tailPage b).width = k) :
    let va := direct pa
    let vpn := PagingMode.sv48.vpnOf va
    let base := BitVec.extractLsb' 12 44 (Fill.pos b k)
    PagingMode.sv48.canonical va ∧ vpnIdx vpn 3 = 256 ∧
      (vpnIdx vpn 2).toNat = count b ∧
      (vpnIdx vpn 1).toNat = (if tailLevel b = 0 then 0 else k) ∧
      (vpnIdx vpn (tailLevel b)).toNat = k ∧
      pageAligned (tailLevel b) base ∧ paOf (pagePpn (tailLevel b) base vpn) va = pa := by
  have bound := count_lt small
  have limit := Fill.bound b
  have upper : pa.toNat < (count b + 1) * 2^30 := by
    rcases Fill.width b with size|size <;> rw [size] at index <;> omega
  have low : pa.toNat < 2^39 := by omega
  have addr := direct_at low
  obtain ⟨canon,top,idx⟩ := vpnAt low
  have vpn := vpnNat low
  have base : (BitVec.extractLsb' 12 44 (Fill.pos b k)).toNat =
      count b * 2^18 + k * ((tailPage b).width / 2^12) := by
    rw [BitVec.extractLsb'_toNat,Fill.posNat slot,Nat.shiftRight_eq_div_pow]
    rcases Fill.width b with size|size <;> rw [size] <;> omega
  dsimp only
  refine ⟨canon,top,idx.trans (by omega),?_,?_,?_,?_⟩
  · rw [vpnIdx,BitVec.extractLsb'_toNat,vpn,Nat.shiftRight_eq_div_pow]
    rcases shape b with ⟨level,size⟩|⟨level,size⟩ <;>
      rw [size] at index <;> rw [level] <;> simp only [↓reduceIte,Nat.one_ne_zero] <;> omega
  · rw [vpnIdx,BitVec.extractLsb'_toNat,vpn,Nat.shiftRight_eq_div_pow]
    rcases shape b with ⟨level,size⟩|⟨level,size⟩ <;> rw [size] at index <;> rw [level] <;> omega
  · unfold pageAligned
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat,base,Nat.shiftRight_zero]
    change (count b * 2^18 + k * ((tailPage b).width / 2^12)) % 2^(9 * tailLevel b) = 0
    rcases shape b with ⟨level,size⟩|⟨level,size⟩ <;> rw [level,size] <;> omega
  apply BitVec.eq_of_toNat_eq
  unfold paOf pagePpn
  rw [BitVec.toNat_setWidth,BitVec.toNat_append_eq_mul_add,BitVec.toNat_setWidth,
    BitVec.toNat_append_eq_mul_add,BitVec.extractLsb'_toNat,base]
  simp only [BitVec.extractLsb'_toNat,vpn,addr,Nat.shiftRight_eq_div_pow,Nat.pow_zero,Nat.div_one]
  rcases shape b with ⟨level,size⟩|⟨level,size⟩ <;>
    rw [size] at index <;> rw [level,size] <;> omega

theorem tailLookupAt {i : Nat} (small : Cursor.wide b.limit = false)
    (root : Cursor.Find.Lookup b.ram a (a+4096) (result b r a).page)
    (child : Attached img b s u t r a word)
    (nested : ¬ 2^21 ≤ b.limit.toNat % 2^30 → ∃ w j, Reattached img b w j r a word)
    (last : i - 1 ≤ Fill.slots b) {pa : PAddr} (lo : count b * 2^30 ≤ pa.toNat)
    (hi : pa.toNat < count b * 2^30 + i * (tailPage b).width) :
    TailResolvesAt b r a word pa i := by
  let k := (pa.toNat - count b * 2^30) / (tailPage b).width
  have hk : k < i := by
    unfold k
    rcases Fill.width b with size|size <;> rw [size] at hi ⊢ <;> omega
  have slot : k ≤ Fill.slots b := by omega
  obtain ⟨canon,top,parent,first,idx,align,addr⟩ := tailGeometry small slot lo rfl
  obtain ⟨decoded,flags⟩ := decodePage (Fill.fits small slot) (Leaf.byte word)
  refine ⟨k,hk,rfl,canon,top,?_,parent,?_,first,?_,?_⟩
  · rw [entryAt,top]
    exact ⟨root.valid,root.nonleaf,root.decoded⟩
  · rw [entryAt,parent]
    obtain ⟨_,_,_,_,link,_⟩ := child.fields
    exact TailPointer.ofEncoded (by rw [extendedSlot,ite_eq_left rfl]; rfl) link
  · intro zero
    have short : ¬ 2^21 ≤ b.limit.toNat % 2^30 := by
      intro enough
      rw [tailLevel,tailPage,ite_eq_left enough] at zero
      contradiction
    obtain ⟨_,_,out⟩ := nested short
    obtain ⟨_,_,_,_,_,_,link,_⟩ := out.fields
    rw [entryAt,first,ite_eq_left zero]
    rw [zero] at idx
    exact ⟨TailPointer.ofEncoded (by rw [nestedTable,AllocEntry.Install.updated,← PTE.Write.updated,
      PTE.Write.selected,ite_eq_left rfl]; rfl) link,idx⟩
  rw [entryAt,idx,Fill.slot,ite_eq_left hk,ppn,decoded]
  exact ⟨align,addr,flags⟩

theorem tailLookup (small : Cursor.wide b.limit = false)
    (root : Cursor.Find.Lookup b.ram a (a+4096) (result b r a).page)
    (child : Attached img b s u t r a word)
    (nested : ¬ 2^21 ≤ b.limit.toNat % 2^30 → ∃ w j, Reattached img b w j r a word)
    {pa : PAddr} (lo : count b * 2^30 ≤ pa.toNat)
    (hi : pa.toNat < count b * 2^30 + (tailPage b).width) :
    TailResolves b r a word pa := by
  apply TailResolvesAt.first
  exact tailLookupAt small root child nested (Nat.zero_le _) lo (by simpa only [Nat.one_mul] using hi)

end M0.Runtime.Kspace.Table.Boot.Linear
