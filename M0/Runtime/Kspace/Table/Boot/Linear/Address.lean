import M0.Runtime.Kspace.Table.Boot.Linear.Follow
import M0.Runtime.Kspace.Table.Boot.Linear.TailLookup

/-! Read the root and the active table, before and after publication, at the indices
of an arbitrary address in the installed prefix. This is the address
calculation for those bytes, before the new root is activated. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 3600000

variable {b : BootConfig} {s t u v : State} {a word : PAddr} {i j : Nat}

open LeanRV64D.Functions (PPN_of_PTE)
variable {img : Image} {r : FreeRAM} {x : BitVec 32}

theorem Reached.root (h : Reached img b s t r a x word) (small : Cursor.wide b.limit = false) :
    Cursor.Find.Lookup b.ram a (a+4096) (result b r a).page := by
  obtain ⟨_,⟨⟨_,firstCall⟩,_⟩,_⟩ := h.trace
  obtain ⟨_,_,_,map,_⟩ := firstCall.install small
  obtain ⟨_,⟨_,_,⟨_,_,⟨_,done,_⟩,_,_,_⟩,_⟩,_⟩ := map
  exact done.lookup

def Resolves (page : Bytes) (b : BootConfig) (r : FreeRAM) (a word pa : PAddr) : Prop :=
  let va := direct pa
  let vpn := PagingMode.sv48.vpnOf va
  let root := entryAt (result b r a).page va 3
  let pte := entryAt page va 2
  PagingMode.sv48.canonical va ∧ vpnIdx vpn 3 = 256 ∧
    root &&& 1 = 1 ∧ root &&& 14 = 0 ∧
    ((root <<< 2) &&& Borrow.Setup.ppnMask) = a+4096 ∧
    (vpnIdx vpn 2).toNat = pa.toNat / 2^30 ∧
    pageAligned 2 (PPN_of_PTE pte) ∧
    paOf (pagePpn 2 (PPN_of_PTE pte) vpn) va = pa ∧
    pte &&& 1023 = if PageEntry.enabled (Leaf.byte word) then 0xe7 else 0x27

theorem Reached.addressIn (h : Reached img b s t r a x word) (small : Cursor.wide b.limit = false)
    (page : Bytes) (agree : ∀ j < count b,
      Table.Enter.selected page j = Table.Enter.selected (table word (count b)) j)
    {pa : PAddr} (covered : pa.toNat < count b * 2^30) :
    Resolves page b r a word pa := by
  have root := h.root small
  have hi : pa.toNat / 2^30 < count b := by omega
  obtain ⟨decoded,flags⟩ := leaf word small hi
  rw [← agree _ hi] at decoded flags
  obtain ⟨canon,top,idx,align,addr⟩ := lookup page small covered decoded
  refine ⟨canon,top,?_,?_,?_,idx,align,addr,?_⟩
  · rw [entryAt,top]; exact root.valid
  · rw [entryAt,top]; exact root.nonleaf
  · rw [entryAt,top]; exact root.decoded
  rw [entryAt,idx]
  exact flags

theorem Reached.address (h : Reached img b s t r a x word) (small : Cursor.wide b.limit = false)
    {pa : PAddr} (covered : pa.toNat < count b * 2^30) :
    Resolves (table word (count b)) b r a word pa :=
  h.addressIn small _ (fun _ _ => rfl) covered

def finalTable (b : BootConfig) (r : FreeRAM) (a word : PAddr) : Bytes :=
  if b.limit.toNat % 2^30 = 0 then table word (count b) else extended b r a word

theorem Advanced.address (h : Advanced img b s t r a x word) (small : Cursor.wide b.limit = false)
    {pa : PAddr} (covered : pa.toNat < count b * 2^30) :
    Resolves (finalTable b r a word) b r a word pa := by
  obtain ⟨_,entry,_⟩ := h.trace
  refine entry.addressIn small _ ?_ covered
  intro j lt
  unfold finalTable
  split
  · rfl
  rw [extendedSlot,ite_eq_right (Nat.ne_of_lt lt),slot]

/-- Table content after the first `i` entries at the selected tail
level. The integral GiB case never allocates a lower table. -/
def through (b : BootConfig) (i : Nat) :=
  if b.limit.toNat % 2^30 = 0 then b.limit.toNat
  else count b * 2^30 + i * (tailPage b).width

private theorem throughOne (b : BootConfig) : through b 1 = mappedEnd b := by
  rw [through,Nat.one_mul,mappedEnd]

theorem Advanced.mappedThrough (h : Advanced img b s t r a x word)
    (small : Cursor.wide b.limit = false) (last : i - 1 ≤ Fill.slots b)
    {pa : PAddr} (covered : pa.toNat < through b i) :
    if pa.toNat < count b * 2^30 then Resolves (finalTable b r a word) b r a word pa
    else TailResolvesAt b r a word pa i := by
  split
  · exact h.address small ‹_›
  have lo : count b * 2^30 ≤ pa.toNat := by omega
  have rest : b.limit.toNat % 2^30 ≠ 0 := by
    intro zero
    rw [through,ite_eq_left zero] at covered
    unfold count at lo
    omega
  rw [through,ite_eq_right rest] at covered
  obtain ⟨_,_,entry,continued⟩ := h.partialPage rest
  obtain ⟨_,moved,_⟩ := continued.trace
  obtain ⟨_,_,resumed,_⟩ := moved.trace
  obtain ⟨_,_,child,_,branch⟩ := resumed.trace
  refine tailLookupAt small (entry.root small) child ?_ last lo covered
  intro short
  rw [ite_eq_right short] at branch
  obtain ⟨w,j,_,_,_,attached,_⟩ := branch.trace
  exact ⟨w,j,attached⟩

/-- Decode the checkpoint immediately after the first smaller leaf. -/
theorem Advanced.mapped (h : Advanced img b s t r a x word) (small : Cursor.wide b.limit = false)
    {pa : PAddr} (covered : pa.toNat < mappedEnd b) :
    if pa.toNat < count b * 2^30 then Resolves (finalTable b r a word) b r a word pa
    else TailResolves b r a word pa := by
  rw [← throughOne] at covered
  have first := h.mappedThrough small (by omega) covered
  split at first
  next lt => rw [ite_eq_left lt]; exact first
  next ge => rw [ite_eq_right ge]; exact first.first

theorem Advanced.tailAddress (h : Advanced img b s t r a x word) (small : Cursor.wide b.limit = false)
    {pa : PAddr} (lo : count b * 2^30 ≤ pa.toNat) (hi : pa.toNat < mappedEnd b) :
    TailResolves b r a word pa := by
  have found := h.mapped small hi
  rw [ite_eq_right (Nat.not_lt_of_le lo)] at found
  exact found

/-- Follow the non-leaf pointers for this virtual address until the first
zero entry. A mixed tail may already point to a partially filled level-zero table. -/
def MissingIn (page : Bytes) (b : BootConfig) (r : FreeRAM) (a word pa : PAddr)
    (childSlot : Option Nat := none) (childPage : Bytes := fun _ => 0) : Prop :=
  let va := direct pa
  let vpn := PagingMode.sv48.vpnOf va
  let parent := entryAt (finalTable b r a word) va 2
  PagingMode.sv48.canonical va ∧ vpnIdx vpn 3 = 256 ∧
    TailPointer (entryAt (result b r a).page va 3) (a+4096) ∧
    if b.limit.toNat % 2^30 ≠ 0 ∧ (vpnIdx vpn 2).toNat = count b then
      TailPointer parent (newPage b r a) ∧
      if 2^21 ≤ b.limit.toNat % 2^30 then
        if childSlot = some (vpnIdx vpn 1).toNat then
          TailPointer (entryAt page va 1) (nestedPage b r a) ∧
          entryAt childPage va 0 = 0
        else entryAt page va 1 = 0
      else if (vpnIdx vpn 1).toNat = 0 then
        TailPointer (entryAt (nestedTable b r a) va 1) (nestedPage b r a) ∧
        entryAt page va 0 = 0
      else entryAt (nestedTable b r a) va 1 = 0
    else parent = 0

abbrev MissingAt (b : BootConfig) (r : FreeRAM) (a word pa : PAddr) (i : Nat) : Prop :=
  MissingIn (Fill.table b word i) b r a word pa

abbrev Missing (b : BootConfig) (r : FreeRAM) (a word pa : PAddr) : Prop :=
  MissingIn (tailTable b word) b r a word pa

/-- No direct-map address in the remainder of root slot 256 resolves
through these pages. This includes space above the visible RAM limit. -/
theorem Advanced.missingThrough (h : Advanced img b s t r a x word) (small : Cursor.wide b.limit = false)
    {pa : PAddr} (lo : through b i ≤ pa.toNat) (hi : pa.toNat < 2^39) :
    MissingAt b r a word pa i := by
  obtain ⟨canon,top,index⟩ := vpnAt hi
  obtain ⟨_,entry,_⟩ := h.trace
  have root := entry.root small
  have past : count b ≤ pa.toNat / 2^30 := by
    unfold through at lo
    split at lo
    · unfold count; omega
    omega
  refine ⟨canon,top,?_,?_⟩
  · rw [entryAt,top]
    exact ⟨root.valid,root.nonleaf,root.decoded⟩
  rw [index]
  split
  case isFalse other =>
    rw [entryAt,index,finalTable]
    split
    · exact unused word past
    rename_i rest
    rw [extendedSlot,ite_eq_right (fun eq => other ⟨rest,eq⟩),ite_eq_right (Nat.not_lt_of_le past)]
  rename_i here
  obtain ⟨rest,same⟩ := here
  rw [through,ite_eq_right rest] at lo
  have start := offset_nat (b := b) (Nat.le_refl _)
  have inside : (offset (count b)).toNat < mappedEnd b := by
    rw [mappedEnd,ite_eq_right rest,start]
    exact Nat.lt_add_of_pos_right (by unfold tailPage; split <;> decide +kernel)
  obtain ⟨_,_,_,baseIdx,ptr,first,nested,_⟩ := h.tailAddress small (Nat.le_of_eq start.symm) inside
  constructor
  · rw [entryAt,index,same,finalTable,ite_eq_right rest]
    rw [entryAt,baseIdx] at ptr
    exact ptr
  have middle : (vpnIdx (PagingMode.sv48.vpnOf (direct pa)) 1).toNat =
      pa.toNat / 2^21 % 512 := by
    rw [vpnIdx,BitVec.extractLsb'_toNat,vpnNat hi,Nat.shiftRight_eq_div_pow]
    omega
  split
  · rename_i medium
    rw [tailPage,ite_eq_left medium] at lo
    change count b * 2^30 + i * 2^21 ≤ pa.toNat at lo
    rw [ite_eq_right (by simp),entryAt,Fill.slot,ite_eq_right (by omega)]
  rename_i short
  split
  · rename_i zero
    have level : tailLevel b = 0 := by rw [tailLevel,tailPage,ite_eq_right short]; rfl
    have child := (nested level).1
    rw [entryAt,first] at child
    rw [entryAt,zero,entryAt,Fill.slot]
    rw [tailPage,ite_eq_right short] at lo
    change count b * 2^30 + i * 4096 ≤ pa.toNat at lo
    refine ⟨child,ite_eq_right ?_⟩
    rw [vpnIdx,BitVec.extractLsb'_toNat,vpnNat hi,Nat.shiftRight_eq_div_pow]
    omega
  rename_i later
  rw [entryAt,nestedTable,AllocEntry.Install.updated,← PTE.Write.updated,
    PTE.Write.selected,ite_eq_right later,Table.Enter.selectedZero]

theorem Advanced.missing (h : Advanced img b s t r a x word) (small : Cursor.wide b.limit = false)
    {pa : PAddr} (lo : mappedEnd b ≤ pa.toNat) (hi : pa.toNat < 2^39) :
    Missing b r a word pa := by
  rw [← throughOne] at lo
  have absent := h.missingThrough small lo hi
  rw [MissingAt,(Fill.first b).2.2 word] at absent
  exact absent

end M0.Runtime.Kspace.Table.Boot.Linear
