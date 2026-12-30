import M0.Runtime.Kspace.Table.Boot.Linear.Fill.ChildProof
import M0.Runtime.Kspace.Table.Boot.Linear.Address

/-! A pointer in the next slot preserves every earlier leaf. Walk past
that pointer to decode an installed 4 KiB page or prove absence. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear.Fill
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {b : BootConfig} {s t u v z w y j : State} {a word : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32} {real : BootImage} {i k : Nat}

variable {pa : PAddr}

def activeTable (b : BootConfig) (r : FreeRAM) (a word : PAddr) :=
  if residue b = 0 then table b word (slots b) else linkedTable b r a word

theorem earlier (h : TailResolvesAt b r a word pa (slots b)) :
    TailResolvesIn (activeTable b r a word) b r a word pa (slots b) := by
  unfold activeTable
  split
  · exact h
  rename_i more
  obtain ⟨k,lt,offset,walk⟩ := h
  refine ⟨k,lt,offset,?_⟩
  have level : tailLevel b = 1 := by rw [tailLevel,tailPage,ite_eq_left (medium more)]; rfl
  have index := walk.2.2.2.2.2.1
  rw [level,ite_eq_right (by decide)] at index
  have eq : entryAt (linkedTable b r a word) (direct pa) (tailLevel b) =
      entryAt (table b word (slots b)) (direct pa) (tailLevel b) := by
    rw [level,entryAt,entryAt,index,linkedSlot,ite_eq_right (Nat.ne_of_lt lt)]
  simp only [TailWalk,eq]
  exact walk

theorem atMedium (more : residue b ≠ 0) :
    through b (slots b) = count b * 2^30 + slots b * 2^21 := by
  have med := medium more
  rw [through,ite_eq_right (by omega),tailPage,ite_eq_left med]
  rfl

private theorem fromIndex (hi : pa.toNat < 2^39) :
    (vpnIdx (PagingMode.sv48.vpnOf (direct pa)) 1).toNat = pa.toNat / 2^21 % 512 ∧
    (vpnIdx (PagingMode.sv48.vpnOf (direct pa)) 0).toNat = pa.toNat / 4096 % 512 := by
  constructor <;>
    rw [vpnIdx,BitVec.extractLsb'_toNat,vpnNat hi,Nat.shiftRight_eq_div_pow] <;> omega

theorem Published.absent (pub : Published img b s z r a word)
    (more : residue b ≠ 0) (old : MissingAt b r a word pa (slots b))
    (lo : through b (slots b) + childSlots b * 4096 ≤ pa.toNat) (hi : pa.toNat < 2^39) :
    MissingIn (linkedTable b r a word) b r a word pa (some (slots b)) (childPages b word (childSlots b)) := by
  obtain ⟨canon,top,root,gap⟩ := old
  refine ⟨canon,top,root,?_⟩
  split at gap
  case isFalse other => rw [ite_eq_right other]; exact gap
  rename_i inside
  rw [ite_eq_left inside,ite_eq_left (medium more)]
  obtain ⟨parent,empty⟩ := gap
  refine ⟨parent,?_⟩
  rw [ite_eq_left (medium more),ite_eq_right (by simp)] at empty
  split
  · rename_i hit
    have index := (Option.some.inj hit).symm
    rw [entryAt,index,linkedSlot,ite_eq_left rfl]
    refine ⟨TailPointer.ofEncoded rfl pub.decoded,?_⟩
    have atParent := inside.2.symm.trans (vpnAt hi).2.2
    have idx := index.symm.trans (fromIndex hi).1
    rw [atMedium more] at lo
    rw [entryAt,(fromIndex hi).2,childPageSlot,ite_eq_right (by omega)]
  rename_i miss
  rw [entryAt,linkedSlot,ite_eq_right (fun eq => miss (congrArg some eq.symm))]
  exact empty

theorem Published.mapped (pub : Published img b s z r a word)
    (base : Cursor.Range b.limit) (small : Cursor.wide b.limit = false) (more : residue b ≠ 0)
    (gap : MissingAt b r a word pa (slots b))
    (lo : through b (slots b) ≤ pa.toNat) (hi : pa.toNat < through b (slots b) + childSlots b * 4096) :
    TailWalk (childPages b word (childSlots b)) b r a word pa (slots b) (pa.toNat / 4096 % 512) 0
      (linkedTable b r a word) := by
  have med := medium more
  have limit := count_lt small
  have num := bound b
  have length := childBound b
  rw [atMedium more] at lo hi
  have low : pa.toNat < 2^39 := by omega
  have parent := (vpnAt low).2.2.trans (show pa.toNat / 2^30 = count b by omega)
  obtain ⟨mid,last⟩ := fromIndex low
  rw [show pa.toNat / 2^21 % 512 = slots b by omega] at mid
  have inRange : pa.toNat / 4096 % 512 < childSlots b := by omega
  obtain ⟨canon,top,root,ptr⟩ := gap
  have nz : b.limit.toNat % 2^30 ≠ 0 := by omega
  rw [ite_eq_left ⟨nz,parent⟩] at ptr
  have branch := ptr.1
  rw [finalTable,ite_eq_right nz] at branch
  refine ⟨canon,top,root,parent,branch,mid,?_,?_⟩
  · intro _
    rw [entryAt,mid,linkedSlot,ite_eq_left rfl]
    exact ⟨TailPointer.ofEncoded rfl pub.decoded,last⟩
  obtain ⟨decoded,flags⟩ := decodePage (childFits base small (Nat.le_of_lt inRange)) (Leaf.byte word)
  rw [entryAt,last,childPageSlot,ite_eq_left inRange,ppn,decoded]
  refine ⟨?_,?_,flags⟩
  · apply BitVec.eq_of_toNat_eq
    simp
  apply BitVec.eq_of_toNat_eq
  unfold paOf pagePpn
  rw [BitVec.toNat_setWidth,BitVec.toNat_append_eq_mul_add,BitVec.toNat_setWidth,
    BitVec.toNat_append_eq_mul_add,BitVec.extractLsb'_toNat,BitVec.extractLsb'_toNat,
    (childNat base (Nat.le_of_lt inRange)).1,posNat (Nat.le_refl _),tailPage,ite_eq_left med]
  simp only [BitVec.extractLsb'_toNat,vpnNat low,direct_at low,Nat.shiftRight_eq_div_pow,
    Nat.pow_zero,Nat.div_one,show (Page.large .second).width = 2^21 by rfl]
  omega

end M0.Runtime.Kspace.Table.Boot.Linear.Fill
