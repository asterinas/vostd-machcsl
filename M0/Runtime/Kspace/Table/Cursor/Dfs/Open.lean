import M0.Runtime.Kspace.Table.Cursor.Dfs.Start.Spec
import M0.Runtime.Kspace.Table.Cursor.Lock.Enter

/-! The first DFS request covers the direct map. Wide requests
start at entry 256 of the root. Narrow requests start at entry
zero of the first child. Descriptor coverage also rules out a
wrapped upper boundary after rounding up to the next PTE. -/
namespace M0.Runtime.Kspace.Table.Cursor.Dfs
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Start (Depth Slice)

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

variable {b : BootConfig} {s t : State} {a limit : PAddr} {d : Nat} {x : BitVec 32}

def slice (limit : PAddr) : Slice :=
  ⟨if wide limit then .fourth else .third,Lock.subtreeBase limit,direct 0,direct limit⟩

theorem sliceFirst (limit : PAddr) :
    (slice limit).first = if wide limit then 256 else 0 := by
  unfold Start.Slice.first Start.Slice.beginOffset slice Lock.subtreeBase
  split <;> kernel_rfl

theorem sliceLevel (limit : PAddr) : (slice limit).depth.level = Lock.byteLevel limit := by
  unfold slice Lock.byteLevel Cursor.level
  split <;> kernel_rfl

theorem offset (range : Range limit) :
    (slice limit).endOffset.toNat = (if wide limit then 2^47 else 0) + limit.toNat := by
  have stop := range.endAt
  have top := range.high
  change (direct limit - Lock.subtreeBase limit).toNat = _
  unfold Lock.subtreeBase
  split
  · rw [BitVec.toNat_sub_of_le (by
      rw [BitVec.le_def,stop]
      change 0xffff000000000000 ≤ _
      omega),stop]
    change _ - 0xffff000000000000 = _
    omega
  · rw [BitVec.toNat_sub_of_le (by
      rw [BitVec.le_def,stop]
      change 0xffff800000000000 ≤ _
      omega),stop]
    change _ - 0xffff800000000000 = _
    omega

theorem sliceValid (range : Range limit) : (slice limit).Valid := by
  have low := range.low
  have high := range.high
  constructor
  · rw [offset range]
    cases k : wide limit
    · have : (slice limit).beginOffset.toNat = 0 := by
        simp only [Start.Slice.beginOffset,slice,Lock.subtreeBase,k,Bool.false_eq_true,ite_false]
        decide +kernel
      omega
    have : (slice limit).beginOffset.toNat = 2^47 := by
      simp only [Start.Slice.beginOffset,slice,Lock.subtreeBase,k,ite_true]
      decide +kernel
    simp only [ite_true]
    omega
  rw [offset range]
  simp only [slice,wide,decide_eq_true_eq]
  split <;> simp only [Start.Depth.width,Start.Depth.bits] <;> omega

theorem sliceBound (p : Plan b) (cov : Descriptor.covered b) :
    (slice b.limit).base.toNat + (slice b.limit).stop * (slice b.limit).depth.width < 2^64 := by
  have top : b.limit.toNat < 2^45 := by
    rw [show b.limit.toNat = b.ram.limit from Nat.mod_eq_of_lt p.top.2]
    exact Buddy.limit p cov
  unfold Start.Slice.stop Start.Slice.full
  rw [offset (Range.ofPlan p cov)]
  have last : (slice b.limit).extra ≤ 1 := by unfold Start.Slice.extra; split <;> decide
  generalize (slice b.limit).extra = n at last ⊢
  simp only [slice,Lock.subtreeBase,wide,decide_eq_true_eq]
  split
  · change 0xffff000000000000 + ((2^47 + b.limit.toNat) / 2^39 + n) * 2^39 < 2^64
    omega
  change 0xffff800000000000 + ((0 + b.limit.toNat) / 2^30 + n) * 2^30 < 2^64
  omega

theorem fromLockAt {r : Slice} {source : PAddr} (p : Plan b)
    (ready : Lock.ReadyAt b s a limit x d source r.low r.high)
    (post : Lock.PostAt b s t a limit x d source r.low r.high r.base)
    (valid : r.Valid) (levEq : r.depth.level = Lock.byteLevel limit) (depth : 368 ≤ d) :
    Start.Ready b t a (d-240) r := by
  have := ready.room.aligned
  have := ready.room.upper
  have room : Start.Room (d-240) := ⟨by omega,by omega,by omega⟩
  have off : (physical (New.sp d + 128)).toNat =
      initStackPA.toNat + (d-240+128) := (ready.layout.slot 128).2
  refine ⟨⟨room,post.stack,post.space,?_,?_,ready.frame,?_⟩,post.beginAt,post.start,post.stop,
    valid⟩
  · rw [post.ptr]; exact post.saved
  · rw [post.ptr,off]; omega
  rw [levEq]
  obtain ⟨m,lock,save⟩ := post.edits
  have lev : (Slot.pa b a 0 + 3).toNat = (Slot.pa b a 0).toNat + 3 :=
    Slot.fieldNat (i := 3) (ready.frame.paAligned p 0 (by decide)) (by decide)
  have above := ready.frame.afterDataAt p 0 (by decide)
  have sep : initStackPA.toNat + initStackSize ≤ Input.Tail.apPA.toNat := by decide +kernel
  exact save.keep (lock.keep ready.level (.inr (by rw [lev,Lock.fieldAt p ready.frame])))
    (.inl (by omega))

theorem fromLock (p : Plan b) (ready : Lock.Ready b s a limit x d)
    (post : Lock.Post b s t a limit x d) (range : Range limit) (depth : 368 ≤ d) :
    Start.Ready b t a (d-240) (slice limit) :=
  fromLockAt p ready post (sliceValid range) (sliceLevel limit) depth

end M0.Runtime.Kspace.Table.Cursor.Dfs
