import M0.Runtime.Kspace.Table.Boot.Linear.Fill.Pages

/-! The direct map uses one cached frame per new non-root table.
Use the constructor's allocation order, which is the reverse of
the order of words in the per-CPU cache. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear.Fill
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {b : BootConfig} {s t z w v y : State} {a word : PAddr}
    {img : Image} {r : FreeRAM}

variable {x : BitVec 32} {c : PAddr}

def consumed (b : BootConfig) : Nat :=
  if b.limit.toNat % 2^30 = 0 then 0 else
  if b.limit.toNat % 2^21 = 0 then 1 else 2

def reserve (b : BootConfig) (r : FreeRAM) (a : PAddr) :=
  Cached.spend (result b r a).cache (consumed b)

/-- Only the active direct-map child and the allocated tail nodes
can be unlocked by this invocation of the destructor. -/
def released (b : BootConfig) (r : FreeRAM) (a addr : PAddr) : Prop :=
  addr = a+4096 ∨ addr = newPage b r a ∨ b.limit.toNat % 2^21 ≠ 0 ∧ addr = nestedPage b r a

theorem wholeReserve (r : FreeRAM) (a : PAddr) (whole : b.limit.toNat % 2^30 = 0) :
    reserve b r a = (result b r a).cache := by
  rw [reserve,consumed,ite_eq_left whole]
  rfl

theorem oneReserve (r : FreeRAM) (a : PAddr) (rest : b.limit.toNat % 2^30 ≠ 0)
    (whole : b.limit.toNat % 2^21 = 0) :
    reserve b r a = ⟨secondPool b r a,(result b r a).cache.pending.tail,
      newPage b r a :: (result b r a).cache.used,afterFirst b r a⟩ := by
  rw [reserve,consumed,ite_eq_right rest,ite_eq_left whole]
  have len := pendingLength b r a
  unfold secondPool newPage afterFirst
  generalize (result b r a).cache = inv at *
  rcases inv with ⟨_,_ | ⟨_,_⟩,_,_⟩
  · contradiction
  rfl

theorem twoReserve (r : FreeRAM) (a : PAddr) (base : b.limit.toNat % 2^21 ≠ 0) :
    reserve b r a = ⟨(secondPool b r a).takeRange (nestedPage b r a) 4096,
      (result b r a).cache.pending.tail.tail,nestedPage b r a :: newPage b r a ::
      (result b r a).cache.used,afterSecondCount b r a⟩ := by
  have rest : b.limit.toNat % 2^30 ≠ 0 := by omega
  rw [reserve,consumed,ite_eq_right rest,ite_eq_right base]
  have len := pendingLength b r a
  unfold secondPool newPage nestedPage afterSecondCount afterFirst
  generalize (result b r a).cache = inv at *
  rcases inv with ⟨_,_ | ⟨_,_ | ⟨_,_⟩⟩,_,_⟩
  · simp at len
  · simp at len
  rfl

theorem reservePool (b : BootConfig) (r : FreeRAM) (a : PAddr) :
    (reserve b r a).pool = unspent b r a := by
  unfold unspent
  by_cases rest : b.limit.toNat % 2^30 = 0
  · rw [wholeReserve r a rest,ite_eq_left rest]
  rw [ite_eq_right rest]
  by_cases base : b.limit.toNat % 2^21 = 0
  · have med : 2^21 ≤ b.limit.toNat % 2^30 := by omega
    rw [oneReserve r a rest base,ite_eq_left ⟨by rw [residue,ite_eq_left med,base],med⟩]
  rw [twoReserve r a base,ite_eq_right]
  rintro ⟨same,med⟩
  exact base (by rwa [residue,ite_eq_left med] at same)

theorem remaining (b : BootConfig) (r : FreeRAM) (a : PAddr) :
    (reserve b r a).pending.length + consumed b = 7 := by
  have len := pendingLength b r a
  unfold consumed
  split
  · rw [wholeReserve r a (by assumption)]
    exact len
  split
  · rw [oneReserve r a (by assumption) (by assumption)]
    simp only [List.length_tail,len]
  rw [twoReserve r a (by assumption)]
  simp only [List.length_tail,len]

theorem reserveSubset (hit : c ∈ (reserve b r a).pending) :
    c ∈ (result b r a).cache.pending := by
  by_cases rest : b.limit.toNat % 2^30 = 0
  · rwa [wholeReserve r a rest] at hit
  by_cases base : b.limit.toNat % 2^21 = 0
  · rw [oneReserve r a rest base] at hit
    exact List.mem_of_mem_tail hit
  rw [twoReserve r a base] at hit
  exact List.mem_of_mem_tail (List.mem_of_mem_tail hit)

/-- Disjointness is inherited from the actual refill, even when
a 4 KiB tail consumes a second frame. -/
theorem reserveAway (entry : Reached img b s t r a x word) (p : Plan b)
    (cov : Descriptor.covered b) (small : Cursor.wide b.limit = false)
    (rest : b.limit.toNat % 2^30 ≠ 0) :
    ∀ c, released b r a c → c ∉ (reserve b r a).pending.reverse := by
  intro c hit member
  have pending := List.mem_reverse.mp member
  have sep := (entry.usable small).disjoint
  obtain ⟨_,first⟩ := entry.first
  obtain ⟨_,_,head,_⟩ := entry.pending small
  rw [head] at sep
  obtain ⟨fresh,tail⟩ := List.pairwise_cons.mp sep
  rcases hit with rfl|rfl|⟨base,rfl⟩
  · exact ((first.install small).1.localPages p cov small).1
      (List.mem_reverse.mpr (reserveSubset pending))
  · have mid : newPage b r a ∈ (result b r a).cache.pending.tail := by
      by_cases base : b.limit.toNat % 2^21 = 0
      · rw [oneReserve r a rest base] at pending
        exact pending
      rw [twoReserve r a base] at pending
      exact List.mem_of_mem_tail pending
    simp [newPage,head] at mid
    have gap := fresh _ mid
    unfold apart at gap
    omega
  rw [twoReserve r a base] at pending
  obtain ⟨child,xs,eq,_⟩ := entry.secondFresh small
  change nestedPage b r a ∈ (result b r a).cache.pending.tail.tail at pending
  rw [nestedPage,eq] at pending
  rw [head] at eq
  simp only [List.tail_cons] at eq
  rw [eq] at tail
  have gap := (List.pairwise_cons.mp tail).1 child pending
  unfold apart at gap
  omega

end M0.Runtime.Kspace.Table.Boot.Linear.Fill
