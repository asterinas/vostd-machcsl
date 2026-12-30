import M0.Runtime.Kspace.Table.Cached.Refilled

/-! A table may finish before a newly replenished cache empties.
Take a prefix of the existing sequence, retaining the unused slots
and charging exactly one page per successful allocation. -/
namespace M0.Runtime.Kspace.Table.Cached
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Pool.Transfer.Pools (View)

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

variable {b : BootConfig} {r : FreeRAM} {root a old : PAddr} {y : View}
    {history : Refill.History} {k : Nat} {used xs : List PAddr} {inv dest : Inventory}
    {img : Image} {real : BootImage}

/-- Reduce the inventory by up to k calls, stopping at an empty cache. -/
def spend : Inventory → Nat → Inventory
  | inv, 0 => inv
  | ⟨r,[],used,old⟩, _+1 => ⟨r,[],used,old⟩
  | ⟨r,a :: xs,used,old⟩, k+1 => spend ⟨r.takeRange a 4096,xs,a :: used,old-4096⟩ k

theorem finish_spend (inv : Inventory) (k : Nat) : finish (spend inv k) = finish inv := by
  induction k generalizing inv with
  | zero => rfl
  | succ k ih =>
    rcases inv with ⟨r,_ | ⟨a,xs⟩,used,old⟩
    · rfl
    rw [spend,ih,finish_cons r a xs]

theorem spend_pending (inv : Inventory) (k : Nat) :
    (spend inv k).pending = inv.pending.drop k := by
  induction k generalizing inv with
  | zero => rfl
  | succ k ih =>
    rcases inv with ⟨r,_ | ⟨a,xs⟩,used,old⟩
    · rfl
    rw [spend,ih]
    rfl

def Funded (inv : Inventory) (y : View) :=
  inv.count.toNat = y.g.amount.toNat + y.l.amount.toNat + inv.pending.length * 4096

theorem Funded.spend (h : Funded inv y) (k : Nat) : Funded (spend inv k) y := by
  induction k generalizing inv with
  | zero => exact h
  | succ k ih =>
    rcases inv with ⟨r,_ | ⟨a,xs⟩,used,old⟩
    · exact h
    rw [Cached.spend]
    apply ih
    change old.toNat = _ + (a :: xs).length * 4096 at h
    rw [List.length_cons] at h
    change (old-4096).toNat = _ + xs.length * 4096
    rw [BitVec.toNat_sub_of_le (by change 4096 ≤ old.toNat; omega)]
    change old.toNat - 4096 = _
    omega

theorem Refilled.funded (h : Refilled b root r a old y) (used : List PAddr) :
    Funded (received r a old used) y := by
  have eq := h.balance
  change (old-4096).toNat = _ + (pending a).length * 4096
  rw [length,BitVec.toNat_sub_of_le (by change 4096 ≤ old.toNat; omega)]
  change old.toNat - 4096 = _
  omega

theorem Available.before (h : Available b (remainder r xs) y) : Available b r y := by
  induction xs generalizing r with
  | nil => exact h
  | cons a xs ih =>
    intro z frame hit
    obtain ⟨ram,owned⟩ := ih (r := r.takeRange a 4096) h frame hit
    exact ⟨ram,fun low j lo hi => (owned low j lo hi).1⟩

theorem Refilled.spare (h : Refilled b root r a old y) (used : List PAddr) (k : Nat) :
    Available b (spend (received r a old used) k).pool y := by
  have after : Available b (finish (received r a old used)).pool y := h.free
  rw [← finish_spend _ k] at after
  intro z frame hit
  exact Available.before (xs := (spend (received r a old used) k).pending) after frame hit

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem takePrefix
    (seq : Loop.Sequence (supply (GF := GF) y img b root real history) inv xs dest) (k : Nat) :
    Loop.Sequence (supply (GF := GF) y img b root real history) inv (xs.take k)
      (spend inv (min k xs.length)) := by
  induction seq generalizing k with
  | nil =>
    rw [List.take_nil,List.length_nil,Nat.min_zero,spend]
    exact .nil
  | cons step rest ih =>
    cases k with
    | zero =>
      rw [List.take_zero,Nat.zero_min,spend]
      exact .nil
    | succ k =>
      cases step with
      | pop one unique other =>
        rw [List.take_succ_cons,List.length_cons,Nat.succ_min_succ,spend]
        exact .cons (Take.pop one unique other) (ih k)

end M0.Runtime.Kspace.Table.Cached
