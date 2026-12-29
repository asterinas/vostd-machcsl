import M0.Runtime.Allocation.LogCall

/-! The reverse scan of EARLY_INFO uses its once byte, region count
and records. Padding in those records, unoccupied entries and the
unrelated command line fields are not part of the specification. -/
namespace M0.Runtime.Metadata.Mark
open MachCSL M0.Early M0.Regions.Normalize M0.Rust.PostFdt Allocation
open Report (Word)

structure Table (rs : List Region) (m : Memory) : Prop where
  once : Word m earlyPA 1 2
  fits : rs.length ≤ capacity
  entries : PublishedTable m rs

def field (a : PAddr) (n : Nat) : Prop :=
  Report.info.toNat ≤ a.toNat ∧ a.toNat + n ≤ earlyPA.toNat + 1

instance (a : PAddr) (n : Nat) : Decidable (field a n) := by unfold field; infer_instance

variable {rs : List Region} {m t : Memory} {b : BootConfig}

theorem Table.fromReport {s : State} (h : Report b s) (space : Space b s.mem) :
    Table (layoutFor b).regions s.mem :=
  ⟨Log.byte space.sep h.published.2.2.2.2.2.1,by exact (by decide : 6 ≤ capacity),h.regions⟩

private theorem slots (i : Nat) (hi : i < capacity) :
    let a := Report.info + 0x38 + BitVec.ofNat 64 (24 * i)
    field a 8 ∧ field (a+8) 8 ∧ field (a+16) 1 := by
  change i < 512 at hi
  have lo : Report.info.toNat + 0x3070 = earlyPA.toNat := by decide +kernel
  have up : earlyPA.toNat + 1 < 2^64 := by decide +kernel
  simp only [field,BitVec.toNat_add,BitVec.toNat_ofNat,
    show (0x38 : PAddr).toNat = 0x38 from rfl,show (8 : PAddr).toNat = 8 from rfl,
    show (16 : PAddr).toNat = 16 from rfl]
  rw [Nat.mod_eq_of_lt (show 24 * i < 2^64 by omega),
    Nat.mod_eq_of_lt (show Report.info.toNat + 0x38 < 2^64 by omega),
    Nat.mod_eq_of_lt (show Report.info.toNat + 0x38 + 24 * i < 2^64 by omega),
    Nat.mod_eq_of_lt (show Report.info.toNat + 0x38 + 24 * i + 8 < 2^64 by omega),
    Nat.mod_eq_of_lt (show Report.info.toNat + 0x38 + 24 * i + 16 < 2^64 by omega)]
  omega

theorem Table.transport (h : Table rs m)
    (keep : ∀ {a k v}, Word m a k v → field a k → Word t a k v) :
    Table rs t := by
  refine ⟨keep h.once (by decide +kernel),h.fits,keep h.entries.1 (by decide +kernel),?_⟩
  intro i
  obtain ⟨start,size,tag⟩ := h.entries.2 i
  obtain ⟨a,n,d⟩ := slots i (Nat.lt_of_lt_of_le i.isLt h.fits)
  exact ⟨keep start a,keep size n,keep tag d⟩

theorem Table.keep {x : PAddr} {n : Nat} (h : Table rs m) (w : Writes m t x n)
    (outside : apart x n Report.info 0x3071 := by decide +kernel) : Table rs t := by
  apply h.transport
  intro a k v word hit
  have endAt : earlyPA.toNat + 1 = Report.info.toNat + 0x3071 := by decide +kernel
  apply w.keep word
  unfold apart at *
  unfold field at hit
  omega

end M0.Runtime.Metadata.Mark
