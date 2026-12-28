import M0.Runtime.Early.EarlyBase

/-! Byte-range ownership for mixed-width accesses. Loads assemble
little-endian values and stores update only the bytes that they own.
The address bounds are checked before a range is opened. -/

namespace M0.Early

open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode
open M0.Bare

set_option maxHeartbeats 1800000

def read (vs : Bytes) (off : Nat) : (n : Nat) → BitVec (8 * n)
  | 0 => 0#0
  | n + 1 => BitVec.cast (by omega) (vs (off + n) ++ read vs off n)

theorem nth_read (vs : Bytes) (off n j : Nat) (hj : j < n) :
    nthByte (read vs off n) j = vs (off + j) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [read]
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp only [nthByte, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast,
      BitVec.getLsbD_append, hk, decide_true, Bool.true_and]
    by_cases hn : j < n
    · have he := congrArg (fun b : BitVec 8 => b.getLsbD k) (ih hn)
      simp only [nthByte, BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and] at he
      rw [ite_eq_left (by omega)]
      exact he
    · obtain rfl : j = n := by omega
      rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]

def write (vs : Bytes) (off n : Nat) (v : BitVec (8 * n)) : Bytes :=
  fun i => if off ≤ i ∧ i < off + n then nthByte v (i - off) else vs i

theorem write_same (vs : Bytes) (off n : Nat) :
    write vs off n (read vs off n) = vs := by
  funext i
  unfold write
  split
  · rw [nth_read _ _ _ _ (by omega), Nat.add_sub_of_le (by omega)]
  rfl

structure Span where
  base : Addr
  len : Nat
  bytes : Bytes

def Span.covers (s : Span) (a : Addr) (n : Nat) : Bool :=
  s.base.toNat ≤ a.toNat && a.toNat + n ≤ s.base.toNat + s.len

def Span.offset (s : Span) (a : Addr) : Nat := a.toNat - s.base.toNat

def Span.read (s : Span) (a : Addr) (n : Nat) : BitVec (8 * n) :=
  Early.read s.bytes (s.offset a) n

def Span.set (s : Span) (a : Addr) (n : Nat) : Option (BitVec (8 * n)) → Span
  | none => s
  | some v => {s with bytes := write s.bytes (s.offset a) n v}

abbrev Memory := List Span

/-- Access one region. A failed bounds check cannot generate a transition.
The previous bytes are returned for both loads and stores. -/
def access (a : Addr) (n : Nat) (v : Option (BitVec (8 * n))) :
    Memory → Option (BitVec (8 * n) × Memory)
  | [] => none
  | s :: rest =>
    if s.covers a n then some (s.read a n, s.set a n v :: rest)
    else (access a n v rest).map fun (w, m') => (w, s :: m')

variable [platform : Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def Span.own (s : Span) : IProp GF := block s.base s.len s.bytes

def owns : Memory → IProp GF
  | [] => iprop(emp)
  | s :: rest => iprop(s.own ∗ owns rest)

theorem block_access (a : Addr) (size off n : Nat) (vs : Bytes) (v : BitVec (8 * n))
    (h : off + n ≤ size) :
    block (GF := GF) a size vs ⊢
      bytesPointsTo (a + BitVec.ofNat 64 off) n (DFrac.own 1) (read vs off n) ∗
      (bytesPointsTo (a + BitVec.ofNat 64 off) n (DFrac.own 1) v -∗ block a size (write vs off n v)) := by
  have hb (w : BitVec (8 * n)) : bytesPointsTo (GF := GF) (a + BitVec.ofNat 64 off) n (DFrac.own 1) w =
      block (a + BitVec.ofNat 64 off) n (nthByte w) := rfl
  rw [hb, hb]
  obtain ⟨tail, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_assoc]
  iintro H
  icases (block_split a off (n + tail) vs).1 $$ H with ⟨HL, HR⟩
  icases (block_split (a + BitVec.ofNat 64 off) n tail (fun j => vs (off + j))).1 $$ HR
    with ⟨HM, HR⟩
  isplitl [HM]
  · iapply (block_congr (xs := fun j => vs (off + j)) (ys := nthByte (read vs off n))
      (fun i hi => (nth_read vs off n i hi).symm))
    iexact HM
  iintro HM
  iapply (block_split a off (n + tail) (write vs off n v)).2
  isplitl [HL]
  · iapply (block_congr (xs := vs) (fun i hi => by simp [write, show ¬off ≤ i by omega]))
    iexact HL
  iapply (block_split (a + BitVec.ofNat 64 off) n tail (fun j => write vs off n v (off + j))).2
  isplitl [HM]
  · iapply (block_congr (xs := nthByte v) (fun i hi => by simp [write, hi]))
    iexact HM
  iapply (block_congr (xs := fun i => vs (off + (n + i)))
    (fun i _ => by simp [write, show ¬off + (n + i) < off + n by omega]))
  iexact HR

theorem Span.access (s : Span) (a : Addr) (n : Nat) (v : Option (BitVec (8 * n)))
    (h : s.covers a n = true) :
    s.own (GF := GF) ⊢ bytesPointsTo a n (DFrac.own 1) (s.read a n) ∗
      (bytesPointsTo a n (DFrac.own 1) (v.getD (s.read a n)) -∗ (s.set a n v).own) := by
  simp only [Span.covers, Bool.and_eq_true, decide_eq_true_eq] at h
  have ha : s.base + BitVec.ofNat 64 (s.offset a) = a := by
    apply BitVec.eq_of_toNat_eq
    simp [Span.offset]
    omega
  have hacc := block_access (GF := GF) s.base s.len (s.offset a) n s.bytes
    (v.getD (s.read a n)) (by unfold Span.offset; omega)
  rw [ha] at hacc
  cases v with
  | none =>
    simp only [Option.getD_none, Span.read, write_same] at hacc
    exact hacc
  | some v => exact hacc

theorem access_own {m m' : Memory} {a : Addr} {n : Nat} {w : BitVec (8 * n)}
    {v : Option (BitVec (8 * n))} (h : access a n v m = some (w, m')) :
    owns (GF := GF) m ⊢ bytesPointsTo a n (DFrac.own 1) w ∗
      (bytesPointsTo a n (DFrac.own 1) (v.getD w) -∗ owns m') := by
  induction m generalizing m' with
  | nil => contradiction
  | cons s rest ih =>
    rw [access] at h
    split at h
    · rename_i hc
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rw [owns, owns]
      iintro ⟨Hs, Hm⟩
      icases s.access a n v hc $$ Hs with ⟨Hw, Hclose⟩
      iframe Hw
      iintro Hv
      iframe Hm
      iapply Hclose $$ Hv
    · cases he : access a n v rest with
      | none => rw [he] at h; contradiction
      | some p =>
        obtain ⟨w', m''⟩ := p
        rw [he] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        rw [owns, owns]
        iintro ⟨Hs, Hm⟩
        icases ih he $$ Hm with ⟨Hw, Hclose⟩
        iframe Hw
        iintro Hv
        iframe Hs
        iapply Hclose $$ Hv

end M0.Early
