import M0.Memory.Allocator.Select
import M0.Memory.FrameMeta.Extrema.Layout
import M0.Runtime.Early.ByteRanges

/-! Read the shared EarlyBootInfo table through a caller's memory prefix.
The allocator and both frame-metadata passes use the same row encoding. -/

namespace M0.Runtime.Geometry.Scan
open MachCSL M0.Mapped M0.Early M0.Regions.Normalize M0.FrameMeta.Extrema
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536

/-- A stack prefix can be split differently by each caller. It suffices
to have access to the same table bytes after the prologue. -/
def TableAt (vs : Bytes) (m : Memory) : Prop :=
  ∀ (a : PAddr) (n off : Nat), a.toNat = (KA.highPA KA.earlyInfo).toNat + off → off+n ≤ 0x3040 →
    Report.Word m a n (read vs off n)

theorem TableAt.head {vs : Bytes} {rest : Memory} {len : Nat} (enough : 0x3040 ≤ len) :
    TableAt vs (⟨KA.highPA KA.earlyInfo,len,vs⟩ :: rest) := by
  intro a n off addr bound
  have hit : (Span.mk (KA.highPA KA.earlyInfo) len vs).covers a n = true := by
    simp only [Span.covers,Bool.and_eq_true,decide_eq_true_eq]; omega
  rw [Report.Word,Early.access,ite_eq_left hit]
  simp only [Span.read,Span.set,Span.offset,addr,Nat.add_sub_cancel_left]

/-- A disjoint span can precede the table in the memory list in either
physical order. Adjacent half-open intervals share no bytes. A zero-length
read at their common endpoint returns the empty bitvector in either span. -/
theorem TableAt.push {vs : Bytes} {rest : Memory} {base : PAddr} {len : Nat} {xs : Bytes}
    (sep : base.toNat + len ≤ (KA.highPA KA.earlyInfo).toNat ∨
           (KA.highPA KA.earlyInfo).toNat + 0x3040 ≤ base.toNat)
    (table : TableAt vs rest) : TableAt vs (⟨base,len,xs⟩ :: rest) := by
  intro a n off addr bound
  have h := table a n off addr bound
  rw [Report.Word] at h ⊢
  rw [Early.access]
  split
  · rename_i hit
    simp only [Span.covers,Bool.and_eq_true,decide_eq_true_eq] at hit
    obtain rfl : n = 0 := by omega
    rfl
  · rw [h]; rfl

private def covers (p : PAddr) (n off : Nat) :=
  Early.legal p n = true ∧ (physical p).toNat = (KA.highPA KA.earlyInfo).toNat + off ∧
    off+n ≤ 0x3040

private theorem slots : ∀ i : Fin 512,
    covers (cursor i.val) 1 (0x48 + 24 * i.val) ∧
    covers (cursor i.val - 16) 8 (0x38 + 24 * i.val) ∧
    covers (cursor i.val - 8) 8 (0x40 + 24 * i.val) := by
  unfold covers
  decide +kernel

private theorem project_before (ys : List Region) (off : Nat) (xs : Bytes) (k : Nat)
    (h : k < off) : Allocator.project xs off ys k = xs k := by
  induction ys generalizing xs off with
  | nil => rfl
  | cons y ys ih =>
    rw [Allocator.project,ih _ _ (by omega)]
    unfold Region.put
    repeat rw [write,ite_eq_right (by omega)]

private theorem project_row (rs : List Region) (xs : Bytes) (off j : Nat) (hj : j < rs.length) :
    rs[j].atOffset (Allocator.project xs off rs) (off + j*24) := by
  induction rs generalizing xs off j with
  | nil => contradiction
  | cons y ys ih =>
    cases j with
    | succ j =>
      rw [Allocator.project,List.getElem_cons_succ,show off + (j+1)*24 = off + 24 + j*24 by omega]
      exact ih _ _ _ (Nat.lt_of_succ_lt_succ hj)
    | zero =>
      rw [List.getElem_cons_zero,Nat.zero_mul,Nat.add_zero,Allocator.project]
      have same (k : Nat) (hk : k+8 ≤ off+24) :
          read (Allocator.project (y.put xs off) (off+24) ys) k 8 = read (y.put xs off) k 8 := by
        apply read_congr
        intro i _ hi
        exact project_before _ _ _ _ (by omega)
      rw [Region.atOffset,same _ (by omega),same _ (by omega),project_before _ _ _ _ (by omega)]
      simp (disch := omega) only [Region.put,readDisjoint,readBack]
      rw [write,ite_eq_left (by omega),Nat.sub_self]
      simp [nthByte]

private theorem seeded (rs : List Region) (xs : Bytes) (fits : rs.length ≤ 512)
    (j : Nat) (hj : j < rs.length) :
    rs[j].atOffset (Allocator.seedFor rs xs) (0x38+24*j) := by
  have row := project_row rs xs 0x38 j hj
  rw [Nat.mul_comm j] at row
  simp (disch := omega) only [Region.atOffset,Allocator.seedFor,readDisjoint]
  exact ⟨row.1,row.2.1,by rw [write,ite_eq_right (by omega)]; exact row.2.2⟩

private theorem readRows {m : Memory} {vs : Bytes} (h : TableAt vs m)
    (i : Nat) (rs : List Region) (fits : i+rs.length ≤ 512)
    (rows : ∀ j (hj : j < rs.length), rs[j].atOffset vs (0x38+24*(i+j))) :
    Rows bootMachine.ram m (cursor i) rs := by
  have get {p : PAddr} {k off : Nat} (ok : covers p k off) :
      Field bootMachine.ram m p k (read vs off k) := ⟨ok.1,h _ _ _ ok.2.1 ok.2.2⟩
  induction rs generalizing i with
  | nil => trivial
  | cons x rest ih =>
    simp only [List.length_cons] at fits
    have ok := slots ⟨i,by omega⟩
    have row := rows 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero, Region.atOffset,
      show 0x38 + 24 * i + 8 = 0x40 + 24 * i by omega,
      show 0x38 + 24 * i + 16 = 0x48 + 24 * i by omega] at row
    have byte : read vs (0x48+24 * i) 1 = x.tag := by
      apply bv_eq_of_bytes (n := 1)
      intro j hj
      obtain rfl : j = 0 := by omega
      rw [nth_read _ _ _ _ (by decide),Nat.add_zero,row.2.2]
      simp [nthByte]
    refine ⟨⟨byte ▸ get ok.1,row.1 ▸ get ok.2.1,row.2.1 ▸ get ok.2.2⟩,?_⟩
    rw [← cursor_succ]
    apply ih _ (by omega)
    intro j hj
    have hr := rows (j+1) (by simpa using hj)
    rw [List.getElem_cons_succ,show i+(j+1) = i+1+j by omega] at hr
    exact hr

theorem TableAt.rows {m : Memory} {vs : Bytes} {rs : List Region}
    (h : TableAt (Allocator.seedFor rs vs) m) (fits : rs.length ≤ 512) :
    Rows bootMachine.ram m (cursor 0) rs := by
  apply readRows h 0 rs (by omega)
  simpa only [Nat.zero_add] using seeded rs vs fits

end M0.Runtime.Geometry.Scan
