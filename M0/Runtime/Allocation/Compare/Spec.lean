import M0.Runtime.Allocation.CountCompare
import M0.DeviceTree.Ascii.Text

/-! Contract for the linked bytewise memcmp. A mismatch is justified
by the equal prefix and just the first differing byte, without any
readability premise for the unexamined suffix. -/
namespace M0.Runtime.Allocation.Processors.Compare
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Report

set_option maxHeartbeats 2600000
set_option maxRecDepth 32768

def delta (x y : BitVec 8) : PAddr := Load.lbu.extend x - Load.lbu.extend y

def narrowed (z : PAddr) : PAddr := BitVec.signExtend 64 (BitVec.extractLsb' 0 32 z)

def Equal (b : BootConfig) (m : Memory) : PAddr → PAddr → Nat → Prop
  | _,_,0 => True
  | a,d,n+1 => (∃ x, Byte b m a x ∧ Byte b m d x) ∧ Equal b m (a+1) (d+1) n

/-- The indices after the two pointers are the requested byte count,
the blocks after the initial zero-length test and the returned word. -/
inductive Scan (b : BootConfig) (m : Memory) : PAddr → PAddr → Nat → Nat → PAddr → Prop where
  | done {a d} : Scan b m a d 0 1 0
  | diff {a d n x y} (left : Byte b m a x) (right : Byte b m d y) (neq : x ≠ y) :
      Scan b m a d (n+1) 2 (delta x y)
  | same {a d n k z x} (left : Byte b m a x) (right : Byte b m d x)
      (tail : Scan b m (a+1) (d+1) n k z) : Scan b m a d (n+1) (2+k) z

def Preserved (r t : RegMap) := ∀ i : Reg, i.toNat < 10 ∨ 14 < i.toNat → t.get i = r.get i

variable {b : BootConfig} {m : Memory} {a d : PAddr} {n len : Nat} {x y : BitVec 8}

theorem Equal.scan (same : Equal b m a d n) : Scan b m a d n (2*n+1) 0 := by
  induction n generalizing a d with
  | zero => exact .done
  | succ n ih =>
    obtain ⟨⟨_,l,r⟩,rest⟩ := same
    rw [show 2*n.succ+1 = 2+(2*n+1) by omega]
    exact .same l r (ih rest)

theorem Equal.mismatch (same : Equal b m a d n)
    (left : Byte b m (a+Ascii.idx n) x) (right : Byte b m (d+Ascii.idx n) y)
    (neq : x ≠ y) (early : n < len) : Scan b m a d len (2*n+2) (delta x y) := by
  induction n generalizing a d len with
  | zero =>
    cases len with
    | zero => omega
    | succ _ =>
      simp [Ascii.idx] at left right
      exact .diff left right neq
  | succ n ih =>
    obtain ⟨⟨_,l,r⟩,rest⟩ := same
    have shift (v : PAddr) : v + 1 + Ascii.idx n = v + Ascii.idx (n+1) := by
      rw [Nat.add_comm n 1,Ascii.idx,Ascii.idx,BitVec.ofNat_add,BitVec.add_assoc]
      rfl
    rw [show 2*n.succ+2 = 2+(2*n+2) by omega]
    cases len with
    | zero => omega
    | succ _ => exact .same l r (ih rest (by rw [shift]; exact left) (by rw [shift]; exact right) (by omega))

theorem delta_nonzero (neq : x ≠ y) : narrowed (delta x y) ≠ 0 := by
  intro eq
  have low := congrArg (BitVec.extractLsb' 0 8) eq
  apply neq
  apply BitVec.eq_of_toNat_eq
  have h : (BitVec.extractLsb' 0 8 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.setWidth 64 x - BitVec.setWidth 64 y)))).toNat = 0 := congrArg BitVec.toNat low
  simp only [BitVec.extractLsb'_toNat,BitVec.toNat_signExtend,
    BitVec.toNat_sub,BitVec.toNat_setWidth,Nat.shiftRight_zero,Nat.reducePow] at h
  split at h <;> omega

end M0.Runtime.Allocation.Processors.Compare
