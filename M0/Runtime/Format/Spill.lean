import M0.Runtime.Format.Entry
import M0.Runtime.Format.Slots

/-! Exact bounds and contents of the stack area written by the formatter. -/
namespace M0.Runtime.Format
open MachCSL LeanRV64D M0.Early M0.Mapped FrameMeta

set_option maxHeartbeats 2400000
set_option maxRecDepth 32768

def slot (i : Nat) := Spill.slot 0x3d80 i

def pushAll (r : RegMap) (xs : Bytes) (rs : List (BitVec 5)) (i : Nat) :=
  Spill.pushAll 0x3d80 r xs rs i

theorem outside (r : RegMap) (xs : Bytes) (rs : List (BitVec 5)) (i k : Nat)
    (bound : 8 * (i + rs.length) ≤ 0x3d80) (apart : k < 0x3d80 - 8 * (i + rs.length) ∨ 0x3d80 - 8 * i ≤ k) :
    pushAll r xs rs i k = xs k := Spill.outside r xs rs i k bound apart

theorem restore (r : RegMap) (xs : Bytes) (rs : List (BitVec 5)) (i j : Nat)
    (bound : 8 * (i + rs.length) ≤ 0x3d80) (hj : j < rs.length) :
    read (pushAll r xs rs i) (slot (i+j)) 8 = r.get rs[j] := Spill.restore r xs rs i j bound hj

theorem saved_word (r : RegMap) (xs : Bytes) (j : Nat) (hj : j < saved.length)
    (d : LogFrame := .metadata) :
    read (spill r xs d) (Spill.slot d.top j) 8 = r.get saved[j] := by
  have h := Spill.restore (top := d.top) r xs saved 0 j (by cases d <;> decide +kernel) hj
  rw [Nat.zero_add] at h
  exact h

theorem untouchedAt (d : LogFrame) (r : RegMap) (xs : Bytes) (k : Nat)
    (h : k < d.top - 88 ∨ d.top ≤ k) : spill r xs d k = xs k :=
  Spill.outside (top := d.top) r xs saved 0 k (by cases d <;> decide +kernel) (by
    rw [show 8 * (0 + saved.length) = 88 by decide, Nat.mul_zero, Nat.sub_zero]
    exact h)

theorem untouched (r : RegMap) (xs : Bytes) (k : Nat) (h : k < 0x3d28 ∨ 0x3d80 ≤ k) :
    (spill r xs) k = xs k :=
  untouchedAt .metadata r xs k h

end M0.Runtime.Format
