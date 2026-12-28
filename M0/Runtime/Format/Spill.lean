import M0.Runtime.Format.Entry
import M0.DeviceTree.Node.Utf8

/-! Exact bounds and contents of the stack area written by the formatter. -/
namespace M0.Runtime.Format
open MachCSL LeanRV64D M0.Early M0.Mapped FrameMeta

set_option maxHeartbeats 2400000
set_option maxRecDepth 32768

def slot (i : Nat) := 0x3d78 - 8 * i

def pushAll (r : RegMap) (xs : Bytes) (rs : List (BitVec 5)) (i : Nat) :=
  (rs.zipIdx i).foldl (fun st item => write st (slot item.2) 8 (r.get item.1)) xs

theorem outside (r : RegMap) (xs : Bytes) (rs : List (BitVec 5)) (i k : Nat)
    (bound : 8 * (i + rs.length) ≤ 0x3d80) (apart : k < 0x3d80 - 8 * (i + rs.length) ∨ 0x3d80 - 8 * i ≤ k) :
    pushAll r xs rs i k = xs k := by
  induction rs generalizing i xs with
  | nil => rfl
  | cons a rs ih =>
    simp only [List.length_cons] at bound apart
    simp only [pushAll,List.zipIdx_cons,List.foldl_cons]
    rw [← pushAll,ih _ _ (by omega) (by omega)]
    rw [write,ite_eq_right (by unfold slot; omega)]

theorem restore (r : RegMap) (xs : Bytes) (rs : List (BitVec 5)) (i j : Nat)
    (bound : 8 * (i + rs.length) ≤ 0x3d80) (hj : j < rs.length) :
    read (pushAll r xs rs i) (slot (i+j)) 8 = r.get rs[j] := by
  induction rs generalizing i j xs with
  | nil => contradiction
  | cons a rs ih =>
    simp only [List.length_cons] at bound hj
    simp only [pushAll,List.zipIdx_cons,List.foldl_cons]
    rw [← pushAll]
    cases j with
    | zero =>
      rw [List.getElem_cons_zero,Nat.add_zero]
      refine Eq.trans ?_ (Node.read_write xs (slot i) (r.get a))
      apply bv_eq_of_bytes (n := 8)
      intro j hj
      rw [nth_read _ _ _ _ hj,nth_read _ _ _ _ hj]
      exact outside r _ rs (i+1) (slot i + j) (by omega) (by unfold slot; omega)
    | succ j =>
      rw [List.getElem_cons_succ,show i + j.succ = i+1+j by omega]
      exact ih _ _ _ (by omega) (by omega)

theorem saved_word (r : RegMap) (xs : Bytes) (j : Nat) (hj : j < saved.length) :
    read (spill r xs) (slot j) 8 = r.get saved[j] := by
  have h := restore r xs saved 0 j (by decide) hj
  rw [Nat.zero_add] at h
  exact h

theorem untouched (r : RegMap) (xs : Bytes) (k : Nat) (h : k < 0x3d28 ∨ 0x3d80 ≤ k) :
    spill r xs k = xs k :=
  outside r xs saved 0 k (by decide) h

end M0.Runtime.Format
