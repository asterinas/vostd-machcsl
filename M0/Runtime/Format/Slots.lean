import M0.DeviceTree.Node.Utf8

/-! A contiguous run of saved RV64 registers counted downwards from any
offset in the caller's stack span. -/
namespace M0.Runtime.Format.Spill
open MachCSL M0.Early M0.Mapped

def slot (top i : Nat) := top - 8 - 8 * i

def pushAll (top : Nat) (r : RegMap) (xs : Bytes) (rs : List (BitVec 5)) (i : Nat) :=
  (rs.zipIdx i).foldl (fun st item => write st (slot top item.2) 8 (r.get item.1)) xs

variable {top : Nat}

theorem outside (r : RegMap) (xs : Bytes) (rs : List (BitVec 5)) (i k : Nat)
    (bound : 8 * (i + rs.length) ≤ top) (apart : k < top - 8 * (i + rs.length) ∨ top - 8 * i ≤ k) :
    pushAll top r xs rs i k = xs k := by
  induction rs generalizing i xs with
  | nil => rfl
  | cons a rs ih =>
    simp only [List.length_cons] at bound apart
    simp only [pushAll,List.zipIdx_cons,List.foldl_cons]
    rw [← pushAll,ih _ _ (by omega) (by omega)]
    rw [write,ite_eq_right (by unfold slot; omega)]

theorem restore (r : RegMap) (xs : Bytes) (rs : List (BitVec 5)) (i j : Nat)
    (bound : 8 * (i + rs.length) ≤ top) (hj : j < rs.length) :
    read (pushAll top r xs rs i) (slot top (i+j)) 8 = r.get rs[j] := by
  induction rs generalizing i j xs with
  | nil => contradiction
  | cons a rs ih =>
    simp only [List.length_cons] at bound hj
    simp only [pushAll,List.zipIdx_cons,List.foldl_cons]
    rw [← pushAll]
    cases j with
    | zero =>
      rw [List.getElem_cons_zero,Nat.add_zero]
      refine Eq.trans ?_ (Node.read_write xs (slot top i) (r.get a))
      apply bv_eq_of_bytes (n := 8)
      intro j hj
      rw [nth_read _ _ _ _ hj,nth_read _ _ _ _ hj]
      exact outside r _ rs (i+1) (slot top i + j) (by omega) (by unfold slot; omega)
    | succ j =>
      rw [List.getElem_cons_succ,show i + j.succ = i+1+j by omega]
      exact ih _ _ _ (by omega) (by omega)

end M0.Runtime.Format.Spill
