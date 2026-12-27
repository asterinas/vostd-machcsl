import M0.Runtime.Reloc.Family.Layout

/-! Update big-endian DTB fields in the packed little-endian file.
All offsets are byte offsets, including fields that cross a chunk boundary. -/

namespace M0.Runtime.Reloc.Family
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace Edit
open MachCSL.Binary

private def patch (x k v : Nat) : Nat :=
  x ^^^ ((((x >>> (8 * k)) ^^^ v) % 2^8) <<< (8 * k))

private theorem extract (x k i v : Nat) :
    (patch x k v >>> (8 * i)) % 256 =
      if i = k then v % 256 else (x >>> (8 * i)) % 256 := by
  rw [show 256 = 2^8 by rfl]
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases e : i = k
  · subst i
    simp only [ite_true,patch,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_xor,
      Nat.testBit_shiftLeft,Nat.add_sub_cancel_left]
    by_cases h : j < 8 <;> simp [h]
  · rw [ite_eq_right e]
    simp only [patch,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_xor,
      Nat.testBit_shiftLeft]
    by_cases h : j < 8
    · by_cases p : 8 * k ≤ 8 * i+j
      · have ne : ¬8 * i+j-8 * k < 8 := by omega
        simp [ne]
      · simp [p]
    · simp [h]

def put (dt : File) (pos v : Nat) : File :=
  let i := pos / chunkSize
  let x := dt.chunks[i]?.getD 0
  {dt with chunks := dt.chunks.set i (patch x (pos % chunkSize) v)}

def packed (dt : File) := dt.size ≤ dt.chunks.length * chunkSize

theorem read_put (dt : File) (pos v : Nat) (hp : packed dt) (inside : pos < dt.size) :
    (put dt pos v).byte pos = v % 256 := by
  have bound : pos / chunkSize < dt.chunks.length :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < chunkSize)).mpr (Nat.lt_of_lt_of_le inside hp)
  simp only [put,Binary.File.byte,ite_eq_left inside,List.getElem?_set,ite_true,
    ite_eq_left bound,Option.getD_some,extract]

theorem other (dt : File) (pos v j : Nat) (ne : j ≠ pos) :
    (put dt pos v).byte j = dt.byte j := by
  simp only [put,Binary.File.byte,List.getElem?_set]
  by_cases same : pos / chunkSize = j / chunkSize
  · have diff : j % chunkSize ≠ pos % chunkSize := by
      intro eq
      have a := Nat.mod_add_div j chunkSize
      rw [eq,← same,Nat.mod_add_div] at a
      exact ne a.symm
    by_cases bound : pos / chunkSize < dt.chunks.length
    · simp only [ite_true,ite_eq_left bound,Option.getD_some,extract,ite_eq_right diff,
        ← same]
    · have missing := List.getElem?_eq_none (Nat.le_of_not_gt bound)
      simp only [ite_true,ite_eq_right bound,← same,missing]
  · simp only [ite_eq_right same]

/-- Write the low n bytes of v, most significant byte first. -/
def write (dt : File) (pos : Nat) : Nat → Nat → File
  | 0, _ => dt
  | n+1, v => put (write dt pos n (v / 256)) (pos+n) v

theorem size (dt : File) (pos n v : Nat) : (write dt pos n v).size = dt.size := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => exact ih _

theorem packed_write {dt : File} (hp : packed dt) (pos n v : Nat) : packed (write dt pos n v) := by
  induction n generalizing v with
  | zero => exact hp
  | succ n ih =>
    simp only [write,packed,put,List.length_set]
    exact ih _

theorem outside (dt : File) (pos n v j : Nat) (out : j < pos ∨ pos+n ≤ j) :
    (write dt pos n v).byte j = dt.byte j := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => rw [write,other _ _ _ _ (by omega),ih _ (by omega)]

theorem be_eq {d e : File} {pos n : Nat} (eq : ∀ j < n, d.byte (pos+j) = e.byte (pos+j)) :
    Fdt.be d pos n = Fdt.be e pos n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Fdt.be,Fdt.be,ih (fun j hj => eq j (by omega)),eq n (by omega)]

theorem read_write {dt : File} (hp : packed dt) (pos n v : Nat) (bound : pos+n ≤ dt.size)
    (fits : v < 256^n) : Fdt.be (write dt pos n v) pos n = v := by
  induction n generalizing v with
  | zero => simp only [Nat.pow_zero] at fits; rw [Fdt.be]; omega
  | succ n ih =>
    have small : v / 256 < 256^n := (Nat.div_lt_iff_lt_mul (by decide)).mpr
      (by rwa [Nat.pow_succ] at fits)
    rw [write,Fdt.be,read_put _ _ _ (packed_write hp _ _ _) (by rw [size]; omega),
      be_eq (e := write dt pos n (v / 256)) (fun j hj => other _ _ _ _ (by omega)),
      ih _ (by omega) small,Nat.div_add_mod]

end Edit
end M0.Runtime.Reloc.Family
