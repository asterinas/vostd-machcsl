import M0.DeviceTree.Chosen

/-! Decode the mixed-width loads from the published FDT record and
justify the unsigned bounds check in Fdt::chosen for any accepted tree. -/

namespace M0.Runtime
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare

set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

namespace Input

theorem tableBounds {m : MachineConfig} {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input m dt pa fw) :
    (40 ≤ Fdt.word dt 8 ∧ Fdt.word dt 8 % 4 = 0 ∧
      Fdt.word dt 8 + Fdt.word dt 36 ≤ dt.size) ∧
    Fdt.word dt 12 + Fdt.word dt 32 ≤ dt.size := by
  obtain ⟨_, ht, _⟩ := Option.bind_eq_some_iff.mp i.decoded
  obtain ⟨_, hh, _⟩ := Option.bind_eq_some_iff.mp ht
  unfold Fdt.header at hh
  obtain ⟨_, _, hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨_, _, hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨_, hh, _⟩ := Option.bind_eq_some_iff.mp hh
  simp only [guard, Pure.pure] at hh
  split at hh <;> try contradiction
  rename_i h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨by omega, h.2⟩

theorem structureBounds {m : MachineConfig} {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input m dt pa fw) :
    40 ≤ Fdt.word dt 8 ∧ Fdt.word dt 8 % 4 = 0 ∧
    Fdt.word dt 8 + Fdt.word dt 36 ≤ dt.size :=
  i.tableBounds.1

end Input

namespace Find

def raw (pa : PAddr) (dt : File) : Bytes :=
  fun j => nthByte (n := 8) (Input.record pa dt (j / 8)) (j % 8)

def start (pa : PAddr) (dt : File) : Addr := BitVec.setWidth 64 (read (raw pa dt) 24 4)
def length (pa : PAddr) (dt : File) : Addr := BitVec.setWidth 64 (read (raw pa dt) 52 4)
def size (pa : PAddr) (dt : File) : Addr := read (raw pa dt) 8 8
def base (pa : PAddr) (dt : File) : Addr := read (raw pa dt) 0 8

theorem load64 (pa : PAddr) (dt : File) (i : Nat) :
    read (raw pa dt) (8 * i) 8 = Input.record pa dt i := by
  apply bv_eq_of_bytes (n := 8)
  intro j hj
  rw [nth_read _ _ _ _ hj, raw, show (8 * i + j)/8 = i by omega, show (8 * i + j)%8 = j by omega]

theorem loadStart (pa : PAddr) (dt : File) :
    read (raw pa dt) 24 4 = Rust.Fdt.word (Dtb.byte dt) 2 := by
  apply bv_eq_of_bytes (n := 4)
  intro j hj
  rw [nth_read _ _ _ _ hj, raw, show (24 + j)/8 = 3 by omega, show (24 + j)%8 = j by omega]
  change nthByte (n := 8) (Rust.Fdt.word (Dtb.byte dt) 3 ++ Rust.Fdt.word (Dtb.byte dt) 2) j = _
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  simp only [nthByte, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and,
    BitVec.getLsbD_append, ite_eq_left (show 8 * j + b < 32 by omega)]

theorem loadLength (pa : PAddr) (dt : File) :
    read (raw pa dt) 52 4 = Rust.Fdt.word (Dtb.byte dt) 9 := by
  apply bv_eq_of_bytes (n := 4)
  intro j hj
  rw [nth_read _ _ _ _ hj, raw, show (52 + j)/8 = 6 by omega, show (52 + j)%8 = 4 + j by omega]
  change nthByte (n := 8) (Rust.Fdt.word (Dtb.byte dt) 9 ++ Rust.Fdt.word (Dtb.byte dt) 8) (4 + j) = _
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  simp only [nthByte, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and,
    BitVec.getLsbD_append, ite_eq_right (show ¬ 8 * (4 + j) + b < 32 by omega),
    show 8 * (4 + j) + b-32 = 8 * j + b by omega]

theorem start_eq (pa : PAddr) (dt : File) : (start pa dt).toNat = Fdt.word dt 8 := by
  rw [start, loadStart, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega), headerWord]

theorem length_eq (pa : PAddr) (dt : File) : (length pa dt).toNat = Fdt.word dt 36 := by
  rw [length, loadLength, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega), headerWord]

theorem base_eq (pa : PAddr) (dt : File) : base pa dt = Rust.linearVA pa :=
  load64 pa dt 0

theorem within {m : MachineConfig} {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input m dt pa fw) :
    bcond .BLTU (size pa dt) (applyWord (· + ·) (length pa dt) (start pa dt)) = false := by
  have bound := i.structureBounds.2.2
  have total : (size pa dt).toNat = dt.size := by
    have h := congrArg BitVec.toNat (load64 pa dt 1)
    change (size pa dt).toNat = (BitVec.setWidth 64 (Rust.Fdt.word (Dtb.byte dt) 1)).toNat at h
    rw [h, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega), i.header.2]
  rw [bcond, applyWord_eq, BitVec.ult, BitVec.toNat_add, length_eq, start_eq, total]
  simp only [decide_eq_false_iff_not]
  omega

end Find
end M0.Runtime
