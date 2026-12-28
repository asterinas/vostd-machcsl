import M0.Boot.Firmware.ResetSeed

/-! A 92-byte RV64 firmware image with two configurable instructions. Every instruction is a base
instruction decoded by the Sail decoders. The handler lives separately at
`vector`. No memory accesses are required before the supervisor entry. -/

namespace M0.Reset
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

private def csrw (csr : BitVec 12) : Op :=
  .explicit (.CSRReg (csr, .Regidx 5, .Regidx 0, .CSRRW))

def trapRows : List Row := [
  base 0x00000297 (.auipc 5 0),
  base 0x10028293 (.addi 5 5 0x100),
  base 0x30529073 (csrw 0x305) ]

def pmpRows : List Row := [
  base 0xfff00293 (.addi 5 0 0xfff),
  base 0x00a2d293 (.srli 5 5 10),
  base 0x3b029073 (csrw 0x3b0),
  base 0x00f00293 (.addi 5 0 15),
  base 0x3a029073 (csrw 0x3a0) ]

def configRows : List Row := [
  base 0x00500293 (.addi 5 0 5),
  base 0x03d29293 (.slli 5 5 61),
  base 0x30a29073 (csrw 0x30a),
  base 0x00000293 (.addi 5 0 0),
  base 0x18029073 (csrw 0x180),
  base 0x00100293 (.addi 5 0 1),
  base 0x00b29293 (.slli 5 5 11),
  base 0x30029073 (csrw 0x300),
  base 0x00200297 (.auipc 5 0x200),
  base 0xfc028293 (.addi 5 5 0xfc0),
  base 0x34129073 (csrw 0x341) ]

/-- The two variable words carry the actual decoded operations. Only the
small reset stub needs immediates of these widths. -/
structure Args where
  hartImm : BitVec 12
  upper : BitVec 20
  hartRow : Row
  highRow : Row
  hartOp : hartRow.op = .addi 10 0 hartImm
  highOp : highRow.op = .auipc 11 upper
  hartBase : hartRow.rvc = false
  highBase : highRow.rvc = false

def Args.hid (a : Args) : Addr := a.hartImm.signExtend 64
def Args.blob (a : Args) : Addr :=
  0x80000050 + BitVec.signExtend 64 (a.upper ++ 0#12) + BitVec.signExtend 64 0xfb0#12

def reference : Args :=
  ⟨0, 0x7e00, base 0x00000513 (.addi 10 0 0), base 0x07e00597 (.auipc 11 0x7e00),
    rfl, rfl, rfl, rfl⟩

def Args.hartRows (a : Args) : List Row := [a.hartRow]

def Args.dtbRows (a : Args) : List Row := [
  a.highRow,
  base 0xfb058593 (.addi 11 11 0xfb0) ]

def retRow : Row := base 0x30200073 (.explicit (.MRET ()))

def Args.rows (a : Args) : List Row :=
  trapRows ++ pmpRows ++ configRows ++ a.hartRows ++ a.dtbRows ++ [retRow]

def Args.program (a : Args) : List (BitVec 32) := a.rows.map MachCSL.Binary.Row.word

abbrev rows := reference.rows
abbrev program := reference.program

theorem length (a : Args) : a.program.length = 23 := rfl

variable [platform : Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

def words (a : Addr) : List (BitVec 32) → IProp GF
  | [] => iprop(emp)
  | w :: ws => iprop(imgBytes a 4 w ∗ words (a + 4) ws)

def code (a : Addr) (rs : List Row) : IProp GF := words a (rs.map MachCSL.Binary.Row.word)

theorem words_append (a : Addr) (xs ys : List (BitVec 32)) :
    words a (xs ++ ys) ⊣⊢@{IProp GF}
      words a xs ∗ words (a + BitVec.ofNat 64 (4 * xs.length)) ys := by
  induction xs generalizing a with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.mul_zero,
      BitVec.add_zero, words]
    exact emp_sep.symm
  | cons x xs ih =>
    simp only [List.cons_append, words, List.length_cons]
    rw [show a + BitVec.ofNat 64 (4 * (xs.length + 1)) =
        a + 4 + BitVec.ofNat 64 (4 * xs.length) from by
      simp only [Nat.mul_add, Nat.mul_one, BitVec.ofNat_add, BitVec.add_assoc]
      rw [BitVec.add_comm (BitVec.ofNat 64 (4 * xs.length))]
      rfl]
    constructor
    · exact BI.Entails.trans (sep_mono_right (ih (a + 4)).1) sep_assoc.2
    · exact BI.Entails.trans sep_assoc.1 (sep_mono_right (ih (a + 4)).2)

end M0.Reset
