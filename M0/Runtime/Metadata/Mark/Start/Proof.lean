import M0.Code.Advance
import M0.Runtime.Metadata.Mark.Start.Spec
import M0.Runtime.Metadata.Steps
import M0.Code.Project

namespace M0.Runtime.Metadata.Mark.Start
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare M0.Regions.Normalize Allocation Borrow
open PadIntegral (literal core branch load Read)

set_option maxHeartbeats 2200000
set_option maxRecDepth 65536

private def filledOps := rv_ops% filled
private def emptyOps := rv_ops% empty
private def readOps := rv_ops% body

def checked (r : RegMap) := ((r.set 10 (KA.earlyInfo+0x3000)).set 11 2).set 12 2

variable {rs : List Region} {s : State}

theorem flag (high : Bool) (ready : Ready rs s) :
    Early.run (entry high) s (header high) imageBank =
      some (countPC,⟨checked s.regs,s.mem⟩) := by
  have addr : 0x3000 + s.regs.get 8 = KA.earlyInfo+0x3000 := by rw [ready.base,BitVec.add_comm]
  have flag : Read imageBank s.mem (KA.earlyInfo+0x3070) 1 2 :=
    ⟨by decide +kernel,ready.table.once⟩
  cases high
  · apply Instruction.link (ops := emptyOps) (by kernel_rfl)
    unfold emptyOps
    erw [core 10 0x3000,Segment.add (KA.earlyInfo+0x3000) (by exact addr),RegMap.set_set_same,load (op := .lb) (x := 2) flag,literal 2]
    kernel_rfl
  apply Instruction.link (ops := filledOps) (by kernel_rfl)
  unfold filledOps
  erw [core 10 0x3000,Segment.add (KA.earlyInfo+0x3000) (by exact addr),RegMap.set_set_same,load (op := .lb) (x := 2) flag,literal 2]
  kernel_rfl

private theorem scale (n : Nat) (h : n ≤ capacity) :
    let x := BitVec.ofNat 64 n
    (x <<< 4) + (x <<< 3) = BitVec.ofNat 64 (24*n) := by
  change n ≤ 512 at h
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq,
    Nat.reducePow,Nat.mod_eq_of_lt (show n < 18446744073709551616 by omega)]
  omega

def result (r : RegMap) (n : Nat) : RegMap :=
  let x := BitVec.ofNat 64 n
  let a := (((checked r).set 11 x).set 10 513).set 10 0
  let b := ((a.set 12 (x <<< 3)).set 11 (x <<< 4)).set 11 (BitVec.ofNat 64 (24*n))
  let c := (b.set 12 (PcRel.upper (rv_next% Scan.donePC [14]) jumpBase)).set 11 (BitVec.ofNat 64 (24*n)+r.get 8)
  let z := ((c.set 18 jumpBase).set 21 (cursor n)).set 8 (KA.earlyInfo+0x38)
  (z.set 19 6).set 20 0x4b

theorem run (high : Bool) (ready : Ready rs s) :
    ∃ t, Early.run (entry high) s (sites high) imageBank =
      some (loopPC,t) ∧ Post s t rs.length := by
  have hn : 0 < rs.length := List.length_pos_iff.mpr ready.nonempty
  have bound : rs.length ≤ 512 := ready.table.fits
  let count := BitVec.ofNat 64 rs.length
  have len : count.toNat = rs.length := Nat.mod_eq_of_lt (by omega)
  have short : bcond .BGEU count 513 = false := by
    simp only [bcond,BitVec.ult,len,show (513 : PAddr).toNat = 513 from rfl]
    simp [show rs.length < 513 by omega]
  have nonzero : bcond .BEQ count 0 = false := by
    simp only [bcond,beq_eq_false_iff_ne]
    intro h
    rw [h] at len
    change 0 = rs.length at len
    omega
  have word : Read imageBank s.mem (KA.earlyInfo+0x3038) 8 count :=
    ⟨by decide +kernel,ready.table.entries.1⟩
  let size := BitVec.ofNat 64 (24*rs.length)
  have endp : size + s.regs.get 8 + 0x38 = cursor rs.length := by
    rw [ready.base,cursor,BitVec.add_comm size,BitVec.add_assoc,BitVec.add_comm size,← BitVec.add_assoc]
  unfold sites
  refine ⟨⟨result s.regs rs.length,s.mem⟩,run_chain (flag high ready) ?_,?_⟩
  · apply Instruction.link (ops := readOps) (by kernel_rfl)
    unfold readOps
    erw [load (op := .ld) (x := count) word,literal 513,
      branch (dest := (rv_next% Scan.donePC [252])) false (by decide +kernel) (by exact short) (by kernel_rfl),
      branch (dest := exitPC) false (by decide +kernel) (by exact nonzero) (by kernel_rfl),
      literal 0,Segment.shl (count <<< 3),Segment.shl (count <<< 4),
      Segment.add size (by exact scale _ ready.table.fits),core 12 (PcRel.upper (rv_next% Scan.donePC [14]) jumpBase),
      Segment.add (size+s.regs.get 8),core 18 jumpBase,Steps.addi (cursor rs.length) (by exact endp),
      Steps.addi (KA.earlyInfo+0x38) (by exact congrArg (·+0x38) ready.base),literal 6,literal 0x4b,
      Steps.jump loopPC]
    rfl
  exact ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩

end M0.Runtime.Metadata.Mark.Start
