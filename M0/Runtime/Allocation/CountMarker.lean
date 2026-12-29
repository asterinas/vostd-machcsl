import M0.Code.Advance
import M0.Runtime.Allocation.CountName

/-! Execute the byte-search loop on the prefix cpu@. The address and
remaining length are symbolic. The suffix need not be interpreted. -/

namespace M0.Runtime.Allocation.Processors.Name
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Blocks M0.Runtime.Report

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

def atByte (r : RegMap) (x : BitVec 8) := r.set 13 (Load.lbu.extend x)
def nextByte (r : RegMap) (x : BitVec 8) :=
  ((atByte r x).set 10 (r.get 10 + 0xffffffffffffffff)).set 11 (r.get 11 + 1)
def afterCpu (r : RegMap) := nextByte (nextByte (nextByte r 99) 112) 117
def marked (r : RegMap) := atByte (afterCpu r) 64

variable {b : BootConfig} {r : RegMap} {m : Memory} {a len : PAddr} {x : BitVec 8}

theorem byte (h : Byte b m (r.get 11) x) :
    program.step b.ram scanPC ⟨r,m⟩ =
      suffixRun processorCount_at67 1 b.ram ((rv_next% scanPC [1]),⟨atByte r x,m⟩) := by
  have eq : program.step b.ram scanPC ⟨r,m⟩ =
      (Act.run scanPC (rv_next% scanPC [1]) ⟨r,m⟩ (.load .lbu 13 11 0) b.ram).bind
        (suffixRun processorCount_at67 1 b.ram) := by kernel_rfl
  rw [eq,load (op := .lbu) (r := r) (d := 13) (rs := 11) (k := 0)
    (BitVec.add_zero _) rfl h.legal h.read (by decide),Option.bind_some]
  rfl

private theorem again (r : RegMap) (m : Memory) (bank : RamBank) (ne : r.get 12 ≠ r.get 10) :
    Act.run (rv_next% scanPC [4]) (rv_next% scanPC [5]) ⟨r,m⟩ (.core (.simple (.branch .BNE 12 10 0x1ff4))) bank =
      some (scanPC,⟨r,m⟩) := by
  simp only [Act.run,Action.compute,computeSimple]
  rw [ite_eq_left (by decide +kernel),withWord_eq,withWord_eq]
  have test : MachCSL.bcond .BNE (r.get 12) (r.get 10) = true := bne_iff_ne.mpr ne
  rw [test]
  rfl

theorem skip (h : Byte b m (r.get 11) x) (marker : r.get 24 = 64)
    (ne : Load.lbu.extend x ≠ 64) (more : r.get 12 ≠ r.get 10 + 0xffffffffffffffff) :
    program.run b.ram scanPC ⟨r,m⟩ 2 = some (scanPC,⟨nextByte r x,m⟩) := by
  have eq : suffixRun processorCount_at67 1 b.ram ((rv_next% scanPC [1]),⟨atByte r x,m⟩) =
      (Act.run (rv_next% scanPC [1]) (rv_next% scanPC [2]) ⟨atByte r x,m⟩
        (.core (.simple (.branch .BEQ 13 24 0x2a))) b.ram).bind (suffixRun processorCount_at67 2 b.ram) := by
    kernel_rfl
  have test : MachCSL.bcond .BEQ ((atByte r x).get 13) ((atByte r x).get 24) = false := by
    change (Load.lbu.extend x == r.get 24) = false
    rw [marker]
    exact beq_eq_false_iff_ne.mpr ne
  rw [branch (pc := (rv_next% scanPC [1])) (k := 0x2a) test] at eq
  have mid : program.step b.ram scanPC ⟨r,m⟩ = some ((rv_next% scanPC [2]),⟨atByte r x,m⟩) :=
    (byte h).trans (eq.trans (by rfl))
  have tail : program.step b.ram (rv_next% scanPC [2]) ⟨atByte r x,m⟩ =
      (Act.run (rv_next% scanPC [4]) (rv_next% scanPC [5]) ⟨((atByte r x).set 10
        (applyWord (· + ·) (r.get 10) 0xffffffffffffffff)).set 11
        (applyWord (· + ·) (r.get 11) 1),m⟩
        (.core (.simple (.branch .BNE 12 10 0x1ff4))) b.ram).bind (suffixRun processorCount_at69 3 b.ram) := by
    kernel_rfl
  have endStep := again (nextByte r x) m b.ram more
  unfold nextByte at endStep
  refine first mid ?_
  rw [Replay.Program.run,tail,applyWord_eq,applyWord_eq,endStep]
  rfl

theorem atMark (h : Byte b m (r.get 11) 64) (marker : r.get 24 = 64) :
    program.step b.ram scanPC ⟨r,m⟩ = some (markerPC,⟨atByte r 64,m⟩) := by
  have tail : suffixRun processorCount_at67 1 b.ram ((rv_next% scanPC [1]),⟨atByte (r.set 24 64) 64,m⟩) =
      some (markerPC,⟨atByte (r.set 24 64) 64,m⟩) := by kernel_rfl
  rw [set_known _ _ _ marker] at tail
  exact (byte h).trans tail

theorem cpu (h : Cpu b m (r.get 11)) (mark : Byte b m (r.get 11 + 3) 64)
    (marker : r.get 24 = 64) (zero : r.get 10 = 0) (diff : r.get 12 = 0-len)
    (lo : 3 < len.toNat) (hi : len.toNat ≤ 15) :
    program.run b.ram scanPC ⟨r,m⟩ 7 = some (markerPC,⟨marked r,m⟩) := by
  have c := skip h.c marker (by decide +kernel) (by
    rw [zero,diff]
    intro e
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_sub] at this
    change (2^64-len.toNat + 0) % 2^64 = 18446744073709551615 at this
    omega)
  have p := skip (r := nextByte r 99) h.p marker (by decide +kernel) (by
    change r.get 12 ≠ r.get 10 + _ + _
    rw [zero,diff]
    intro e
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_sub] at this
    change (2^64-len.toNat + 0) % 2^64 = 18446744073709551614 at this
    omega)
  have a : (nextByte (nextByte r 99) 112).get 11 = r.get 11 + 2 := BitVec.add_assoc _ _ _
  have u := skip (r := nextByte (nextByte r 99) 112)
    (show Byte b m _ 117 by rw [a]; exact h.u) marker (by decide +kernel) (by
      change r.get 12 ≠ r.get 10 + _ + _ + _
      rw [zero,diff]
      intro e
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_sub] at this
      change (2^64-len.toNat + 0) % 2^64 = 18446744073709551613 at this
      omega)
  have last : (afterCpu r).get 11 = r.get 11 + 3 := by
    change (nextByte (nextByte r 99) 112).get 11 + 1 = _
    rw [a,BitVec.add_assoc]
    rfl
  have step := atMark (r := afterCpu r) (by rw [last]; exact mark) marker
  exact transfer c (transfer p (transfer u (first (k := 0) step rfl)))

end M0.Runtime.Allocation.Processors.Name
