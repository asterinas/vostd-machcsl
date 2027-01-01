import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Regions.Spec
import M0.Runtime.Metadata.Mark.Start.Proof
import Batteries.Tactic.OpenPrivate

/-! Check the Once status and the published capacity before the
first tag load. A zero-length table skips the scan altogether. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap.Regions
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open M0.Regions.Normalize
open PadIntegral (Read)
open Report (Word)
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

variable {b : BootConfig} {s t u v z : State} {a lo hi : PAddr}
    {n i j : Nat} {rs : List Region} {m : Memory}

open PadIntegral (branch literal core load)
open private M0.Runtime.Metadata.Mark.Start.scale from M0.Runtime.Metadata.Mark.Start.Proof

def armed (s : State) :=
  let r := ((s.set 10 (PcRel.upper entry KA.earlyInfo)).set 11 0x3000).set 10 KA.earlyInfo
  ((r.set 11 (KA.earlyInfo + 0x3000)).set 12 2).set 13 2

def measured (s : State) (n : Nat) := ((armed s).set 11 (BitVec.ofNat 64 n)).set 12 513

def seeded (s : State) (n : Nat) :=
  let count := BitVec.ofNat 64 n
  let r := ((measured s n).set 12 (count <<< 3)).set 11 (count <<< 4)
  ((r.set 11 (bound n)).set 10 (ptr 0)).set 12 4

theorem loadOnce (h : Ready s.mem n i) :
    Early.run entry s loadFlag imageBank = some (testPC,armed s) := by
  apply Instruction.link (ops := rv_ops% loadFlag) (by kernel_rfl)
  erw [core 10 (PcRel.upper entry KA.earlyInfo),core 11 0x3000,core 10 KA.earlyInfo,
    Segment.add (KA.earlyInfo + 0x3000) (by exact BitVec.add_comm 0x3000 KA.earlyInfo),
    load (op := .lb) (x := 2) h.once (by rfl),literal 2]
  rw [Instruction.execute,ite_eq_left rfl]
  rfl

theorem checkOnce (s : State) :
    Early.run testPC (armed s) test imageBank = some (countPC,armed s) := by
  apply Instruction.link (ops := rv_ops% test) (by kernel_rfl)
  erw [branch (dest := unreadyPC) false (by decide +kernel) (by kernel_rfl) (by kernel_rfl)]
  rfl

theorem measureRun (h : Ready s.mem n i) :
    Early.run countPC (armed s) measure imageBank = some (zeroPC,measured s n) := by
  let count := BitVec.ofNat 64 n
  have fits : n ≤ 512 := h.fits
  have size : count.toNat = n := Nat.mod_eq_of_lt (by omega)
  have short : bcond .BGEU count 513 = false := by
    simp only [bcond,BitVec.ult,size,show (513 : PAddr).toNat = 513 from rfl]
    simp [show n < 513 by omega]
  apply Instruction.link (ops := rv_ops% measure) (by kernel_rfl)
  erw [load (op := .ld) (x := count) h.count (by kernel_rfl),literal 513,
    branch (dest := overPC) false (by decide +kernel) (by exact short) (by kernel_rfl)]
  rfl

theorem zeroRun (h : Ready s.mem n i) :
    Early.run zeroPC (measured s n) zero imageBank =
      some ((if decide (n = 0) then absentPC else initPC),measured s n) := by
  have eq : bcond .BEQ (BitVec.ofNat 64 n) 0 = decide (n = 0) := by
    have fits : n ≤ 512 := h.fits
    rw [bcond,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq,← BitVec.toNat_inj,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  apply Instruction.link (ops := rv_ops% zero) (by kernel_rfl)
  erw [branch (dest := absentPC) (decide (n = 0)) (by decide +kernel)
    (by exact eq) (by kernel_rfl)]
  rfl

theorem initRun (h : Ready s.mem n i) :
    Early.run initPC (measured s n) init imageBank = some (loopPC,seeded s n) := by
  let count := BitVec.ofNat 64 n
  apply Instruction.link (ops := rv_ops% init) (by kernel_rfl)
  erw [Segment.shl (count <<< 3),Segment.shl (count <<< 4),
    Segment.add (bound n) (by exact M0.Runtime.Metadata.Mark.Start.scale n h.fits),
    Steps.addi (ptr 0) (by kernel_rfl),literal 4]
  rfl

theorem beginRun (h : Ready s.mem n i) :
    Early.run entry s (((loadFlag ++ test) ++ measure) ++ zero) imageBank =
      some ((if decide (n = 0) then absentPC else initPC),measured s n) :=
  Early.run_chain (Early.run_chain (Early.run_chain (loadOnce h) (checkOnce s))
    (measureRun h)) (zeroRun h)

theorem measuredKeeps (s : State) (n : Nat) (k : BitVec 5) (other : k ∉ [10,11,12,13]) :
    (measured s n).regs.get k = s.regs.get k ∧ (seeded s n).regs.get k = s.regs.get k := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at other
  obtain ⟨a,b,c,d⟩ := other
  simp only [seeded,measured,armed,State.set,RegMap.get,RegMap.set,ite_eq_right a,ite_eq_right b,
    ite_eq_right c,ite_eq_right d,and_self]

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Regions
