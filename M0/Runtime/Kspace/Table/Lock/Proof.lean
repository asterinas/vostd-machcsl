import M0.Runtime.Kspace.Table.Lock.Spec
import M0.Runtime.Kspace.Table.Lock.Loop
import M0.Runtime.Kspace.Pool.Transfer.Caller.Large
import M0.Runtime.Metadata.Steps

/-! The descriptor pointer selects the aligned, least significant byte.
The mask and the store operand are calculated by the decoded shift
instructions. The return address comes from x1. -/
namespace M0.Runtime.Kspace.Table.Lock
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open PadIntegral (core literal)
open Pool.Transfer.Caller (andi)

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

variable {s : State} {va pa : PAddr} {x : BitVec 32}

theorem aligned (av : va.toNat % 4 = 0) : va &&& (-4) = va ∧ va &&& 3 = 0 := by
  have low : va &&& 3 = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    exact (Nat.and_two_pow_sub_one_eq_mod va.toNat 2).trans av
  have eq := BitVec.and_or_distrib_left (x := va) (y := 3) (z := -4)
  rw [show (3 : PAddr) ||| (-4) = BitVec.allOnes 64 by decide,BitVec.and_allOnes,
    low,show (0 : PAddr) = 0#64 by rfl,BitVec.zero_or] at eq
  exact ⟨eq.symm,low⟩

def prepared (s : State) (va : PAddr) : State :=
  let q := ((s.set 12 255).set 13 va).set 11 va
  let q := ((q.set 14 0).set 15 0).set 14 1
  (q.set 16 255).set 15 1

def acquired (s : State) (va pa : PAddr) (x : BitVec 32) : State :=
  ⟨((prepared s va).regs.set 17 (x.signExtend 64)).set 5 0,put pa 4 (x ^^^ 1) s.mem⟩

theorem setupRun (addr : s.regs.get 10 + 4 = va) (av : va.toNat % 4 = 0) :
    Early.run entry s setup imageBank = some (lrPC,prepared s va) := by
  obtain ⟨keep,zero⟩ := aligned av
  apply Instruction.link (ops := rv_ops% setup) (by kernel_rfl)
  erw [literal 255,Steps.addi va (by exact addr),andi va (by exact keep),andi 0 (by exact zero),
    core 15 0,literal 1,Steps.alu 255,Steps.alu 1]
  rfl

theorem leaveRun (s : State) (va pa : PAddr) (clear : x &&& 255 = 0) :
    Early.run afterPC (acquired s va pa x) (leave ++ ret) imageBank =
      some (jumpPc (s.regs.get 1),(acquired s va pa x).set 15 0) := by
  apply Instruction.link (ops := rv_ops% (leave ++ ret)) (by kernel_rfl)
  unfold acquired
  erw [Segment.mask 0 (by exact masked clear),
    PadIntegral.branch (dest := returnPC) true (by decide +kernel) (by kernel_rfl) (by kernel_rfl)]
  exact PadIntegral.jump rfl

theorem post (h : Ready s va pa x) :
    Post s ((acquired s va pa x).set 15 0) pa x := by
  refine ⟨same ⟨x,h.word⟩ _,Writes.store ..,?_,rfl,rfl⟩
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  obtain ⟨a,b,c,d,e,f,g,i⟩ := hk
  simp only [acquired,prepared,State.set,RegMap.get,RegMap.set,ite_eq_right a,ite_eq_right b,
    ite_eq_right c,ite_eq_right d,ite_eq_right e,ite_eq_right f,ite_eq_right g,ite_eq_right i]

end M0.Runtime.Kspace.Table.Lock
