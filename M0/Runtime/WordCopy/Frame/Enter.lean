import M0.Runtime.WordCopy.Frame.Spec

/-! For two or more full words both alignment skips are taken.
The wrapper produces the existing Move.Call entry register state
for any aligned source and destination satisfying the size check. -/
namespace M0.Runtime.WordCopy.Frame
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open M0.KernelInit.Processors.Sites

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

variable {dst src : PAddr} {n : Nat} {s t u : State} {bank : RamBank}

open PadIntegral (adjust literal move branch)
open Kspace.Pool.Transfer.Caller (andi)

theorem mask {a : PAddr} (al : a.toNat % 8 = 0) : a &&& 7 = 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  exact (Nat.and_two_pow_sub_one_eq_mod a.toNat 3).trans al

theorem full (n : Nat) : bytes n &&& 7 = 0 := by
  apply mask
  rw [bytes,BitVec.toNat_ofNat]
  omega

theorem rounded (n : Nat) : bytes n &&& (-8) = bytes n := by
  have eq := BitVec.and_or_distrib_left (x := bytes n) (y := 7) (z := -8)
  rw [show (7 : PAddr) ||| (-8) = BitVec.allOnes 64 by decide,BitVec.and_allOnes,
    full,show (0 : PAddr) = 0#64 by rfl,BitVec.zero_or] at eq
  exact eq.symm

theorem same (x : PAddr) : bcond .BGEU x x = true := by
  rw [bcond,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,BitVec.ult_iff_toNat_lt]
  exact Nat.lt_irrefl _

theorem done (h : Args s dst src n) : bcond .BGEU dst (dst + bytes n) = false := by
  have := h.bound
  have := h.long
  simp only [bcond,Bool.not_eq_false',BitVec.ult_iff_toNat_lt,BitVec.toNat_add,
    bytes,BitVec.toNat_ofNat]
  omega

def jumped (s : State) := s.set 6 KA.memcpy

def lowered (s : State) := ((jumped s).set 2 (s.regs.get 2-16)).set 13 16

def aligned (s : State) (dst : PAddr) :=
  (((lowered s).set 13 (0-dst)).set 13 0).set 14 dst

theorem callRun (s : State) :
    Early.run entry s memcpy_at0 bank = some (KA.memcpyImpl,jumped s) := by
  kernel_rfl

theorem lengthRun (h : Args s dst src n) :
    Early.run KA.memcpyImpl (jumped s) memcpyImpl_at0 bank =
      some (rv_pc% KA.memcpyImpl [3],lowered s) := by
  have test : bcond .BLTU (s.regs.get 12) 16 = false := by
    have := h.long
    have := h.bound
    rw [h.len,bcond,Bool.eq_false_iff,ne_eq,BitVec.ult_iff_toNat_lt,bytes,BitVec.toNat_ofNat]
    change ¬ (8*n) % 2^64 < 16
    omega
  have sp : s.regs.get 2 + (-16) = s.regs.get 2 - 16 := by rw [BitVec.sub_eq_add_neg]
  apply Instruction.link (ops := rv_ops% memcpyImpl_at0) (by kernel_rfl)
  erw [adjust _ (by exact sp),literal 16,
    branch (dest := rv_pc% KA.memcpyImpl [40]) false (by decide +kernel)
      (by exact test) (by kernel_rfl)]
  rfl

theorem alignRun (h : Args s dst src n) :
    Early.run (rv_pc% KA.memcpyImpl [3]) (lowered s) memcpyImpl_at3 bank =
      some (rv_pc% KA.memcpyImpl [16],aligned s dst) := by
  have neg : ((0 : PAddr)-dst) &&& 7 = 0 := by
    apply mask
    rw [BitVec.toNat_sub]
    have := h.aligned
    change ((0 + 2^64 - dst.toNat) % 2^64) % 8 = 0
    omega
  have add : s.regs.get 10 + 0 = dst := (BitVec.add_zero _).trans h.dest
  have test : bcond .BGEU (s.regs.get 10) dst = true := by rw [h.dest]; exact same _
  apply Instruction.link (ops := rv_ops% memcpyImpl_at3) (by kernel_rfl)
  erw [Steps.sub (0-dst) (by exact congrArg (fun x => 0-x) h.dest),
    andi 0 (by exact neg),Segment.add dst (by exact add),
    branch (dest := rv_pc% KA.memcpyImpl [16]) true (by decide +kernel)
      (by exact test) (by kernel_rfl)]
  rfl

end M0.Runtime.WordCopy.Frame
