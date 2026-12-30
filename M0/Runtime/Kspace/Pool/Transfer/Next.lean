import M0.Runtime.Kspace.Pool.Transfer.Start
import M0.Runtime.Kspace.Pool.Transfer.Reject

/-! A failed allocation recurses only for orders at least two.
The assembly first computes k + 1 and then subtracts two. The
combined subtraction is exact even if the intermediate sum wraps. -/
namespace M0.Runtime.Kspace.Pool.Transfer
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow

set_option maxRecDepth 65536
set_option maxHeartbeats 1700000

variable {s : State} {src dst sp : PAddr} {k : Nat}

theorem predecessor (pos : 0 < k) : ord (k + 1) + (-2) = ord (k-1) := by
  cases k with
  | zero => omega
  | succ i =>
    change BitVec.ofNat 64 (i + 2) + (-2) = BitVec.ofNat 64 i
    rw [BitVec.ofNat_add,BitVec.add_assoc]
    exact BitVec.add_zero _

def below (s : State) (k : Nat) := (s.set 20 2).set 21 (ord (k+1))
def child (s : State) (src dst : PAddr) (k : Nat) :=
  let t := ((s.set 9 (ord (k-1))).set 10 src).set 11 dst
  ((t.set 12 (ord (k-1))).set 1 (rv_pc% KA.balanceToLocal [49])).set 1 resumePC

theorem failed (tag : s.regs.get 10 = 0) : Early.run testPC s test imageBank = some (missPC,s) := by
  have set : s.set 10 0 = s := by unfold State.set; rw [set_known _ _ _ tag]
  suffices Early.run testPC (s.set 10 0) test imageBank = some (missPC,(s.set 10 0).set 10 0) by
    rwa [set,set] at this
  kernel_rfl

theorem more (order : s.regs.get 9 = ord k) (large : 2 ≤ k) (fits : k < 2^64) :
    Early.run missPC s (miss ++ recurse) imageBank = some (predPC,below s k) := by
  have cmp : bcond .BLTU (s.regs.get 9) 2 = false := by
    rw [order,bcond,BitVec.ult_eq_decide,decide_eq_false_iff_not,ord_nat fits]
    exact Nat.not_lt.mpr large
  have inc : s.regs.get 9 + 1 = ord (k + 1) := by rw [order,ord,ord,BitVec.ofNat_add]; rfl
  apply Instruction.link (ops := rv_ops% (miss ++ recurse)) (by kernel_rfl)
  erw [PadIntegral.literal 2,PadIntegral.branch (dest := popPC)
    false (by decide +kernel) (by exact cmp) (by kernel_rfl),
    Steps.addi (ord (k+1)) (by exact inc)]
  rfl

theorem predRun (count : s.regs.get 21 = ord (k+1)) (source : s.regs.get 19 = src)
    (dest : s.regs.get 8 = dst) (pos : 0 < k) :
    Early.run predPC s pred imageBank = some (entry,child s src dst k) := by
  have sub : s.regs.get 21 + (-2) = ord (k-1) := by rw [count,predecessor pos]
  apply Instruction.link (ops := rv_ops% pred) (by kernel_rfl)
  erw [Steps.addi (ord (k-1)) (by exact sub),PadIntegral.move src (by exact source),
    PadIntegral.move dst (by exact dest),PadIntegral.move (ord (k-1))]
  kernel_rfl

structure Next (s t : State) (src dst sp : PAddr) (k : Nat) : Prop
    extends Args t src dst (frame sp) (k-1) where
  gp : t.regs.get 3 = s.regs.get 3
  ra : t.regs.get 1 = resumePC
  mem : t.mem = s.mem

theorem nextRun (tag : s.regs.get 10 = 0) (stack : s.regs.get 2 = frame sp)
    (order : s.regs.get 9 = ord k) (source : s.regs.get 19 = src)
    (dest : s.regs.get 8 = dst) (large : 2 ≤ k) (fits : k < 2^64) :
    ∃ t, Early.run testPC s nextSites imageBank = some (entry,t) ∧ Next s t src dst sp k := by
  have descend := predRun (s := below s k) (k := k) (src := src) (dst := dst)
    rfl source dest (by omega)
  have all := run_chain (run_chain (failed tag) (more order large fits)) descend
  rw [← List.append_assoc,List.append_assoc (test ++ miss)] at all
  exact ⟨_,all,⟨stack,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩

end M0.Runtime.Kspace.Pool.Transfer
