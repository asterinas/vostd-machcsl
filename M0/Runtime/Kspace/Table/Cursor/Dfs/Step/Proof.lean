import M0.Runtime.Kspace.Table.Cursor.Dfs.Step.Spec

/-! Arithmetic for the in-bounds loop. The next state includes the
one-past-end pointer even on exit. Its count is zero and no read is
justified at that position. -/
namespace M0.Runtime.Kspace.Table.Cursor.Dfs.Step
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow Iris

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

open Start (Slice)

variable {b : BootConfig} {s t : State} {a : PAddr} {i d : Nat} {r : Slice}

theorem lowerAdd (r : Slice) (i : Nat) : lower r i + r.depth.word = lower r (i+1) := by
  rw [lower,lower,BitVec.ofNat_add,BitVec.add_mul,BitVec.one_mul,BitVec.add_assoc,
    BitVec.add_assoc,BitVec.add_comm r.base]

theorem decrement {n : Nat} (inside : i < n) :
    BitVec.ofNat 64 (n - i) + (-1) = BitVec.ofNat 64 (n-(i+1)) := by
  rw [show n - i = n-(i+1)+1 by omega,BitVec.ofNat_add,BitVec.add_assoc]
  exact BitVec.add_zero _

theorem done (h : Ready s a r i) :
    bcond .BEQ (BitVec.ofNat 64 (r.stop-(i+1))) 0 = decide (i+1 = r.stop) := by
  have := h.more
  have := h.limit
  apply Bool.eq_iff_iff.mpr
  rw [bcond,beq_iff_eq,decide_eq_true_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat]
  change (r.stop-(i+1)) % 2^64 = 0 ↔ _
  omega

def stepped (s : State) (a : PAddr) (r : Slice) (i : Nat) : State :=
  let t := (s.set 23 (wordAt (direct a) (i+1))).set 20 (lower r (i+1))
  let t := (t.set 26 (BitVec.ofNat 64 (r.stop-(i+1)))).set 24 (lower r (i+1+1))
  t.set 25 (BitVec.ofNat 64 (512-(i+1)))

theorem stepRun (h : Ready s a r i) :
    Early.run entry s sites imageBank = some (exitPC r i,stepped s a r i) := by
  have ptr : s.regs.get 23 + 8 = wordAt (direct a) (i+1) := by
    rw [h.ptr,wordAt,wordAt,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
    rfl
  have lo : s.regs.get 20 + s.regs.get 22 = lower r (i+1) := by
    rw [h.current,h.stride,lowerAdd]
  have hi : s.regs.get 24 + s.regs.get 22 = lower r (i+1+1) := by
    rw [h.following,h.stride,lowerAdd]
  have count := (congrArg (· + (-1)) h.count).trans (decrement h.more)
  have left := (congrArg (· + (-1)) h.left).trans (decrement (Nat.lt_of_lt_of_le h.more h.limit))
  apply Instruction.link (ops := rv_ops% sites) (by kernel_rfl)
  erw [Steps.addi (wordAt (direct a) (i+1)) (by exact ptr),
    Segment.add (lower r (i+1)) (by exact lo),
    Steps.addi (BitVec.ofNat 64 (r.stop-(i+1))) (by exact count),
    Segment.add (lower r (i+1+1)) (by exact hi),
    Steps.addi (BitVec.ofNat 64 (512-(i+1))) (by exact left),
    PadIntegral.branch (dest := Start.returnPC) (decide (i+1 = r.stop))
      (by decide +kernel) (by exact done h) (by kernel_rfl)]
  simp only [exitPC,decide_eq_true_eq]
  split <;> rfl

theorem post (h : Ready s a r i) : Post s (stepped s a r i) a r i := by
  refine ⟨⟨rfl,rfl,rfl,h.stride,rfl,rfl⟩,?_,rfl⟩
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  obtain ⟨a,b,c,d,e⟩ := hk
  simp only [stepped,State.set,RegMap.get,RegMap.set,ite_eq_right a,ite_eq_right b,
    ite_eq_right c,ite_eq_right d,ite_eq_right e]

end M0.Runtime.Kspace.Table.Cursor.Dfs.Step
