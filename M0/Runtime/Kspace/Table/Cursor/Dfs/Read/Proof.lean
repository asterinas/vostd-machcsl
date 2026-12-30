import M0.Runtime.Kspace.Table.Cursor.Dfs.Read.Spec
import M0.Runtime.Kspace.Pool.Transfer.Caller.Large

/-! The slot count is nonzero exactly where the caller lends a
bounded entry. Both branch conditions are evaluated on the value
read from the page, without a separate PTE oracle. -/
namespace M0.Runtime.Kspace.Table.Cursor.Dfs.Read
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow Iris

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

open PadIntegral (branch)
open Pool.Transfer.Caller (andi)
variable {bank : RamBank} {s : State} {a : PAddr} {i : Nat}

def tested (s : State) (x : PAddr) := (s.set 10 x).set 11 (x &&& 1)
def checked (s : State) (x : PAddr) := (tested s x).set 11 (x &&& 14)

theorem loadRun (h : Ready bank s a i) (f : Bytes) :
    Early.run entry (Memset.lend s a 4096 f) load bank =
      some (if Enter.selected f i &&& 1 = 0 then skipPC else flagsPC,
        Memset.lend (tested s (Enter.selected f i)) a 4096 f) := by
  have count : bcond .BEQ (s.regs.get 25) 0 = false := by
    have hi := h.bound
    rw [h.left,bcond,beq_eq_false_iff_ne]
    intro eq
    have zero := congrArg BitVec.toNat eq
    rw [BitVec.toNat_ofNat] at zero
    change (512 - i) % 2^64 = 0 at zero
    omega
  let x := Enter.selected f i
  apply Instruction.link (ops := rv_ops% load) (by kernel_rfl)
  unfold Memset.lend
  erw [branch (dest := boundsPC) false (by decide +kernel) (by exact count) (by kernel_rfl),
    Segment.deref (Enter.loaded h.region h.bound s.mem f) (by exact h.ptr),
    andi (x &&& 1) (by rfl),branch (dest := skipPC) (decide (x &&& 1 = 0))
      (by decide +kernel) (by change bcond .BEQ (x &&& 1) 0 = _; apply Bool.eq_iff_iff.mpr; simp [bcond]) (by kernel_rfl)]
  simp only [decide_eq_true_eq]
  split <;> rfl

theorem flagsRun (bank : RamBank) (s : State) (a : PAddr) (f : Bytes) (x : PAddr) :
    Early.run flagsPC (Memset.lend (tested s x) a 4096 f) flags bank =
      some (if x &&& 14 = 0 then validPC else skipPC,Memset.lend (checked s x) a 4096 f) := by
  apply Instruction.link (ops := rv_ops% flags) (by kernel_rfl)
  unfold Memset.lend
  erw [andi (x &&& 14) (by rfl),branch (dest := skipPC) (decide (x &&& 14 ≠ 0))
      (by decide +kernel) (by change bcond .BNE (x &&& 14) 0 = _; apply Bool.eq_iff_iff.mpr; simp [bcond]) (by kernel_rfl)]
  simp only [decide_eq_true_eq,ne_eq,ite_not]
  split <;> rfl

theorem testedPost (s : State) (x : PAddr) : Post s (tested s x) x := by
  refine ⟨rfl,?_,rfl⟩
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  simp only [tested,State.set,RegMap.get,RegMap.set,ite_eq_right hk.1,ite_eq_right hk.2]

theorem checkedPost (s : State) (x : PAddr) : Post s (checked s x) x := by
  refine ⟨rfl,?_,rfl⟩
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  simp only [checked,tested,State.set,RegMap.get,RegMap.set,ite_eq_right hk.1,ite_eq_right hk.2]

end M0.Runtime.Kspace.Table.Cursor.Dfs.Read
