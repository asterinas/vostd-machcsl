import M0.Runtime.Kspace.Pool.Transfer.Spec
import M0.Runtime.Kspace.Pool.Miss.Frame.Proof
import M0.Runtime.Kspace.Pool.GlobalReturn.Proof

/-! The global search checks the order before indexing any list.
An out-of-range request needs only stack storage. Expose a general
return address because balance_to calls the allocator twice. -/
namespace M0.Runtime.Kspace.Pool.Transfer
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow

set_option maxRecDepth 65536
set_option maxHeartbeats 1700000

theorem ord_nat {k : Nat} (fits : k < 2^64) : (ord k).toNat = k :=
  Nat.mod_eq_of_lt fits

structure Rejected (s t : State) (sp : PAddr) : Prop where
  tag : t.regs.get 10 = 0
  gp : t.regs.get 3 = s.regs.get 3
  regs : ∀ i ∈ [1,2,8,9,18,19,20,21,22,23,24,25,26,27], t.regs.get i = s.regs.get i
  writes : Writes s.mem t.mem (allocBase sp) 104

variable {s : State} {sp ret : PAddr} {k : Nat}

theorem overRun (order : s.regs.get 9 = ord k) (high : 32 ≤ k) (fits : k < 2^64) :
    Early.run GlobalCall.exitPC s over imageBank =
      some (GlobalReturn.emptyPC,s.set 11 31) := by
  have skip : bcond .BLTU 31 (s.regs.get 9) = true := by
    rw [order,bcond,BitVec.ult_eq_decide,decide_eq_true_eq,ord_nat fits]
    exact high
  apply Instruction.link (ops := rv_ops% over) (by kernel_rfl)
  erw [PadIntegral.literal 31,PadIntegral.branch (dest := GlobalReturn.emptyPC)
    true (by decide +kernel) (by exact skip) (by kernel_rfl)]
  rfl

theorem returnEmpty {r : RegMap} (saved : Callee.Frame.Saved Miss.Frame.frameSize sp r s.mem)
    (ptr : s.regs.get 2 = sp) (origin : sp = r.get 2 + Miss.frameShift)
    (ra : jumpPc (r.get 1) = ret) :
    ∃ t, Early.run GlobalReturn.emptyPC s (GlobalReturn.sites false) imageBank = some (ret,t) ∧
      ChunkReturn.Post false s r t :=
  GlobalReturn.runAt false saved ptr origin ra

theorem reject (stack : s.regs.get 2 = frame sp) (order : s.regs.get 11 = ord k)
    (ra : jumpPc (s.regs.get 1) = ret) (space : Walk.StackSpace s.mem)
    (l : Callee.Frame.Layout Miss.Frame.frameSize (allocSP sp))
    (high : 32 ≤ k) (fits : k < 2^64) :
    ∃ t, Early.run KA.globalAllocChunk s rejectSites imageBank = some (ret,t) ∧
      Rejected s t sp := by
  have nz : s.regs.get 11 ≠ 0 := by
    intro eq
    have value := ord_nat fits
    rw [← order,eq] at value
    change 0 = k at value
    omega
  obtain ⟨u,save,h⟩ := Miss.Frame.runAt (s := s) (pc := KA.globalAllocChunk)
    (dest := GlobalCall.exitPC) (base := allocSP sp) (size := Miss.Frame.frameSize)
    (push := GlobalCall.prologue) (test := GlobalCall.check) 0x16a (by kernel_rfl) (by kernel_rfl)
    (by decide +kernel) (by kernel_rfl) (by rw [stack]; rfl) l space nz
  have check := overRun (h.order.trans order) high fits
  obtain ⟨t,pop,done⟩ := returnEmpty (s := u.set 11 31) h.saved h.sp (by rw [stack]; rfl) ra
  exact ⟨t,run_chain (run_chain save check) pop,done.a0,done.gp.trans h.gp,done.regs,
    by rw [done.mem]; exact h.writes⟩

end M0.Runtime.Kspace.Pool.Transfer
