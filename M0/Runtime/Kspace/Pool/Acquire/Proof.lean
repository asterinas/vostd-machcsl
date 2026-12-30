import M0.Runtime.Kspace.Pool.Acquire.Spec
import M0.Runtime.AtomicAmo
import M0.Code.Project
import M0.Runtime.Metadata.Steps

/-! An arbitrary caller can supply the pool base in s6. The load of
SSTATUS and the AMO are discharged by their mapped rules in Link. -/
namespace M0.Runtime.Kspace.Pool.Acquire
open MachCSL M0.Early M0.Mapped Allocation

set_option maxRecDepth 65536
set_option maxHeartbeats 1500000

def prepared (s : State) (base : PAddr) :=
  ((s.set 10 0).set 11 (base + 8)).set 12 1

def taken (s : State) (base : PAddr) : State :=
  ⟨(prepared s base).regs.set 13 0,put (KA.highPA (base + 8)) 4 1 s.mem⟩

def held (s : State) (base : PAddr) := (taken s base).set 13 0

variable {s : State} {base : PAddr}

theorem prepareRun (h : Ready s base) :
    Early.run preparePC (s.set 10 0) prepare imageBank = some (amoPC,prepared s base) := by
  rw [← h.global]
  apply Instruction.link (ops := rv_ops% prepare) (by kernel_rfl)
  unfold State.set
  erw [Metadata.Steps.addi (s.regs.get 22 + 8),PadIntegral.core 12 1]
  rfl

theorem acquired (h : Ready s base) :
    (Atomic.lockUpdate (base + 8) amoPC amo 13 11 12).run (prepared s base) =
      some (testPC,taken s base) := by
  have yes : (Atomic.lockUpdate (base + 8) amoPC amo 13 11 12).accept
      (prepared s base).regs = true := by
    change ((base + 8 == base + 8) && (1#64 == 1)) = true
    simp
  unfold Atomic.Update.run
  rw [ite_eq_left yes]
  change (access (KA.highPA (base + 8)) 4 (some 1) s.mem).bind _ = _
  rw [write_ok h.unlocked]
  rfl

theorem testRun (s : State) (base : PAddr) :
    Early.run testPC (taken s base) test imageBank = some (exitPC,held s base) := by kernel_rfl

theorem postOf (h : Ready s base) : Post s (held s base) base := by
  refine ⟨rfl,rfl,rfl,rfl,?_,Writes.store _ _ _ _,same ⟨_,h.unlocked⟩ 1⟩
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  obtain ⟨a,b,c,d⟩ := hk
  simp only [held,taken,prepared,State.set,RegMap.get,RegMap.set,
    ite_eq_right a,ite_eq_right b,ite_eq_right c,ite_eq_right d]

end M0.Runtime.Kspace.Pool.Acquire
