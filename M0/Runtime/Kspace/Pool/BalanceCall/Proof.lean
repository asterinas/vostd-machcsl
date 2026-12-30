import M0.Code.Project
import M0.Runtime.Kspace.Pool.BalanceCall.Spec
import M0.Runtime.Metadata.Steps

/-! Keep the returned tag and address across the `sll` and size test.
Only a successful strict inequality reaches the tail-deallocation code. -/
namespace M0.Runtime.Kspace.Pool.BalanceCall
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata FrameAllocator

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

def saved (s : State) := ((s.set 19 (s.regs.get 10)).set 20 (s.regs.get 11)).set 10 4096
def shifted (s : State) (req : Nat) := (saved s).set 10 (Buddy.size req)
def bit (v : Bool) : PAddr := if v then 1 else 0
def over (s : State) (req : Nat) := (s.regs.get 8).ult (Buddy.size req)

def tested (s : State) (success : Bool) (req : Nat) :=
  ((shifted s req).set 11 (bit (over s req))).set 11 (bit (splitTag s success req))

def passed (s : State) (success : Bool) (req : Nat) :=
  let u := tested s success req
  let v := (u.set 11 (s.regs.get 2)).set 10 (s.regs.get 18)
  (v.set 1 (rv_pc% KA.poolAlloc [139])).set 1 returnPC

variable {s : State} {success : Bool} {req : Nat}

theorem saveRun (s : State) (bank : RamBank) :
    Early.run entry s save bank = some (shiftPC,saved s) := by
  apply Instruction.link (ops := rv_ops% save) (by kernel_rfl)
  erw [PadIntegral.move (s.regs.get 10),PadIntegral.move (s.regs.get 11),PadIntegral.core 10 4096]
  rfl

private theorem combine (tag cmp : Bool) : bit cmp &&& bit tag = bit (tag && cmp) := by
  cases tag <;> cases cmp <;> decide

theorem checkRun (h : Args s success req) (bank : RamBank) :
    Early.run testPC (shifted s req) test bank =
      some (nextPC s success req,tested s success req) := by
  have mask : bit (over s req) &&& s.regs.get 10 = bit (splitTag s success req) := by
    rw [h.tag]; exact combine success (over s req)
  have zero : bcond .BEQ (bit (splitTag s success req)) 0 = !(splitTag s success req) := by
    cases splitTag s success req <;> rfl
  have target : (if (!(splitTag s success req)) then passPC else tailPC) = nextPC s success req := by
    unfold nextPC; cases splitTag s success req <;> rfl
  apply Instruction.link (ops := rv_ops% test) (by kernel_rfl)
  erw [Steps.alu (bit (over s req)),Borrow.Segment.mask (bit (splitTag s success req)) (by exact mask),
    PadIntegral.branch (dest := passPC) _ (by decide +kernel) (by exact zero) (by kernel_rfl)]
  rw [← target]
  rfl

theorem callRun (s : State) (success : Bool) (req : Nat) (bank : RamBank) :
    Early.run passPC (tested s success req) pass bank =
      some (exitPC,passed s success req) := by
  apply Instruction.link (ops := rv_ops% pass) (by kernel_rfl)
  erw [PadIntegral.move (s.regs.get 2),PadIntegral.move (s.regs.get 18),
    PadIntegral.core 1 (rv_pc% KA.poolAlloc [139])]
  kernel_rfl

theorem postOf (s : State) (success : Bool) (req : Nat) : Post s (passed s success req) := by
  refine ⟨rfl,?_,rfl,rfl,rfl,rfl,rfl⟩
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  obtain ⟨a,b,c,d,e⟩ := hk
  simp only [passed,tested,shifted,saved,State.set,RegMap.get,RegMap.set,ite_eq_right a,
    ite_eq_right b,ite_eq_right c,ite_eq_right d,ite_eq_right e]

theorem exactSize (h : Ready s success req) : splitTag s success req = false := by
  rw [splitTag,h.bytes]
  simp [BitVec.ult_eq_decide]

end M0.Runtime.Kspace.Pool.BalanceCall
