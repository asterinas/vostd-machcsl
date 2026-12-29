import M0.Code.Advance
import M0.Runtime.Metadata.Borrow.Dive.Spec
import M0.Runtime.Metadata.Borrow.Proof
import Batteries.Tactic.OpenPrivate

/-! Follow the BNE fallthrough on a pointer PTE and the recursive
AUIPC/JALR pair. The arithmetic also applies to lower-level calls. -/
namespace M0.Runtime.Metadata.Borrow.Dive
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation
open PadIntegral (move core)
open Walk (loadPC)
open private M0.Runtime.Metadata.Borrow.call from M0.Runtime.Metadata.Borrow.Proof

set_option maxHeartbeats 1000000
set_option maxRecDepth 65536

def ops : List Instruction :=
  let p := startPC
  [⟨p,p+4,.core (.simple (.slli 11 10 2))⟩,
   ⟨p+4,p+6,.core (.simple (.srli 10 10 2))⟩,
   ⟨p+6,p+10,.core (.simple (.and 18 11 22))⟩,
   ⟨p+10,p+14,.core (.andi 23 10 0x80)⟩,
   ⟨p+14,p+16,.core (.simple (.add 10 0 18))⟩,
   ⟨p+16,p+18,.core (.simple (.add 11 0 9))⟩,
   ⟨p+18,p+22,.core (.simple (.auipc 1 0))⟩,
   ⟨p+22,p+26,.core (.jalr 1 1 0xf9a)⟩]

theorem linked : sites.map Site.instruction = ops := by kernel_rfl

theorem afterLoad {s : State} {bank : RamBank} {pte : PAddr}
    (mask : s.regs.get 21 = 1) (ptr : pte &&& 15 = 1) :
    Early.run (rv_next% loadPC [1]) (s.set 10 pte) (Skip.sites.tail.take 2) bank =
      some (startPC,tested s pte) := by
  have fall : bcond .BNE (pte &&& 15) (s.regs.get 21) = false := by rw [mask,ptr]; rfl
  apply Instruction.link (ops := Skip.ops.tail.take 2) (by kernel_rfl)
  simp only [Skip.ops,List.tail_cons,List.take_succ_cons,List.take_zero]
  erw [core 11 (pte &&& 15) (by simp only [Action.compute,checkedWrite,applyWord_eq]; rfl),
    PadIntegral.branch (dest := Skip.advancePC) false (by decide +kernel) (by exact fall)
      (by kernel_rfl)]
  rfl

theorem run (s : State) :
    Early.run startPC s sites imageBank = some (Root.dfsPC,enter s) := by
  apply Instruction.link linked
  unfold ops
  erw [core 11 (s.regs.get 10 <<< 2) (by
      simp only [Action.compute,computeSimple,withWord_eq]; rfl),
    core 10 (s.regs.get 10 >>> 2) (by
      simp only [Action.compute,computeSimple,withWord_eq]; rfl),
    core 18 (childPA s) (by simp only [Action.compute,computeSimple,applyWord_eq]; rfl),
    core 23 ((s.regs.get 10 >>> 2) &&& 0x80) (by
      simp only [Action.compute,checkedWrite,applyWord_eq]; rfl),
    move (childPA s),move (s.regs.get 9),M0.Runtime.Metadata.Borrow.call Root.dfsPC]
  rfl

end M0.Runtime.Metadata.Borrow.Dive
