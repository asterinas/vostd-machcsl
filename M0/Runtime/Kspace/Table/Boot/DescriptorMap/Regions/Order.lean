import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Regions.Cursor
import M0.Runtime.Kspace.Table.DirectMap.Next.Select
import Batteries.Tactic.OpenPrivate

/-! Follow the kernel selector. It shifts x19 and reuses x10
for the intermediate value. The order agrees with the descriptor call. -/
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

open DirectMap.Next (forward mask covered order)
variable {d : Nat} {pa len offset bytes : PAddr}

open DirectMap.Next (least)
open PadIntegral (literal branch)
open private M0.Runtime.Kspace.Table.DirectMap.Next.taken
  from M0.Runtime.Kspace.Table.DirectMap.Next.Select

def selected (s : State) (bytes : PAddr) : State :=
  if bytes >>> 39 ≠ 0 then s.set 15 4 else
    let t := s.set 10 (bytes >>> 30)
    if bytes >>> 30 ≠ 0 then t.set 15 3 else least t bytes

theorem selectedPost (s : State) (bytes : PAddr) :
    (selected s bytes).mem = s.mem ∧ (selected s bytes).regs.get 15 = order bytes ∧
      ∀ k : BitVec 5, k ≠ 10 → k ≠ 15 → (selected s bytes).regs.get k = s.regs.get k := by
  have level := (DirectMap.Next.tuned s bytes).2.1
  unfold DirectMap.Next.chosen at level
  unfold selected
  split
  · rename_i wide
    rw [ite_eq_left wide] at level
    refine ⟨rfl,level,?_⟩
    intro k _ nz
    simp only [State.set,RegMap.get,RegMap.set,ite_eq_right nz]
  rename_i narrow
  rw [ite_eq_right narrow] at level
  split
  · rename_i above
    simp only [ite_eq_left above] at level
    refine ⟨rfl,level,?_⟩
    intro k ne nz
    simp only [State.set,RegMap.get,RegMap.set,ite_eq_right nz,ite_eq_right ne]
  rename_i below
  simp only [ite_eq_right below] at level
  refine ⟨rfl,level,?_⟩
  intro k ne nz
  simp only [least,State.set,RegMap.get,RegMap.set,ite_eq_right nz,ite_eq_right ne]

theorem selectRun (source : s.regs.get 19 = bytes) (test : s.regs.get 10 = bytes >>> 39) :
    Route choices sizePC s setupPC (selected s bytes) := by
  have top : Early.run sizePC s check imageBank =
      some ((if bytes >>> 39 ≠ 0 then fourthPC else gigaPC),s) := by
    apply Instruction.link (ops := rv_ops% check) (by kernel_rfl)
    erw [branch (dest := fourthPC) (decide (bytes >>> 39 ≠ 0)) (by decide +kernel)
      (by change bcond .BNE (s.regs.get 10) 0 = _; rw [test,M0.Runtime.Kspace.Table.DirectMap.Next.taken]) (by kernel_rfl)]
    simp only [decide_eq_true_eq]
    rfl
  unfold selected choices
  by_cases wide : bytes >>> 39 ≠ 0
  · rw [ite_eq_left wide] at top ⊢
    have four : Early.run fourthPC s fourth imageBank = some (setupPC,s.set 15 4) := by
      apply Instruction.link (ops := rv_ops% fourth) (by kernel_rfl)
      erw [literal 4,Steps.jump setupPC]
      rfl
    exact (Route.exactRun top).append (.right _ ((Route.right _ (.exactRun four)).left _))
  rw [ite_eq_right wide] at top ⊢
  let t := s.set 10 (bytes >>> 30)
  have middle : Early.run gigaPC s giga imageBank =
      some ((if bytes >>> 30 ≠ 0 then thirdPC else smallPC),t) := by
    apply Instruction.link (ops := rv_ops% giga) (by kernel_rfl)
    erw [Segment.shr (bytes >>> 30) (by change s.regs.get 19 >>> 30 = _; rw [source]),
      branch (dest := thirdPC) (decide (bytes >>> 30 ≠ 0)) (by decide +kernel)
        (by exact M0.Runtime.Kspace.Table.DirectMap.Next.taken (bytes >>> 30)) (by kernel_rfl)]
    simp only [decide_eq_true_eq]
    rfl
  by_cases above : bytes >>> 30 ≠ 0
  · rw [ite_eq_left above] at middle
    have three : Early.run thirdPC t third imageBank = some (setupPC,t.set 15 3) := by
      apply Instruction.link (ops := rv_ops% third) (by kernel_rfl)
      erw [literal 3]
      rfl
    exact (Route.exactRun top).append ((Route.exactRun middle).append
      (.right _ (by simpa only [ite_eq_left above] using Route.exactRun three)))
  rw [ite_eq_right above] at middle
  have last : Early.run smallPC t small imageBank = some (setupPC,least t bytes) := by
    let flag : PAddr := if (0 : PAddr).ult (bytes >>> 21) then 1 else 0
    apply Instruction.link (ops := rv_ops% small) (by kernel_rfl)
    erw [Segment.shr (bytes >>> 21) (by change s.regs.get 19 >>> 21 = _; rw [source]),
      Steps.alu flag,Steps.addi (flag+1),Steps.jump setupPC]
    rfl
  simp only [ite_eq_right above]
  exact (Route.exactRun top).append ((Route.exactRun middle).append
    (((Route.exactRun last).left _).left _))

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Regions
