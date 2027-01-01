import M0.Runtime.Kspace.Table.DirectMap.Drop.Memory
import M0.Runtime.Metadata.Borrow.Segment.Steps

/-! Clear each slot below the selected guard, in descending order.
Each store has a readable target, whatever tag the descendant left. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Drop
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Cursor.New
open PadIntegral (Read)
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {s t u : State} {a limit ra : PAddr} {d i : Nat} {m n : Memory}

def visits : Nat → List Site
  | 0 => []
  | i+1 => clear ++ visits i

def previous (d i : Nat) := tag d i + (-16)

theorem previous_zero (d : Nat) : previous d 0 = base d + (-16) := by
  unfold previous tag
  rw [show BitVec.ofNat 64 (16 * 0) = 0#64 by rfl,BitVec.add_zero]

theorem previous_succ (d i : Nat) : previous d (i+1) = tag d i := by
  rw [previous,tag,tag,Nat.mul_succ,BitVec.ofNat_add,←BitVec.add_assoc,
    BitVec.add_assoc,show BitVec.ofNat 64 16 + (-16) = 0#64 by decide,BitVec.add_zero]

theorem clearTest (hi : i < 4) :
    bcond .BNE (previous d i) (base d + (-16)) = decide (i ≠ 0) := by
  rw [bcond,Bool.eq_iff_iff,bne_iff_ne,decide_eq_true_eq,Ne,previous,tag]
  have eq : (base d + BitVec.ofNat 64 (16 * i) + (-16) = base d + (-16)) ↔ i = 0 := by
    rw [BitVec.add_left_inj,BitVec.add_right_eq_self,←BitVec.toNat_inj,BitVec.toNat_ofNat]
    change (16 * i) % 2^64 = 0 ↔ i = 0
    omega
  exact not_congr eq

def clearAt (s : State) (d i : Nat) : State :=
  ⟨s.regs.set 13 (previous d i),put (physical (tag d i)) 8 0 s.mem⟩

theorem clearStep (slot : ∃ v, Read imageBank s.mem (tag d i) 8 v)
    (pos : s.regs.get 13 = tag d i) (last : s.regs.get 14 = base d + (-16)) (hi : i < 4) :
    Early.run clearPC s clear imageBank =
      some ((if decide (i ≠ 0) then clearPC else checkPC),clearAt s d i) := by
  obtain ⟨_,old⟩ := slot
  have atTag : s.regs.get 13 + 0#64 = tag d i := by rw [pos,BitVec.add_zero]
  have test : bcond .BNE (previous d i) (s.regs.get 14) = decide (i ≠ 0) := by
    rw [last]
    exact clearTest hi
  apply Instruction.link (ops := rv_ops% clear) (by kernel_rfl)
  erw [Segment.store (op := .sd) (va := tag d i) old.1 ⟨_,old.2⟩ 0 (by exact atTag),
    Steps.addi (previous d i) (by exact congrArg (· + (-16)) pos),
    PadIntegral.branch (dest := clearPC) (decide (i ≠ 0)) (by decide +kernel)
      (by exact test) (by kernel_rfl)]
  rfl

def cleared (s : State) (d count : Nat) : State :=
  ⟨s.regs.set 13 (base d + (-16)),erase d count s.mem⟩

theorem clearRun (slots : ∀ j < i+1, ∃ v, Read imageBank s.mem (tag d j) 8 v)
    (pos : s.regs.get 13 = tag d i) (last : s.regs.get 14 = base d + (-16))
    (hi : i < 4) :
    Early.run clearPC s (visits (i+1)) imageBank =
      some (checkPC,cleared s d (i+1)) := by
  induction i generalizing s with
  | zero =>
    have one := clearStep (slots 0 (by decide)) pos last hi
    rw [clearAt,previous_zero] at one
    rw [visits,visits,List.append_nil]
    exact one
  | succ i ih =>
    have first := clearStep (slots (i+1) (by omega)) pos last hi
    rw [ite_eq_left (by simp)] at first
    have before : (clearAt s d (i+1)).regs.get 13 = tag d i := previous_succ d i
    have rest := ih (s := clearAt s d (i+1))
      (fun j hj => readAfter (Writes.store s.mem _ 8 0) (slots j (by omega))) before last (by omega)
    rw [visits]
    have path := Early.run_chain first rest
    have final : cleared (clearAt s d (i+1)) d (i+1) = cleared s d (i+1+1) := by
      simp only [cleared,clearAt,RegMap.set_set_same]
      rfl
    rw [final] at path
    exact path

theorem clearSites (i : Nat) : code (visits i) ⊆ code clear := by
  induction i with
  | zero => simp [visits,code]
  | succ i ih =>
    rw [visits,show code (clear ++ visits i) = code clear ++ code (visits i) by simp [code]]
    exact fun _ h => (List.mem_append.mp h).elim id (fun m => ih m)

end M0.Runtime.Kspace.Table.DirectMap.Drop
