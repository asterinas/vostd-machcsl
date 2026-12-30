import M0.Runtime.Kspace.Table.DirectMap.Replace.Return.Dispatch
import M0.Runtime.Kspace.Table.DirectMap.Replace.Prologue.Proof

/-! The discriminant goes into the caller's frame, strictly above
the six spill slots in this frame. Both facts are derived from d. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Replace.Return
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

open PadIntegral (Read)
open Cursor.Dfs.Start (Depth)

variable {b : BootConfig} {s t u v : State} {m m' : Memory} {a limit old : PAddr}
    {d k : Nat} {n : BitVec 16}

variable {w x : State} {r : RegMap} {word : PAddr} {i : Nat}
open Prologue (slots)

def returned (s : State) (r : RegMap) (d : Nat) : State :=
  ⟨Callee.Epilogue.result slots r (saved s d).regs,(saved s d).mem⟩

theorem writes (s : State) (d : Nat) :
    Writes s.mem (saved s d).mem (destination d) 8 :=
  Writes.store s.mem (destination d) 8 2

theorem preserve (h : Ready s r d) : Prologue.Saved (depth d) r (saved s d).mem := by
  have room : Replace.Room (depth d) :=
    ⟨h.frame.aligned,Nat.le_trans (by omega) h.frame.upper⟩
  have area := Prologue.area room
  have start : (physical (Stack.addr (depth d) + 48)).toNat =
      initStackPA.toNat + (depth d + 48) := area.start
  have out : (destination d).toNat = initStackPA.toNat + (d-160 + 24) := (h.parent.slot 24).2
  have bound : depth d + 96 = d - 160 := by
    have := h.lower
    unfold depth
    omega
  intro c hit
  have upper : (physical (Stack.addr (depth d) + c.2.signExtend 64)).toNat + 8 ≤
      (physical (Stack.addr (depth d) + 48)).toNat + 48 :=
    (of_decide_eq_true (List.all_eq_true.mp area.bounds _ (List.mem_map_of_mem hit))).2
  have prior := h.saved c hit
  exact ⟨prior.1,(writes s d).keep prior.2 (.inr (by omega))⟩

theorem restoreRun (h : Ready s r d) :
    Early.run restorePC (saved s d) restore imageBank = some (jumpPc (r.get 1),returned s r d) := by
  have stack : (saved s d).regs.get 2 = Stack.addr (depth d) := h.stack
  have adjust : depth d + 96 = d-160 := by have := h.lower; unfold depth; omega
  have ptr : (saved s d).regs.get 2 + (96#12).signExtend 64 = r.get 2 :=
    (congrArg (· + BitVec.ofNat 64 96) stack).trans
      ((Stack.plus (depth d) 96).trans ((congrArg Stack.addr adjust).trans h.caller.symm))
  apply Callee.Epilogue.run (size := 96) (slots := slots) (r := r) (q := (saved s d).regs)
    (by kernel_rfl) _ ptr rfl
  rw [stack]
  exact preserve h

theorem execute (h : Ready s r d) :
    Early.run entry s sites imageBank = some (jumpPc (r.get 1),returned s r d) :=
  Early.run_chain (Early.run_chain (Early.run_chain (testRun h) (chooseRun s)) (emptyRun h))
    (restoreRun h)

theorem restoredIff (k : BitVec 5) : (k = 2 ∨ k ∈ slots.map Prod.fst) ↔ k ∈ restored := by
  change (k = 2 ∨ k ∈ ([1,8,9,18,19,20] : List (BitVec 5))) ↔ _
  simp only [restored,List.mem_cons,List.not_mem_nil,or_false]
  exact or_left_comm

theorem post (h : Ready s r d) : Post s (returned s r d) r d := by
  have slot := h.parent.slot 24
  have edit := writes s d
  refine ⟨h.caller,⟨slot.1.1,same (h.space slot.1.2) 2⟩,?_,edit,
    fun ok => edit.has (h.space ok)⟩
  intro k
  rw [returned,Callee.Epilogue.regs]
  simp only [restoredIff]
  split
  · rfl
  by_cases h₁ : k = 10
  · subst k; rfl
  by_cases h₂ : k = 11
  · subst k; rfl
  simp only [saved,written,chosen,tested,State.set,RegMap.get,RegMap.set,
    ite_eq_right h₁,ite_eq_right h₂]

end M0.Runtime.Kspace.Table.DirectMap.Replace.Return
