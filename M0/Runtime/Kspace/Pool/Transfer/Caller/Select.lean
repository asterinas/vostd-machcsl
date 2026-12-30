import M0.Runtime.Kspace.Pool.Transfer.Caller.Mode
import M0.Runtime.Kspace.Pool.Transfer.Caller.Return
import M0.Runtime.Kspace.Pool.Transfer.Next

/-! A successful global allocation either tail-calls the local
insertion routine or prepares an insertion loop. Both the initial
call and every retry arrive at the same order comparison. -/
namespace M0.Runtime.Kspace.Pool.Transfer.Caller
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

variable {α : Type} {w : Model α} {x y : α} {r : RegMap} {s t : State} {d k : Nat}
    {again : Bool} {a : PAddr} {u v : Memory}

structure Result (w : Model α) (x : α) (d : Nat) (r : RegMap) (before : Memory) (t : State) :
    Prop where
  regs : Restored r t.regs
  effect : Effect before t.mem d
  holds : w.holds x t.mem

theorem Result.before (h : Result w x d r v t) (prior : Effect u v d) : Result w x d r u t :=
  ⟨h.regs,prior.trans h.effect,h.holds⟩

structure Accepted (w : Model α) (x : α) (d k : Nat) (r : RegMap) (s : State) (a : PAddr) :
    Prop extends Live w x r d s where
  dst : s.regs.get 8 = w.dst
  addr : s.regs.get 18 = a
  order : s.regs.get 9 = ord k

def check (again : Bool) := if again then retry else test
def accepted (s : State) (a : PAddr) := (s.set 18 a).set 10 17
def nextPC (k : Nat) := if k < 18 then tailPC else largePC

theorem checkRun (tag : s.regs.get 10 = 1) (again : Bool) :
    Early.run (returnPC again) s (check again) imageBank = some (successPC,s) := by
  have set : s.set 10 1 = s := by unfold State.set; rw [set_known _ _ _ tag]
  suffices Early.run (returnPC again) (s.set 10 1) (check again) imageBank =
      some (successPC,(s.set 10 1).set 10 1) by rwa [set,set] at this
  cases again <;> kernel_rfl

theorem compareRun (h : Reply w x d k r s again (some a)) (small : k < 32) :
    Early.run successPC s success imageBank = some (nextPC k,accepted s a) ∧
      Accepted w x d k r (accepted s a) a := by
  have cmp : bcond .BGEU 17 (s.regs.get 9) = decide (k < 18) := by
    rw [h.order,bcond,BitVec.ult_eq_decide,ord_nat (by omega),Bool.eq_iff_iff]
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
    change (¬17 < k) ↔ _
    omega
  refine ⟨?_,⟨h.toActive.toLive.change (t := accepted s a) rfl rfl ?_,h.dst,rfl,h.order⟩⟩
  · apply Instruction.link (ops := rv_ops% success) (by kernel_rfl)
    erw [PadIntegral.move a (by exact h.addr rfl),PadIntegral.literal 17,
      PadIntegral.branch (dest := tailPC) _ (by decide +kernel) (by exact cmp) (by kernel_rfl)]
    simp only [decide_eq_true_eq]
    rfl
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {p : Program GF} (m : Machine p w)
include m

theorem select (h : Reply w x d k r s again (some a)) (small : k < 32) :
    Exec p (returnPC again) s (nextPC k) (accepted s a) ∧ Accepted w x d k r (accepted s a) a := by
  obtain ⟨run,yes⟩ := compareRun h small
  refine ⟨m.linear (run_chain (checkRun h.tag again) run) ?_,yes⟩
  intro i hi
  cases again <;>
    simp only [check,Bool.false_eq_true,ite_false,ite_true,Transfer.rows,code,List.map_append,
      List.mem_append] at hi ⊢ <;> grind only

theorem stop (h : Live w x r d s) :
    ∃ t, Exec p popPC s (jumpPc (r.get 1)) t ∧ Result w x d r s.mem t := by
  refine ⟨_,m.linear (popRun h) ?_,restored_regs h.upper,.refl _ _,h.holds⟩
  intro i hi
  simp only [Transfer.rows,code,List.map_append,List.mem_append] at hi ⊢
  grind only

theorem smallPath (h : Reply w x d k r s again (some a)) (room : Room w.reserve d k)
    (fits : k < 18) (send : w.insert x a k y) :
    ∃ t, Exec p (returnPC again) s (jumpPc (r.get 1)) t ∧ Result w y d r s.mem t := by
  obtain ⟨first,ok⟩ := select m h (by omega)
  rw [nextPC,ite_eq_left fits] at first
  obtain ⟨u,run,args,regs,mem⟩ := tailRun ok.toLive ok.dst ok.addr ok.order
  have pass := m.linear run (by
    intro i hi
    simp only [Transfer.rows,code,List.map_append,List.mem_append] at hi ⊢
    grind only)
  have same : u.mem = s.mem := mem
  have lo := room.lower
  obtain ⟨t,path,done⟩ := m.calls.insert send fits (by omega) room.upper room.aligned
    (same.symm ▸ h.holds) (same.symm ▸ h.space) args
  rw [regs 1 (by decide)] at path
  exact ⟨t,(first.trans pass).trans path,regs.trans done.regs,same ▸ done.effect,done.holds⟩

end M0.Runtime.Kspace.Pool.Transfer.Caller
