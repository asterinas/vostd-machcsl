import M0.Runtime.Kspace.Table.DirectMap.Tail.Spec

/-! Recover the original frame before the non-linking JALR. Its
destination and the width of every saved-register load come from
the checked snapshot. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Tail
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow Iris
open PadIntegral (Read)
open M0.Runtime.Kspace.Table.DirectMap.Enter (sp slots)

set_option maxRecDepth 65536
set_option maxHeartbeats 1700000

variable {s t : State} {r : RegMap} {d : Nat}

def tested (s : State) := (s.set 10 2).set 11 2
def passed (s : State) := (tested s).set 10 (s.regs.get 8)
def restored (s : State) (r : RegMap) : State :=
  ⟨Callee.Epilogue.result slots r (passed s).regs,s.mem⟩
def result (s : State) (r : RegMap) : State :=
  (restored s r).set 6 (PcRel.upper callPC exitPC)

theorem testRun (h : Ready s r d) :
    Early.run entry s test imageBank = some (argPC,tested s) := by
  apply Instruction.link (ops := rv_ops% test) (by kernel_rfl)
  erw [PadIntegral.load (op := .ld) h.empty (by exact congrArg (· + 24) h.stack),
    PadIntegral.literal 2,PadIntegral.branch (dest := argPC) true
      (by decide +kernel) (by kernel_rfl) (by kernel_rfl)]
  rfl

theorem argRun (s : State) :
    Early.run argPC (tested s) arg imageBank = some (popPC,passed s) := by
  apply Instruction.link (ops := rv_ops% arg) (by kernel_rfl)
  erw [PadIntegral.move (s.regs.get 8)]
  rfl

theorem popRun (h : Ready s r d) :
    Early.run popPC (passed s) pop imageBank = some (callPC,restored s r) := by
  have stack : (passed s).regs.get 2 = sp d := h.stack
  have base : (Borrow.Finish.restored r (passed s).regs slots).get 2 +
      (160#12).signExtend 64 = r.get 2 := by
    rw [Callee.Epilogue.read,ite_eq_right (by decide +kernel : (2 : Reg) ∉ slots.map Prod.fst)]
    exact (congrArg (· + BitVec.ofNat 64 160) stack).trans
      ((Stack.plus (d-160) 160).trans
        ((congrArg Stack.addr (Nat.sub_add_cancel h.lower)).trans h.caller.symm))
  apply Instruction.link (ops := Borrow.Finish.loads popPC slots ++
    [⟨popPC+24,callPC,.core (.simple (.addi 2 2 160))⟩]) (by kernel_rfl)
  erw [Borrow.Finish.popAt 2 (r := r) (q := (passed s).regs) (m := s.mem)
      (by decide +kernel) (by rw [stack]; exact h.saved),
    PadIntegral.adjust (r.get 2) base]
  rfl

theorem callRun (s : State) (r : RegMap) :
    Early.run callPC (restored s r) call imageBank = some (exitPC,result s r) := by
  apply Instruction.link (ops := rv_ops% call) (by kernel_rfl)
  erw [PadIntegral.core 6 (PcRel.upper callPC exitPC)]
  kernel_rfl

theorem execute (h : Ready s r d) :
    Early.run entry s sites imageBank = some (exitPC,result s r) :=
  Early.run_chain (Early.run_chain (testRun h) (argRun s))
    (Early.run_chain (popRun h) (callRun s r))

theorem asRestored (s : State) (r : RegMap) (k : BitVec 5) (ne : k ≠ 6) :
    (result s r).regs.get k =
      if k = 2 ∨ k ∈ slots.map Prod.fst then r.get k else (passed s).regs.get k := by
  rw [← Callee.Epilogue.regs]
  simp only [result,restored,State.set,RegMap.get,RegMap.set,ite_eq_right ne]

theorem post (s : State) (r : RegMap) : Post s (result s r) r := by
  refine ⟨rfl,rfl,rfl,rfl,?_,?_⟩
  · intro k hit
    have ne : k ≠ 6 := fun eq => (by decide +kernel : (6 : Reg) ∉ slots.map Prod.fst)
      (eq ▸ hit)
    rw [asRestored s r k ne,ite_eq_left (.inr hit)]
  intro k out miss
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at out
  rw [asRestored s r k out.2.1,ite_eq_right (not_or.mpr ⟨out.1,miss⟩)]
  simp only [passed,tested,State.set,RegMap.get,RegMap.set,ite_eq_right out.2.2.1,
    ite_eq_right out.2.2.2]

end M0.Runtime.Kspace.Table.DirectMap.Tail
