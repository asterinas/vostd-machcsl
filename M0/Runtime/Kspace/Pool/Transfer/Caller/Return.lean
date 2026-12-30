import M0.Runtime.Kspace.Pool.Transfer.Caller.Stack

/-! The ordinary return and the tail insertion both restore the same
seven words. The tail path places all three arguments before restoring
the registers, leaving the original return PC in ra. -/
namespace M0.Runtime.Kspace.Pool.Transfer.Caller
open MachCSL M0.Early Allocation Metadata Metadata.Borrow

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

variable {α : Type} {w : Model α} {x : α} {r : RegMap} {d k : Nat} {s : State}
    {a : PAddr}

def restored (r q : RegMap) := (Borrow.Finish.restored r q slots).set 2 (r.get 2)
def returned (r : RegMap) (s : State) : State := ⟨restored r s.regs,s.mem⟩
def tailArgs (s : State) (dst a : PAddr) (k : Nat) :=
  ((s.set 10 dst).set 11 a).set 12 (ord k)
def delegated (r : RegMap) (s : State) : State :=
  (returned r s).set 6 (rv_pc% KA.balanceToLocal [79])

theorem restored_regs {q : RegMap} (h : Upper r q) : Restored r (restored r q) := by
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | rfl | exact h _ (by decide)

private def adjust (pc : PAddr) (ops : List Instruction) :=
  Borrow.Finish.loads pc slots ++
    (⟨pc+14,pc+16,.core (.simple (.addi 2 2 64))⟩ :: ops)

private theorem restore (h : Live w x r d s) (pc : PAddr) (ops : List Instruction) :
    Instruction.execute imageBank pc s (adjust pc ops) =
      Instruction.execute imageBank (pc+16) (returned r s) ops := by
  have eq : (Borrow.Finish.restored r s.regs slots).get 2 + (64#12).signExtend 64 = r.get 2 := by
    change s.regs.get 2 + _ = _
    rw [h.stack,h.caller,frame,BitVec.add_assoc]
    exact BitVec.add_zero _
  unfold adjust
  erw [Borrow.Finish.popAt 2 (r := r) (by decide +kernel)
    (by rw [h.stack]; exact h.saved),PadIntegral.adjust (r.get 2) eq]
  rfl

theorem popRun (h : Live w x r d s) :
    Early.run popPC s pop imageBank = some (jumpPc (r.get 1),returned r s) := by
  apply Instruction.link (ops := adjust popPC
    [⟨popPC+16,popPC+18,.core (.jalr 0 1 0)⟩]) (by kernel_rfl)
  rw [restore h]
  exact PadIntegral.jump (by rfl)

theorem tailRun (h : Live w x r d s) (dst : s.regs.get 8 = w.dst)
    (addr : s.regs.get 18 = a) (order : s.regs.get 9 = ord k) :
    ∃ t, Early.run tailPC s (tail ++ Transfer.restore) imageBank = some (KA.localInsertChunk,t) ∧
      Args t w.dst a (Stack.addr d) k ∧ Restored r t.regs ∧ t.mem = s.mem := by
  let u := tailArgs s w.dst a k
  have before : Early.run tailPC s tail imageBank = some (restorePC,u) := by
    apply Instruction.link (ops := rv_ops% tail) (by kernel_rfl)
    erw [PadIntegral.move w.dst (by exact dst),PadIntegral.move a (by exact addr),
      PadIntegral.move (ord k) (by exact order)]
    rfl
  have ready : Live w x r d u := by
    apply h.change (t := u) rfl rfl
    intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  refine ⟨delegated r u,run_chain before ?_,⟨h.caller,rfl,rfl,rfl⟩,?_,rfl⟩
  · apply Instruction.link (ops := adjust restorePC
      [⟨restorePC+16,restorePC+20,.core (.simple (.auipc 6 0))⟩,
       ⟨restorePC+20,restorePC+24,.core (.jalr 0 6 0x502)⟩]) (by kernel_rfl)
    rw [restore ready]
    kernel_rfl
  intro i hi
  have ne : i ≠ 6 := (by decide +kernel : ∀ j ∈
    ([1,2,3,8,9,18,19,20,21,22,23,24,25,26,27] : List (BitVec 5)), j ≠ 6) i hi
  have keep := restored_regs ready.upper i hi
  simp only [delegated,returned,State.set,RegMap.get,RegMap.set,ite_eq_right ne]
  exact keep

end M0.Runtime.Kspace.Pool.Transfer.Caller
