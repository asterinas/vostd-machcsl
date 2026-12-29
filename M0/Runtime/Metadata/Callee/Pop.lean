import M0.Runtime.Metadata.Callee.Frame
import M0.Runtime.Metadata.Borrow.Finish.Proof

/-! Restore the thirteen saved registers and reclaim the entire
frame. The incoming stack pointer and return address may vary. -/
namespace M0.Runtime.Metadata.Callee.Frame
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Borrow

set_option maxRecDepth 65536
set_option maxHeartbeats 1500000

def restoreOps (size : BitVec 12) (pc : PAddr) : List Instruction :=
  Finish.loads pc (slots size) ++
    [⟨pc+26,pc+28,.core (.simple (.addi 2 2 size))⟩,
     ⟨pc+28,pc+30,.core (.jalr 0 1 0)⟩]

def restored (size : BitVec 12) (r q : RegMap) :=
  (Finish.restored r q (slots size)).set 2 (r.get 2)

variable {r q : RegMap} {m : Memory} {sp pc ra : PAddr} {size : BitVec 12}

theorem restore {xs : List Site} (decoded : xs.map Site.instruction = restoreOps size pc)
    (saved : Saved size sp r m) (ptr : q.get 2 = sp)
    (base : sp + size.signExtend 64 = r.get 2) (ret : jumpPc (r.get 1) = ra) :
    Early.run pc ⟨q,m⟩ xs imageBank = some (ra,⟨restored size r q,m⟩) := by
  have stack : (Finish.restored r q (slots size)).get 2 + size.signExtend 64 = r.get 2 := by
    change q.get 2 + _ = _
    rw [ptr,base]
  apply Instruction.link decoded
  unfold restoreOps
  erw [Finish.popAt 2 (r := r) (valid size) (by rw [ptr]; exact saved),
    PadIntegral.adjust (r.get 2) stack,PadIntegral.jump (dest := ra) (by exact ret)]
  rfl

theorem restored_regs (size : BitVec 12) (r q : RegMap) :
    ∀ k ∈ [1,2,8,9,18,19,20,21,22,23,24,25,26,27], (restored size r q).get k = r.get k := by
  intro k hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

end M0.Runtime.Metadata.Callee.Frame
