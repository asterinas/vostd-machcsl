import M0.Runtime.Metadata.Callee.Frame
import M0.Runtime.Metadata.Callee.Epilogue

/-! Restore the thirteen saved registers and reclaim the entire
frame. The incoming stack pointer and return address may vary. -/
namespace M0.Runtime.Metadata.Callee.Frame
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Borrow

set_option maxRecDepth 65536
set_option maxHeartbeats 1500000

def restoreOps (size : BitVec 12) := Epilogue.ops size (slots size)

def restored (size : BitVec 12) (r q : RegMap) :=
  (Finish.restored r q (slots size)).set 2 (r.get 2)

variable {r q : RegMap} {m : Memory} {sp pc ra : PAddr} {size : BitVec 12}

theorem restore {xs : List Site} (decoded : xs.map Site.instruction = restoreOps size pc)
    (saved : Saved size sp r m) (ptr : q.get 2 = sp)
    (base : sp + size.signExtend 64 = r.get 2) (ret : jumpPc (r.get 1) = ra) :
    Early.run pc ⟨q,m⟩ xs imageBank = some (ra,⟨restored size r q,m⟩) := by
  exact Epilogue.run (r := r) (q := q) (size := size) (slots := slots size) decoded
    (by rw [ptr]; exact saved) (by rw [ptr,base]) ret (valid size) (by exact List.mem_cons_self)

theorem restored_regs (size : BitVec 12) (r q : RegMap) :
    ∀ k ∈ [1,2,8,9,18,19,20,21,22,23,24,25,26,27], (restored size r q).get k = r.get k := by
  intro k hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

end M0.Runtime.Metadata.Callee.Frame
