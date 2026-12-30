import M0.Runtime.Metadata.Callee.Pop
import M0.Runtime.Metadata.Steps

/-! Both copies of `alloc_chunk` move the payload before restoring s3.
The empty path falls through. The success path sets the tag and jumps
over the search code to the same move and thirteen-register restore. -/
namespace M0.Runtime.Kspace.Pool.ChunkReturn
open MachCSL M0.Early M0.Mapped Allocation Metadata
open Callee.Frame (Saved restored restored_regs restoreOps restore)

set_option maxHeartbeats 1800000
set_option maxRecDepth 65536

def movePC (success : Bool) (pc : PAddr) := if success then pc+62 else pc+2

def resultOps (success : Bool) (pc : PAddr) : List Instruction :=
  let move := movePC success pc
  let tag := if success then
    [Instruction.mk pc (pc+2) (.core (.simple (.addi 10 0 1))),
      ⟨pc+2,pc+4,.jump 0 60⟩]
    else [⟨pc,pc+2,.core (.simple (.addi 10 0 0))⟩]
  tag ++ [⟨move,move+2,.core (.simple (.add 11 0 19))⟩]

def result (success : Bool) (r : RegMap) :=
  (r.set 10 (if success then 1 else 0)).set 11 (r.get 19)

structure Post (success : Bool) (s : State) (r : RegMap) (t : State) : Prop where
  a0 : t.regs.get 10 = if success then 1 else 0
  a1 : t.regs.get 11 = s.regs.get 19
  gp : t.regs.get 3 = s.regs.get 3
  regs : ∀ k ∈ [1,2,8,9,18,19,20,21,22,23,24,25,26,27], t.regs.get k = r.get k
  mem : t.mem = s.mem

variable {success : Bool} {pc ret sp : PAddr} {size : BitVec 12} {s : State}
    {r : RegMap} {tag pop : List Site}

private theorem prepare (decoded : tag.map Site.instruction = resultOps success pc)
    (aligned : success → (movePC success pc).toNat % 2 = 0) (s : State) :
    Early.run pc s tag imageBank =
      some (movePC success pc + 2,⟨result success s.regs,s.mem⟩) := by
  apply Instruction.link decoded
  cases success
  · simp only [resultOps,movePC,Bool.false_eq_true,ite_false,List.cons_append,List.nil_append]
    erw [PadIntegral.literal 0,PadIntegral.move (s.regs.get 19)]
    rfl
  simp only [resultOps,movePC,ite_true,List.cons_append,List.nil_append]
  erw [PadIntegral.literal 1,Steps.jump (pc+62) (by rw [BitVec.add_assoc]; rfl) (aligned rfl),
    PadIntegral.move (s.regs.get 19)]
  rfl

theorem runAt (decoded : tag.map Site.instruction = resultOps success pc)
    (aligned : success → (movePC success pc).toNat % 2 = 0)
    (restoreCode : pop.map Site.instruction = restoreOps size (movePC success pc + 2))
    (saved : Saved size sp r s.mem) (ptr : s.regs.get 2 = sp)
    (base : sp + size.signExtend 64 = r.get 2) (jump : jumpPc (r.get 1) = ret) :
    ∃ t, Early.run pc s (tag ++ pop) imageBank = some (ret,t) ∧ Post success s r t := by
  let q := result success s.regs
  have done := restore (q := q) restoreCode saved (show q.get 2 = sp from ptr) base jump
  exact ⟨_,run_chain (prepare decoded aligned s) done,rfl,rfl,rfl,restored_regs size r q,rfl⟩

end M0.Runtime.Kspace.Pool.ChunkReturn
