import M0.Runtime.Kspace.Table.Largest.Iterator

/-! Restore the return PC from the caller's saved register. Neither
the iterator stores nor the alignment scratch can overwrite it. -/
namespace M0.Runtime.Kspace.Table.Largest
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open PadIntegral (Read)

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

variable {s t u v : State} {pa va n : PAddr} {d o : Nat}

def published (s : State) (d o : Nat) (pa va n : PAddr) :=
  written (tested s d va n) o pa va n

def result (s : State) (d o : Nat) (pa va n : PAddr) :=
  ((published s d o pa va n).set 1 (s.regs.get 1)).set 2 (Stack.addr d)

variable (h : Ready s d o pa va n)
include h

theorem recover :
    Read imageBank (published s d o pa va n).mem (sp d + 8) 8 (s.regs.get 1) := by
  have write := h.layout.write (tested s d va n) pa va n
  have retAddr := h.layout.returnSlot
  have eq := retAddr.2
  unfold ret at eq
  have first := h.layout.resultSlot
  have := h.layout.above
  have := h.layout.room
  exact ⟨retAddr.1.1,write.keep (savedRA h) (.inr (by omega))⟩

theorem restore :
    Early.run restorePC (published s d o pa va n) leave imageBank =
      some (jumpPc (s.regs.get 1),result s d o pa va n) := by
  have adj : sp d + 16 = Stack.addr d := by
    change Stack.addr (d-16) + BitVec.ofNat 64 16 = _
    rw [Stack.plus,Nat.sub_add_cancel h.layout.room]
  apply Instruction.link (ops := rv_ops% leave) (by kernel_rfl)
  erw [PadIntegral.load (op := .ld) (recover h),PadIntegral.adjust (Stack.addr d) (by exact adj),
    PadIntegral.jump (dest := jumpPc (s.regs.get 1)) (by rfl)]
  rfl

theorem execute : Early.run entry s sites imageBank =
    some (jumpPc (s.regs.get 1),result s d o pa va n) :=
  Early.run_chain (checked h) (Early.run_chain (writeRun h) (restore h))

theorem post : Post s (result s d o pa va n) d o pa va n := by
  have first := frame h.layout s va n
  have write := h.layout.write (tested s d va n) pa va n
  refine ⟨iterator h,rfl,fun ok => write.has (first.has (h.space ok)),?_,_,first,write⟩
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  obtain ⟨i,j,l⟩ := hk
  by_cases one : k = 1
  · subst k
    rfl
  simp only [result,published,written,tested,State.set,RegMap.get,RegMap.set,ite_eq_right i,
    ite_eq_right j,ite_eq_right l,ite_eq_right one]

end M0.Runtime.Kspace.Table.Largest
