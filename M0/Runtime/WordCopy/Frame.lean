import M0.Runtime.WordCopy.Frame.Enter

/-! The existing memcpy register model now applies at a dynamic
call site. The loop callback only has to preserve registers other
than its two advancing pointers and its loaded word. -/
namespace M0.Runtime.WordCopy.Frame
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open M0.KernelInit.Processors.Sites

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

variable {dst src : PAddr} {n : Nat} {s t u : State} {bank : RamBank}

open PadIntegral (adjust move branch)
open Kspace.Pool.Transfer.Caller (andi)

def started (s : State) (dst src : PAddr) (n : Nat) : State :=
  ⟨(call s dst src n).initial s.regs,s.mem⟩

def returned (s t : State) (dst src : PAddr) (n : Nat) : State :=
  ⟨(call s dst src n).returned t.regs,t.mem⟩

theorem prepareRun (h : Args s dst src n) :
    Early.run (rv_pc% KA.memcpyImpl [16]) (aligned s dst) prepare bank =
      some (loopPC,started s dst src n) := by
  have ptr : s.regs.get 11 + 0 = src := (BitVec.add_zero _).trans h.source
  have size : s.regs.get 12 - 0 = bytes n := (BitVec.sub_zero _).trans h.len
  apply Instruction.link (ops := rv_ops% prepare) (by kernel_rfl)
  erw [Segment.add src (by exact ptr),Steps.sub (bytes n) (by exact size),
    andi (bytes n) (by exact rounded n),andi 0 (by exact mask h.readAligned),
    Segment.add (dst + bytes n),
    branch (dest := rv_pc% KA.memcpyImpl [44]) true (by decide +kernel) (by rfl) (by kernel_rfl),
    branch (dest := rv_pc% KA.memcpyImpl [106]) false (by decide +kernel)
      (by exact done h) (by kernel_rfl),move src]
  rfl

theorem start (s : State) (dst src : PAddr) (n : Nat) :
    Window s (started s dst src n) dst src n := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro k other
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at other
  obtain ⟨sp,tmp,a1,a2,a3,a4,a5,a6,_⟩ := other
  simp only [started,Geometry.Move.Call.initial,RegMap.get,RegMap.set,ite_eq_right sp,
    ite_eq_right tmp,ite_eq_right a1,ite_eq_right a2,ite_eq_right a3,ite_eq_right a4,
    ite_eq_right a5,ite_eq_right a6]

theorem enter (h : Args s dst src n) (bank : RamBank := imageBank) :
    ∃ t, Early.run entry s initial bank = some (loopPC,t) ∧ Window s t dst src n ∧
      t.regs.get 14 = dst ∧ t.regs.get 16 = src ∧ t.mem = s.mem :=
  ⟨_,Early.run_chain (Early.run_chain (Early.run_chain (callRun _) (lengthRun h))
    (alignRun h)) (prepareRun h),start _ _ _ _,rfl,rfl,rfl⟩

theorem finishRun (h : Window s t dst src n) :
    Early.run afterPC t final bank = some (jumpPc (s.regs.get 1),returned s t dst src n) := by
  have ptr : t.regs.get 11 + t.regs.get 15 = src + bytes n := by rw [h.start,h.bytes]
  have clear : t.regs.get 12 &&& 7 = 0 := by rw [h.size,full]
  have last : t.regs.get 13 + 0 = dst + bytes n := (BitVec.add_zero _).trans h.stop
  have eq : bcond .BGEU (t.regs.get 13) (dst + bytes n) = true := by rw [h.stop]; exact same _
  have sp : t.regs.get 2 + 16 = s.regs.get 2 := by rw [h.stack,BitVec.sub_add_cancel]
  apply Instruction.link (ops := rv_ops% final) (by kernel_rfl)
  erw [Steps.jump (rv_pc% KA.memcpyImpl [106]),Segment.add (src + bytes n) (by exact ptr),
    andi 0 (by exact clear),Segment.add (dst + bytes n) (by exact last),
    branch (dest := rv_pc% KA.memcpyImpl [116]) true (by decide +kernel)
      (by exact eq) (by kernel_rfl),adjust _ (by exact sp),
    PadIntegral.jump (dest := jumpPc (s.regs.get 1)) (by exact congrArg jumpPc h.link)]
  rfl

theorem leave (h : Window s t dst src n) (bank : RamBank := imageBank) :
    ∃ u, Early.run afterPC t final bank = some (jumpPc (s.regs.get 1),u) ∧
      Restored s u ∧ u.mem = t.mem := by
  refine ⟨_,finishRun h,⟨rfl,h.link,h.keeps 10 (by decide),?_⟩,rfl⟩
  intro k other
  by_cases sp : k = 2
  · subst k; rfl
  have prev := h.keeps k (by exact fun hit => (List.mem_cons.mp hit).elim sp other)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at other
  obtain ⟨_,a1,a2,_,a4,_,_,_⟩ := other
  refine Eq.trans ?_ prev
  simp only [returned,Geometry.Move.Call.returned,RegMap.get,RegMap.set,ite_eq_right sp,
    ite_eq_right a1,ite_eq_right a2,ite_eq_right a4]

end M0.Runtime.WordCopy.Frame
