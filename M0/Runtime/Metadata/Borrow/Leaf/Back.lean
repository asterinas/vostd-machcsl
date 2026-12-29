import M0.Runtime.Metadata.Borrow.Leaf.Args

/-! Reload the saved page count and select the loop header or the
unlock path. The comparison uses the incremented index. -/
namespace M0.Runtime.Metadata.Borrow.Leaf
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation
open Unwind (rootSP)
open PadIntegral (Read)

set_option maxRecDepth 65536
set_option maxHeartbeats 1400000

def testOps : List Instruction :=
  let p := back
  [⟨p,p+2,.load .ld 10 2 0x30⟩,
   ⟨p+2,p+6,.core (.simple (.branch .BEQ 20 10 ((done - (p+2)).setWidth 13)))⟩]

theorem testDecoded : test.map Site.instruction = testOps := by kernel_rfl

theorem storeDecoded : store.map Site.instruction = [⟨storePC,back,.store .sd 8 10 0⟩] :=
  by kernel_rfl

variable {s t u : State} {bank : RamBank} {a pa n word : PAddr}

theorem Prepared.ret (h : Prepared s t a word) : jumpPc (t.regs.get 1) = storePC := by
  rw [h.regs]
  change jumpPc storePC = _
  decide +kernel

theorem Prepared.cursor (h : Prepared s t a word) (p : PageEntry.Post t u a (byte word)) :
    u.regs.get 8 = s.regs.get 8 := by
  rw [p.keep 8 (by decide),h.regs]; rfl

theorem returnToLoop (h : Ready bank s a pa n word) (arg : Prepared s t a word)
    (pte : PageEntry.Post t u a (byte word)) :
    ∃ v, Early.run back u test imageBank =
      some (dest (s.regs.get 20) n,v) ∧ Post s v a n := by
  have stack : t.regs.get 2 = rootSP := by rw [arg.regs]; exact h.sp
  have sp := pte.stack.trans stack
  have index : u.regs.get 20 = s.regs.get 20 + 1 := by
    rw [pte.keep 20 (by decide),arg.regs]; rfl
  have spill := pte.writes
  rw [Encode.slot,Encode.localSP,stack] at spill
  have read : Read imageBank u.mem (rootSP+48) 8 n :=
    ⟨h.pages.1,spill.keep (arg.writes.keep h.pages.2 (by decide +kernel)) (by decide +kernel)⟩
  refine ⟨⟨u.regs.set 10 n,u.mem⟩,?_,index,?_,rfl,?_,
    fun inside => spill.has (arg.writes.has (h.space inside)),sp,t.mem,arg.writes,spill⟩
  · apply Instruction.link testDecoded
    unfold testOps
    erw [PadIntegral.load (op := .ld) (x := n) read
        (by change u.regs.get 2 + 48 = _; rw [sp]),
      PadIntegral.branch (dest := done) (s.regs.get 20 + 1 == n) (by decide +kernel)
        (by change (u.regs.get 20 == n) = _; rw [index]) (by kernel_rfl)]
    kernel_rfl
  · change u.regs.get 19 = a
    rw [pte.keep 19 (by decide),arg.regs]; rfl
  intro i hi
  have preserve : u.regs.get i = t.regs.get i := by
    apply pte.keep
    simp at hi
    simp [hi]
  have clean : i ≠ 1 ∧ i ≠ 10 ∧ i ≠ 11 ∧ i ≠ 19 ∧ i ≠ 20 := by
    simp at hi
    simp [hi]
  obtain ⟨x1,x10,x11,x19,x20⟩ := clean
  change (u.regs.set 10 n).get i = _
  have same : (u.regs.set 10 n).get i = u.regs.get i := by
    simp only [RegMap.get,RegMap.set,ite_eq_right x10]
  rw [same,preserve,arg.regs]
  simp only [assemble,RegMap.get,RegMap.set,ite_eq_right x1,ite_eq_right x10,ite_eq_right x11,
    ite_eq_right x19,ite_eq_right x20]

end M0.Runtime.Metadata.Borrow.Leaf
