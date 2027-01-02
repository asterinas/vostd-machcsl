import M0.Runtime.Kspace.Table.Boot.KernelExit.Spec
import MachCSL.Binary.Bind

/-! The saved words are read independently of their values. The proof
requires neither a particular DTB nor a choice of initial guard count. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelExit
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Report (Word)
open PadIntegral (Read)
open Iris Iris.BI Iris.ProofMode

set_option maxHeartbeats 2800000
set_option maxRecDepth 65536

variable {s u : State} {m : Memory} {sp gp : PAddr} {r : RegMap} {x : BitVec 32}

/-- Recover precisely the values present at the eleven spill offsets.
The value for a register with no slot is never used by the restore. -/
theorem savedOfSpace (fits : Fits sp)
    (space : ∀ c ∈ slots, Has m (physical (sp + c.2.signExtend 64)) 8) :
    ∃ r, Saved m sp r := by
  let value (off : BitVec 12) : PAddr :=
    ((Early.access (physical (sp + off.signExtend 64)) 8 none m).map Prod.fst).getD 0
  let regs : RegMap := fun i => if i = 2 then sp + 416 else value ((slots.lookup i).getD 0)
  refine ⟨regs,rfl,?_⟩
  intro c mem
  obtain ⟨valid,_⟩ := fits c mem
  obtain ⟨word,read⟩ := space c mem
  have check := (by decide +kernel : ∀ c ∈ slots, c.1 ≠ 0 ∧ c.1 ≠ 2 ∧
    slots.lookup c.1 = some c.2) c mem
  refine ⟨valid,?_⟩
  rw [RegMap.get_ne _ _ check.1]
  simp only [regs,ite_eq_right check.2.1,check.2.2,Option.getD_some,value]
  unfold Word at read ⊢
  rw [read]
  rfl

theorem popRun (saved : Saved s.mem (s.regs.get 2) r) :
    Early.run KernelStart.restorePC s pop imageBank =
      some (returnPC,⟨Callee.Epilogue.result slots r s.regs,s.mem⟩) := by
  let p := KernelStart.restorePC + BitVec.ofNat 64 (slots.length * 2)
  have valid : ∀ c ∈ slots, c.1 ≠ 0 ∧ c.1 ≠ 2 := by decide +kernel
  have same : (Finish.restored r s.regs slots).get 2 + (416#12).signExtend 64 = r.get 2 := by
    rw [Callee.Epilogue.read,ite_eq_right (by decide +kernel : (2 : BitVec 5) ∉ slots.map Prod.fst)]
    exact saved.1.symm
  apply Instruction.link (ops := Finish.loads KernelStart.restorePC slots ++
    [⟨p,returnPC,.core (.simple (.addi 2 2 416))⟩]) (by unfold p; kernel_rfl)
  erw [Finish.popAt 2 valid saved.2,PadIntegral.adjust (r.get 2) same]
  rfl

theorem afterGuard (h : Ready s sp gp x r) (out : Guard.PostAt .leave x s u) :
    Saved u.mem (u.regs.get 2) r := by
  have stack : u.regs.get 2 = sp := by rw [out.regs]; exact h.stack
  rw [stack]
  refine ⟨h.saved.1,?_⟩
  intro c hit
  obtain ⟨ok,word⟩ := h.saved.2 c hit
  have hi := (h.fits c hit).2
  exact ⟨ok,out.writes.keep word (.inr (Nat.le_trans hi h.high))⟩

theorem post (h : Ready s sp gp x r) (out : Guard.PostAt .leave x s u) :
    Post s ⟨Callee.Epilogue.result slots r u.regs,u.mem⟩ sp gp x r := by
  refine ⟨?_,?_,?_,?_,out.writes⟩
  · exact h.saved.1
  · dsimp only
    rw [Callee.Epilogue.regs,ite_eq_right (by decide +kernel),out.regs]
    exact h.base
  · intro i mem
    exact (Callee.Epilogue.regs _ _ _ _).trans (ite_eq_left (Or.inr mem))
  rw [BitVec.sub_eq_add_neg]
  exact out.updated

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf} {K : IProp GF}

theorem valid (cpu : CPU) (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (h : Ready s sp gp x r) :
    (contract (GF := GF) cpu s sp gp x r).Valid phys K cpu cfg := by
  have path := Guard.validWith cpu hc image access .leave h.counter
  unfold Binary.Contract.Valid at path ⊢
  dsimp only [Guard.contractAt,contract,rows,Guard.releaseRows,Guard.pc,Guard.releasePC] at path ⊢
  rw [h.ra,show jumpPc KernelStart.restorePC = KernelStart.restorePC by decide +kernel] at path
  refine Binary.path.bind (post := Guard.PostAt .leave x s) (own := fun u : State => u.own cpu) path ?_
  intro u guard
  have step := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (popRun (afterGuard h guard))
  apply step.consequence .rfl
  iintro H
  iexists _
  iframe H
  ipureintro
  exact post h guard

end M0.Runtime.Kspace.Table.Boot.KernelExit
