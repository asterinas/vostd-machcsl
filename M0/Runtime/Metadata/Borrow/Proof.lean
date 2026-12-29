import M0.Runtime.Metadata.Borrow.Stores
import M0.Runtime.PadIntegral.Steps

/-! Marshal the closure environment, call the borrower, and save every
callee-saved register before the first call into the preemption helper. -/
namespace M0.Runtime.Metadata.Borrow
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation

set_option maxHeartbeats 1000000
set_option maxRecDepth 65536

open M0.Early.Instruction (execute)
open PadIntegral (move adjust)
open M0.Bare

def ops : List Instruction :=
  let p := Descriptor.exitPC
  let e := entry
  storeOps p fields ++
   (⟨p+4,p+6,.core (.simple (.addi 10 2 24))⟩ ::
    ⟨p+6,p+8,.core (.simple (.addi 11 2 32))⟩ ::
    ⟨p+8,p+10,.core (.simple (.addi 12 2 16))⟩ ::
    (storeOps (p+10) captures ++
     (⟨p+16,p+18,.core (.simple (.addi 10 2 88))⟩ ::
      ⟨p+18,p+22,.core (.simple (.auipc 1 (PcRel.hi20 (p+18) entry)))⟩ ::
      ⟨p+22,p+26,.core (.jalr 1 1 (PcRel.lo12 (p+18) entry))⟩ ::
      ⟨e,e+2,.core (.simple (.addi 2 2 0xf20))⟩ ::
      (storeOps (e+2) callee ++
       [⟨e+28,e+30,.core (.simple (.add 8 0 10))⟩,
        ⟨e+30,e+34,.core (.simple (.auipc 1 (PcRel.hi20 (e+30) guardPC)))⟩,
        ⟨e+34,e+38,.core (.jalr 1 1 (PcRel.lo12 (e+30) guardPC))⟩]))))

theorem linked : sites.map Site.instruction = ops := by kernel_rfl

variable {m : Memory} {r : RegMap} {pc npc : PAddr} {rest : List Instruction}
    {k : BitVec 12} {d : Reg}

private theorem address (v : PAddr) (eq : r.get 2 + k.signExtend 64 = v := by rfl)
    (nz : d ≠ 0 := by decide) :
    execute imageBank pc ⟨r,m⟩ (⟨pc,npc,.core (.simple (.addi d 2 k))⟩::rest) =
      execute imageBank npc ⟨r.set d v,m⟩ rest := by
  simp only [execute,ite_true,Act.run,Action.compute,computeSimple,applyWord_eq,
    eq,ite_eq_left nz,Option.map_some,Option.bind_some]

private theorem call {hi : BitVec 20} {endPc : PAddr} (dest : PAddr)
    (eq : jumpPc (pc + BitVec.signExtend 64 (hi ++ 0#12) + k.signExtend 64) = dest :=
      by decide +kernel) :
    execute imageBank pc ⟨r,m⟩ (⟨pc,npc,.core (.simple (.auipc 1 hi))⟩ ::
      ⟨npc,endPc,.core (.jalr 1 1 k)⟩::rest) =
      execute imageBank dest
        ⟨(r.set 1 (pc + BitVec.signExtend 64 (hi ++ 0#12))).set 1 endPc,m⟩ rest := by
  rw [← eq]
  simp only [execute,ite_true,Act.run,Action.compute,computeSimple,withWord_eq,
    ite_eq_right (by decide : (1 : Reg) ≠ 0),ite_eq_left (by decide : (1 : Reg) ≠ 0),
    Option.map_some,Option.bind_some]
  rfl

private theorem executeAll (h : CanStore m (writes r)) :
    execute imageBank Descriptor.exitPC ⟨r,m⟩ ops =
      some (guardPC,⟨finalRegs r,install m (writes r)⟩) := by
  unfold writes at h ⊢
  obtain ⟨a,b⟩ := CanStore.split h
  obtain ⟨c,d⟩ := CanStore.split b
  rw [install_append,install_append]
  unfold ops
  erw [push a,address (r.get 2+24),address (r.get 2+32),address (r.get 2+16),
    push c,address (r.get 2+88),call entry,
    adjust (r.get 2+(-224)) (by rfl),push d,move (r.get 2+88),
    call guardPC]
  rfl

private theorem postOf {s t : State} (h : Ready s)
    (r : t.regs = finalRegs s.regs) (e : t.mem = install s.mem (writes s.regs)) :
    Post s t := by
  refine ⟨r,?_,?_,?_⟩
  · rw [e]
    exact saved (us := writes s.regs) h.slots h.distinct
  · rw [e]
    exact installed s.mem (writes s.regs)
  intro a k x hw away
  rw [e]
  exact preserve (writes s.regs) hw away

theorem run {s : State} (h : Ready s) :
    ∃ t, Early.run Descriptor.exitPC s sites imageBank = some (guardPC,t) ∧ Post s t := by
  have slots : CanStore s.mem (writes s.regs) := h.slots
  let t := State.mk (finalRegs s.regs) (install s.mem (writes s.regs))
  refine ⟨t,?_,?_⟩
  · apply Instruction.link linked
    exact executeAll (m := s.mem) (r := s.regs) slots
  exact postOf h rfl rfl

end M0.Runtime.Metadata.Borrow
