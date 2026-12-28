import M0.Runtime.Metadata.Borrow.Guard.Spec
import M0.Runtime.PadIntegral.Steps

/-! The helper computes the offset of PREEMPT_INFO relative to the image's
CPU-local template, adds it to gp, and increments exactly one word. -/
namespace M0.Runtime.Metadata.Borrow.Guard
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation
open M0.Early.Instruction (execute)
open PadIntegral (core move jump)

set_option maxHeartbeats 1200000
set_option maxRecDepth 32768

def ops : List Instruction :=
  let p := guardPC
  [⟨p+8,p+10,.core (.simple (.add 10 0 3))⟩,
   ⟨p+10,p+14,.core (.simple (.auipc 11 0x23))⟩,
   ⟨p+14,p+18,.core (.simple (.auipc 12 0x24))⟩,
   ⟨p+18,p+22,.core (.simple (.addi 11 11 0x438))⟩,
   ⟨p+22,p+26,.core (.simple (.addi 12 12 0x9ac))⟩,
   ⟨p+26,p+28,.core (.simple (.sub 12 12 11))⟩,
   ⟨p+28,p+30,.core (.simple (.add 10 10 12))⟩,
   ⟨p+30,p+32,.load .lw 11 10 0⟩,
   ⟨p+32,p+34,.core (.simple (.addi 11 11 1))⟩,
   ⟨p+34,p+36,.store .sw 10 11 0⟩,
   ⟨p+36,p+38,.core (.jalr 0 1 0)⟩]

theorem linked : body.map Site.instruction = ops := by kernel_rfl

theorem lowWord (x : BitVec 32) : Store.sw.value (x.signExtend 64 + 1) = x+1 := by
  change (x.signExtend 64 + 1).extractLsb' 0 32 = _
  rw [BitVec.extractLsb'_add (by decide)]
  change (x.signExtend 64).extractLsb' 0 32 + 1 = x + 1
  congr 1
  ext i hi
  simp [BitVec.getElem_extractLsb',BitVec.getLsbD_signExtend,hi]
  omega

variable {r : RegMap} {m : Memory} {pc npc : PAddr} {rest : List Instruction}
    {x : BitVec 32} {s : State}

private theorem addBase (v : PAddr) (eq : r.get 10 + r.get 12 = v := by rfl) :
    execute imageBank pc ⟨r,m⟩ (⟨pc,npc,.core (.simple (.add 10 10 12))⟩::rest) =
      execute imageBank npc ⟨r.set 10 v,m⟩ rest := by
  simp only [execute,ite_true,Act.run,Action.compute,computeSimple,applyWord_eq,
    eq,ite_eq_left (by decide : (10 : Reg) ≠ 0),Option.map_some,Option.bind_some]

private theorem increment (v : PAddr) (eq : r.get 11 = v := by rfl) :
    execute imageBank pc ⟨r,m⟩ (⟨pc,npc,.core (.simple (.addi 11 11 1))⟩::rest) =
      execute imageBank npc ⟨r.set 11 (v+1),m⟩ rest := by
  simp only [execute,ite_true,Act.run,Action.compute,computeSimple,applyWord_eq,
    eq,ite_eq_left (by decide : (11 : Reg) ≠ 0),Option.map_some,Option.bind_some]
  rfl

private theorem save (h : Ready x s) :
    execute imageBank pc ⟨result s.regs x,s.mem⟩ (⟨pc,npc,.store .sw 10 11 0⟩::rest) =
      execute imageBank npc
        ⟨result s.regs x, put (physical (counter s.regs)) 4 (x+1) s.mem⟩ rest := by
  have addr : (result s.regs x).get 10 + BitVec.signExtend 64 0#12 = counter s.regs := by
    change counter s.regs + 0 = _
    exact BitVec.add_zero _
  erw [execute,ite_eq_left rfl,Allocation.store (op := .sw) addr rfl h.covered ⟨x,h.word⟩,Option.bind_some]
  have eq : (result s.regs x).get 11 = x.signExtend 64 + 1 := by rfl
  rw [eq,lowWord]
  rfl

private theorem executeAll (h : Ready x s) :
    execute imageBank (guardPC+8) (s.set 10 0) ops =
      some (jumpPc (s.regs.get 1),
        ⟨result s.regs x, put (physical (counter s.regs)) 4 (x+1) s.mem⟩) := by
  unfold ops
  erw [move (s.regs.get 3),core 11 (guardPC+10+0x23000),core 12 (guardPC+14+0x24000),
    core 11 (guardPC+10+0x23000+0x438),core 12 (guardPC+14+0x24000+(-0x654)),core 12 0x578,
    addBase (counter s.regs)]
  have addr : (addressRegs s.regs).get 10 + BitVec.signExtend 64 0#12 = counter s.regs := by
    change counter s.regs + 0 = _
    exact BitVec.add_zero _
  erw [PadIntegral.load (op := .lw) (x := x) ⟨h.covered,h.word⟩ addr,
    increment (x.signExtend 64),save h]
  exact jump rfl

theorem run (h : Ready x s) :
    ∃ t, Early.run (guardPC+8) (s.set 10 0) body imageBank =
      some (jumpPc (s.regs.get 1),t) ∧ Post x s t := by
  refine ⟨_, Instruction.link linked (executeAll h), rfl, rfl, ?_, ?_⟩
  · exact Allocation.same ⟨x,h.word⟩ (x+1)
  exact Writes.store _ _ _ _

end M0.Runtime.Metadata.Borrow.Guard
