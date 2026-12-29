import M0.Code.Advance
import M0.Runtime.Metadata.Borrow.Walk.Spec
import M0.Runtime.PadIntegral.Steps

/-! Check the nonterminal branch, the register saves and the two ends
of the linear-mapped page interval. No PTE is owned by this proof. -/
namespace M0.Runtime.Metadata.Borrow.Walk
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation
open M0.Early.Instruction (execute)
open PadIntegral (adjust core move branch)
open Root (dfsPC)

set_option maxHeartbeats 1500000
set_option maxRecDepth 32768

def ops : List Instruction :=
  let p := dfsPC
  ⟨p,p+2,.core (.simple (.addi 2 2 0xfa0))⟩ ::
  (storeOps (p+2) callee ++
    [⟨p+20,p+22,.core (.simple (.add 8 0 11))⟩,
     ⟨p+22,p+24,.core (.simple (.addi 11 0 2))⟩,
     ⟨p+24,p+28,.core (.simple (.branch .BLTU 8 11 0x76))⟩,
     ⟨p+28,p+30,.core (.simple (.addi 11 0 0xfff))⟩,
     ⟨p+30,p+34,.core (.simple (.addi 12 8 0xfff))⟩,
     ⟨p+34,p+38,.core (.simple (.lui 13 0xe0000))⟩,
     ⟨p+38,p+40,.core (.simple (.slli 11 11 47))⟩,
     ⟨p+40,p+42,.core (.simple (.srli 13 13 17))⟩,
     ⟨p+42,p+46,.core (.simple (.add 19 10 11))⟩,
     ⟨p+46,p+50,.core (.simple (.sub 20 10 13))⟩,
     ⟨p+50,p+52,.core (.simple (.addi 21 0 1))⟩,
     ⟨p+52,p+56,.core (.simple (.lui 10 0xfff00))⟩,
     ⟨p+56,p+60,.core (.simple (.srli 22 10 8))⟩,
     ⟨p+60,p+64,.core (.andi 9 12 255)⟩,
     ⟨p+64,p+66,.jump 0 8⟩])

theorem linked : sites.map Site.instruction = ops := by kernel_rfl

variable {s t : State} {r : RegMap} {m : Memory}

private theorem executeAll (h : CanStore m (writes r)) (level : 2 ≤ r.get 11) :
    execute imageBank dfsPC ⟨r,m⟩ ops =
      some (loadPC,⟨result r,install m (writes r)⟩) := by
  have enough : (r.get 11).ult 2 = false := by
    rw [BitVec.ult_eq_decide]
    apply decide_eq_false
    exact Nat.not_lt.mpr level
  unfold writes at h
  unfold ops
  erw [adjust (r.get 2 + (-96)) (by rfl),push h,move (r.get 11),core 11 2,
    PadIntegral.branch (dest := (rv_next% dfsPC [48])) false (by decide +kernel) (by exact enough) (by kernel_rfl),
    core 11 (-1),
    core 12 (r.get 11 + (-1)) (by
      simp only [Action.compute,computeSimple,applyWord_eq]
      rfl),
    core 13 0xffffffffe0000000, core 11 0xffff800000000000, core 13 0x7ffffffff000,
    core 19 (start r) (by
      simp only [Action.compute,computeSimple,applyWord_eq]
      rfl),
    core 20 (r.get 10 - 0x7ffffffff000) (by
      simp only [Action.compute,computeSimple,applyWord_eq]
      rfl),
    core 21 1,core 10 0xfffffffffff00000,core 22 0x00fffffffffff000,
    core 9 (child r) (by
      simp only [Action.compute,checkedWrite,applyWord_eq]
      rfl)]
  rfl

private theorem postOf (h : Ready s)
    (e : t.regs = result s.regs) (f : t.mem = install s.mem (writes s.regs)) :
    Post s t := by
  refine ⟨e,?_,?_,?_,?_,?_,?_⟩
  · rw [e]
    rfl
  · rw [e]
    change s.regs.get 10 - 0x7ffffffff000 = s.regs.get 10 + 0xffff800000000000 + 4096
    rw [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  · rw [e]
    rfl
  · rw [f]
    exact saved h.slots h.distinct
  · rw [f]
    exact installed _ _
  intro a k v hw sep
  rw [f]
  exact preserve _ hw sep

theorem run (h : Ready s) :
    ∃ t, Early.run dfsPC s sites imageBank = some (loadPC,t) ∧ Post s t :=
  ⟨_,Instruction.link linked (executeAll h.slots h.descend),postOf h rfl rfl⟩

end M0.Runtime.Metadata.Borrow.Walk
