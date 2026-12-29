import M0.Runtime.Allocation.Prepare

/-! Store the physical page address through the mapped table slot.
The loop counter falls by exactly one pointer and the actual branch
returns to the allocation call precisely when another AP remains. -/

namespace M0.Runtime.Allocation
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Blocks

set_option maxHeartbeats 2400000
set_option maxRecDepth 32768

def loopNext (b : BootConfig) (j : Nat) := if j < b.harts - 1 then loopPC else exitPC

def increment (b : BootConfig) (j : Nat) (r : RegMap) :=
  (r.set 21 (left b (j+1))).set 23 (ptr b (j+1))

private def dec (r : RegMap) :=
  r.set 21 (applyWord (· + ·) (r.get 21) 0xfffffffffffffff8)

variable {d : PAddr} {b : BootConfig} {j : Nat} {r : RegMap} {m : Memory}

theorem StoreArgs.incremented (h : StoreArgs b j r d) :
    LoopRegs b (j+1) (increment b j r) :=
  ⟨h.sp,h.count,h.tablePtr,h.size,h.source,rfl,h.linear,rfl⟩

private theorem loopBack (r : RegMap) (m : Memory) (bank : RamBank) :
    Act.run (rv_pc% KA.copyBsp [75]) exitPC ⟨r,m⟩
      (.core (.simple (.branch .BNE 21 0 0x1fd2))) bank =
      some ((if r.get 21 != 0 then loopPC else exitPC), ⟨r,m⟩) := by
  simp only [Act.run, Action.compute, computeSimple]
  rw [ite_eq_left (by decide +kernel), withWord_eq, withWord_eq]
  rfl

theorem pointer {allowHigh : Bool} (p : Plan b allowHigh) (limit : copiesStart b ≤ linearLimit)
    (more : j < b.harts - 1) (h : StoreArgs b j r d) (cell : Has m (slot b j) 8) :
    program.step b.ram copyLink ⟨r,m⟩ =
      some (loopNext b (j+1), ⟨increment b j r,put (slot b j) 8 d m⟩) := by
  have eq : program.step b.ram copyLink ⟨r,m⟩ =
      (Act.run (rv_pc% KA.copyBsp [73]) (rv_pc% KA.copyBsp [74]) ⟨dec r,m⟩
        (.store .sd 23 20 0) b.ram).bind (suffixRun copyBsp_at72 2 b.ram) := by kernel_rfl
  have da : (dec r).get 23 + BitVec.signExtend 64 (0#12) = direct (slot b j) := by
    change r.get 23 + 0#64 = ptr b j
    rw [BitVec.add_zero, h.slotPtr]
  obtain ⟨pd,ld⟩ := p.slotLegal limit more
  rw [eq, store (op := .sd) (rs := 23) (rt := 20) (k := 0) da pd ld cell, Option.bind_some]
  change suffixRun copyBsp_at72 2 b.ram
    ((rv_pc% KA.copyBsp [74]), ⟨dec r,put (slot b j) 8 (r.get 20) m⟩) = _
  have advance (t : Memory) :
      suffixRun copyBsp_at72 2 b.ram ((rv_pc% KA.copyBsp [74]), ⟨dec r,t⟩) =
        (Act.run (rv_pc% KA.copyBsp [75]) exitPC
          ⟨(dec r).set 23 (applyWord (· + ·) 0#64 (r.get 24)),t⟩
          (.core (.simple (.branch .BNE 21 0 0x1fd2))) b.ram).bind (suffixRun copyBsp_at72 4 b.ram) :=
    by kernel_rfl
  rw [h.allocated, advance, loopBack, Option.bind_some, applyWord_eq, BitVec.zero_add, h.advanced]
  unfold dec
  rw [applyWord_eq, h.todo, p.less more]
  have todo : ((r.set 21 (left b (j+1))).set 23 (ptr b (j+1))).get 21 = left b (j+1) := rfl
  simp only [todo, p.more, decide_eq_true_eq]
  rfl

end M0.Runtime.Allocation
