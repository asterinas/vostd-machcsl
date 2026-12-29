import M0.Runtime.Allocation.Enter
import M0.Runtime.Allocation.Bounds

/-! Linked checks on the size and alignment, followed by the load
of the main cursor and the first overflow check. -/

namespace M0.Runtime.Allocation
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Report M0.Runtime.Blocks

set_option maxHeartbeats 3000000
set_option maxRecDepth 65536

theorem branch {bank : RamBank} {pc npc : PAddr} {r : RegMap} {m : Memory}
    {cond : bop} {s t : Reg} {k : BitVec 13}
    (checked : MachCSL.bcond cond (r.get s) (r.get t) = false)
    (ok : s ≠ 0 ∧ (pc + BitVec.signExtend 64 k).toNat % 2 = 0 := by decide +kernel) :
    Act.run pc npc ⟨r,m⟩ (.core (.simple (.branch cond s t k))) bank = some (npc, ⟨r,m⟩) := by
  simp only [Act.run, Action.compute, computeSimple]
  rw [ite_eq_left ok, withWord_eq, withWord_eq, checked]
  rfl

theorem branchTaken {bank : RamBank} {pc npc dest : PAddr} {r : RegMap} {m : Memory}
    {cond : bop} {s t : Reg} {k : BitVec 13}
    (checked : MachCSL.bcond cond (r.get s) (r.get t) = true)
    (ok : s ≠ 0 ∧ (pc + BitVec.signExtend 64 k).toNat % 2 = 0 ∧
      pc + BitVec.signExtend 64 k = dest := by decide +kernel) :
    Act.run pc npc ⟨r,m⟩ (.core (.simple (.branch cond s t k))) bank = some (dest, ⟨r,m⟩) := by
  simp only [Act.run, Action.compute, computeSimple]
  rw [ite_eq_left ⟨ok.1,ok.2.1⟩, withWord_eq, withWord_eq, checked, ok.2.2]
  rfl

def args (r : RegMap) (size : PAddr) := (r.set 10 4096).set 11 size
def activeRegs (r : RegMap) (size : PAddr) := ((entered (args r size)).set 14 0).set 13 1
def sizeRegs (r : RegMap) (size : PAddr) :=
  ((activeRegs r size).set 13 mask).set 14 0xfffffffffffff001
def alignRegs (r : RegMap) (size : PAddr) := (sizeRegs r size).set 15 4096
def maskRegs (r : RegMap) (size : PAddr) := (((alignRegs r size).set 10 4096).set 14 4095).set 16 0
def tailRegs (r : RegMap) (size tail : PAddr) :=
  ((maskRegs r size).set 16 tail).set 17 (tail + 4095)

variable {b : Pools.Arena} {m : Memory} {r : RegMap} {tail size upper : PAddr} {f : CallFrame}

theorem sizeCheck (h : PageArgs tail size) :
    program.step b.ram (rv_pc% KA.earlyAlloc [15]) ⟨activeRegs r size, m⟩ =
      some ((rv_pc% KA.earlyAlloc [18]), ⟨sizeRegs r size, m⟩) := by
  have eq :
      program.step b.ram (rv_pc% KA.earlyAlloc [15]) ⟨activeRegs r size, m⟩ =
        (Act.run (rv_pc% KA.earlyAlloc [17]) (rv_pc% KA.earlyAlloc [18]) ⟨sizeRegs r size,m⟩
          (.core (.simple (.branch .BGEU 11 14 0xb8))) b.ram).bind (suffixRun earlyAlloc_at15 3 b.ram) := by
    kernel_rfl
  have ok : MachCSL.bcond .BGEU ((sizeRegs r size).get 11) ((sizeRegs r size).get 14) = false := by
    change (!size.ult (0xfffffffffffff001#64)) = false
    rw [h.small]
    rfl
  rw [eq, branch (pc := (rv_pc% KA.earlyAlloc [17])) (k := 0xb8) ok]
  rfl

theorem alignment (size : PAddr) (bank : RamBank) (r : RegMap) (m : Memory) :
    program.step bank (rv_pc% KA.earlyAlloc [18]) ⟨sizeRegs r size,m⟩ =
      some ((rv_pc% KA.earlyAlloc [20]), ⟨alignRegs r size,m⟩) := by kernel_rfl

theorem maskCheck (size : PAddr) (bank : RamBank) (r : RegMap) (m : Memory) :
    program.step bank (rv_pc% KA.earlyAlloc [20]) ⟨alignRegs r size,m⟩ =
      some ((rv_pc% KA.earlyAlloc [24]), ⟨maskRegs r size,m⟩) := by kernel_rfl

theorem tailCheck (p : imageBank.Within b.ram) (req : PageArgs tail size) (h : Fields b m tail 1 upper f) :
    program.step b.ram (rv_pc% KA.earlyAlloc [24]) ⟨maskRegs r size,m⟩ =
      some ((rv_pc% KA.earlyAlloc [27]), ⟨tailRegs r size tail,m⟩) := by
  have eq :
      program.step b.ram (rv_pc% KA.earlyAlloc [24]) ⟨maskRegs r size,m⟩ =
        (Act.run (rv_pc% KA.earlyAlloc [24]) (rv_pc% KA.earlyAlloc [25]) ⟨maskRegs r size,m⟩
          (.load .ld 16 12 0x30) b.ram).bind (suffixRun earlyAlloc_at24 1 b.ram) := by kernel_rfl
  have rest :
      suffixRun earlyAlloc_at24 1 b.ram ((rv_pc% KA.earlyAlloc [25]), ⟨(maskRegs r size).set 16 tail,m⟩) =
        (Act.run (rv_pc% KA.earlyAlloc [26]) (rv_pc% KA.earlyAlloc [27])
          ⟨((maskRegs r size).set 16 tail).set 17 (applyWord (· + ·) tail 4095),m⟩
          (.core (.simple (.branch .BLTU 17 16 0x78))) b.ram).bind (suffixRun earlyAlloc_at24 3 b.ram) := by
    kernel_rfl
  have ok : MachCSL.bcond .BLTU ((tailRegs r size tail).get 17) ((tailRegs r size tail).get 16) =
      false := req.rounded.1
  rw [eq, load (op := .ld) (r := maskRegs r size) (d := 16) (rs := 12) (k := 0x30)
    (va := KA.allocator + 0x30) (a := bump) (by rfl) (by rfl)
    (imageLegal p (KA.allocator + 0x30) 8) h.cursor (by decide), Option.bind_some]
  change suffixRun earlyAlloc_at24 1 b.ram ((rv_pc% KA.earlyAlloc [25]), ⟨(maskRegs r size).set 16 tail,m⟩) = _
  unfold tailRegs at ok
  rw [rest, applyWord_eq, branch (pc := (rv_pc% KA.earlyAlloc [26])) (k := 0x78) ok]
  rfl

end M0.Runtime.Allocation
