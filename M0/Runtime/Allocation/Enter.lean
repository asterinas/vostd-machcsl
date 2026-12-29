import M0.Runtime.Allocation.Instructions

/-! Prologue, AMO, acquisition check, and active allocator test for
the linked early_alloc. The uncontended condition is an initial lock
value, independent of execution success. -/

namespace M0.Runtime.Allocation
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Runtime.Report M0.Runtime.Blocks

set_option maxHeartbeats 3000000
set_option maxRecDepth 65536

def entered (r : RegMap) := (((r.set 2 (r.get 2 - 16)).set 12
  (PcRel.upper (rv_pc% KA.earlyAlloc [2]) KA.allocator)).set 12 KA.allocator).set 13 1

variable {b : Pools.Arena} {m : Memory} {r : RegMap} {tail upper : PAddr} {f : CallFrame}

theorem spillOffset (v : PAddr) : v - 16 + BitVec.signExtend 64 (8#12) = v - 8 := by
  rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]
  exact congrArg (v + ·) (by decide +kernel)

theorem popOffset (v : PAddr) : v - 16 + 16 = v := by
  rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,show -(16 : PAddr) + 16 = 0#64 by decide +kernel,BitVec.add_zero]

theorem prologue (p : imageBank.Within b.ram) (sp : r.get 2 = f.sp) (h : Has m f.slot 8) :
    program.step b.ram KA.earlyAlloc ⟨r,m⟩ =
      some ((rv_pc% KA.earlyAlloc [5]), ⟨entered r, put f.slot 8 (r.get 1) m⟩) := by
  have eq :
      program.step b.ram KA.earlyAlloc ⟨r,m⟩ =
        (Act.run (rv_pc% KA.earlyAlloc [1]) (rv_pc% KA.earlyAlloc [2])
          ⟨r.set 2 (applyWord (· + ·) (r.get 2) 0xfffffffffffffff0),m⟩
          (.store .sd 2 1 8) b.ram).bind (suffixRun earlyAlloc_at0 2 b.ram) := by kernel_rfl
  have addr : (r.set 2 (r.get 2 - 16)).get 2 + BitVec.signExtend 64 (8#12) = f.sp - 8 := by
    change r.get 2 - 16 + BitVec.signExtend 64 (8#12) = f.sp - 8
    rw [sp,spillOffset]
  have sub : r.get 2 + 0xfffffffffffffff0 = r.get 2 - 16 := by
    rw [BitVec.sub_eq_add_neg]
    rfl
  rw [eq,applyWord_eq,sub,store (op := .sd) (r := r.set 2 (r.get 2 - 16)) (rs := 2) (rt := 1) (k := 8)
    (va := f.sp - 8) (a := f.slot) addr f.mapped (imageLegal p _ _ f.legal) h, Option.bind_some]
  rfl

theorem acquire (h : Fields b m tail 0 upper f) :
    program.step b.ram (rv_pc% KA.earlyAlloc [5]) ⟨entered r,m⟩ =
      some ((rv_pc% KA.earlyAlloc [6]), ⟨(entered r).set 14 0, put alloc 4 1 m⟩) := by
  have eq :
      program.step b.ram (rv_pc% KA.earlyAlloc [5]) ⟨entered r,m⟩ =
        (access alloc 4 (some 1) m).bind fun q =>
          if q.1 == 0 then some ((rv_pc% KA.earlyAlloc [6]), ⟨(entered r).set 14 0,q.2⟩) else none := by
    kernel_rfl
  rw [eq, write_ok h.flag]
  rfl

theorem acquired (r : RegMap) (m : Memory) (bank : RamBank) :
    program.step bank (rv_pc% KA.earlyAlloc [6]) ⟨(entered r).set 14 0,m⟩ =
      some ((rv_pc% KA.earlyAlloc [8]), ⟨(entered r).set 14 0,m⟩) := by
  conv => rhs; rw [← RegMap.set_set_same (entered r) 14 0 0]
  kernel_rfl

theorem proceed (s : State) (bank : RamBank) :
    program.step bank (rv_pc% KA.earlyAlloc [8]) s = some ((rv_pc% KA.earlyAlloc [13]), s) := by kernel_rfl

theorem active (p : imageBank.Within b.ram) (h : Fields b m tail 1 upper f) :
    program.step b.ram (rv_pc% KA.earlyAlloc [13]) ⟨(entered r).set 14 0,m⟩ =
      some ((rv_pc% KA.earlyAlloc [15]), ⟨((entered r).set 14 0).set 13 1,m⟩) := by
  have eq :
      program.step b.ram (rv_pc% KA.earlyAlloc [13]) ⟨(entered r).set 14 0,m⟩ =
        (Act.run (rv_pc% KA.earlyAlloc [13]) (rv_pc% KA.earlyAlloc [14]) ⟨(entered r).set 14 0,m⟩
          (.load .ld 13 12 8) b.ram).bind (suffixRun earlyAlloc_at13 1 b.ram) := by kernel_rfl
  rw [eq, load (op := .ld) (r := (entered r).set 14 0) (d := 13) (rs := 12) (k := 8)
    (va := KA.allocator + 8) (a := alloc + 8) (by rfl) (by rfl)
    (imageLegal p (KA.allocator + 8) 8) h.active (by decide), Option.bind_some]
  rfl

end M0.Runtime.Allocation
