import M0.Runtime.Allocation.Instructions

/-! Prologue, AMO, acquisition check, and active allocator test for
the linked early_alloc. The uncontended condition is an initial lock
value, independent of execution success. -/

namespace M0.Runtime.Allocation
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Runtime.Report M0.Runtime.Blocks

set_option maxHeartbeats 3000000
set_option maxRecDepth 65536

def entered (r : RegMap) := (((r.set 2 (callerSP - 16)).set 12
  (KA.earlyAlloc + 4 + 0x23000)).set 12 KA.allocator).set 13 1

variable {b : BootConfig} {m : Memory} {r : RegMap} {tail : PAddr}

theorem prologue (p : Plan b) (sp : r.get 2 = callerSP) (h : Has m savedPC 8) :
    program.step b.ram KA.earlyAlloc ⟨r,m⟩ =
      some (KA.earlyAlloc + 0xe, ⟨entered r, put savedPC 8 (r.get 1) m⟩) := by
  have eq :
      program.step b.ram KA.earlyAlloc ⟨r.set 2 callerSP,m⟩ =
        (Act.run (KA.earlyAlloc+2) (KA.earlyAlloc+4) ⟨(r.set 2 callerSP).set 2 (callerSP - 16),m⟩ (.store .sd 2 1 8) b.ram).bind
          (suffixRun b307 2 b.ram) := by
    kernel_rfl
  rw [set_known r _ _ sp] at eq
  have addr : (r.set 2 (callerSP - 16)).get 2 + BitVec.signExtend 64 (8#12) = callerSP - 8 := by
    change callerSP - 16 + BitVec.signExtend 64 (8#12) = callerSP - 8
    decide +kernel
  rw [eq, store (op := .sd) (r := r.set 2 (callerSP - 16)) (rs := 2) (rt := 1) (k := 8)
    (va := callerSP - 8) (a := savedPC) addr (by decide +kernel)
    (p.legal (callerSP - 8) 8) h, Option.bind_some]
  rfl

theorem acquire (h : Fields b m tail) :
    program.step b.ram (KA.earlyAlloc + 0xe) ⟨entered r,m⟩ =
      some (KA.earlyAlloc + 0x12, ⟨(entered r).set 14 0, put alloc 4 1 m⟩) := by
  have eq :
      program.step b.ram (KA.earlyAlloc + 0xe) ⟨entered r,m⟩ =
        (access alloc 4 (some 1) m).bind fun q =>
          if q.1 == 0 then some (KA.earlyAlloc + 0x12, ⟨(entered r).set 14 0,q.2⟩) else none := by
    kernel_rfl
  rw [eq, write_ok h.flag]
  rfl

theorem acquired (r : RegMap) (m : Memory) (bank : RamBank) :
    program.step bank (KA.earlyAlloc + 0x12) ⟨(entered r).set 14 0,m⟩ =
      some (KA.earlyAlloc + 0x18, ⟨(entered r).set 14 0,m⟩) := by
  conv => rhs; rw [← RegMap.set_set_same (entered r) 14 0 0]
  kernel_rfl

theorem proceed (s : State) (bank : RamBank) :
    program.step bank (KA.earlyAlloc + 0x18) s = some (KA.earlyAlloc + 0x26, s) := by kernel_rfl

theorem active (p : Plan b) (h : Fields b m tail 1) :
    program.step b.ram (KA.earlyAlloc + 0x26) ⟨(entered r).set 14 0,m⟩ =
      some (KA.earlyAlloc + 0x2a, ⟨((entered r).set 14 0).set 13 1,m⟩) := by
  have eq :
      program.step b.ram (KA.earlyAlloc + 0x26) ⟨(entered r).set 14 0,m⟩ =
        (Act.run (KA.earlyAlloc+0x26) (KA.earlyAlloc+0x28) ⟨(entered r).set 14 0,m⟩
          (.load .ld 13 12 8) b.ram).bind (suffixRun b310 1 b.ram) := by kernel_rfl
  rw [eq, load (op := .ld) (r := (entered r).set 14 0) (d := 13) (rs := 12) (k := 8)
    (va := KA.allocator + 8) (a := alloc + 8) (by rfl) (by rfl)
    (p.legal (KA.allocator + 8) 8) h.active (by decide), Option.bind_some]
  rfl

end M0.Runtime.Allocation
