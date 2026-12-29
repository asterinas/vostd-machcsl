import M0.Runtime.Allocation.Rounding

/-! The last block stores the advanced main cursor, releases the lock,
restores the caller's return address from its stack slot and returns a
successful allocation. All writes use the original memory list. -/

namespace M0.Runtime.Allocation
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Report M0.Runtime.Blocks

set_option maxHeartbeats 3000000
set_option maxRecDepth 65536

def successRegs (r : RegMap) (size tail : PAddr) (b : Pools.Arena) :=
  (updateRegs r size tail b).set 10 1

def resultRegs (r : RegMap) (size tail : PAddr) (b : Pools.Arena) :=
  ((successRegs r size tail b).set 1 (r.get 1)).set 2 (r.get 2)

variable {b : Pools.Arena} {m : Memory} {r : RegMap} {tail size upper : PAddr} {f : CallFrame}

private theorem update (p : imageBank.Within b.ram) (h : Fields b m tail 1 upper f) :
    program.step b.ram (rv_pc% KA.earlyAlloc [48]) ⟨updateRegs r size tail b,m⟩ =
      suffixRun earlyAlloc_at48 1 b.ram ((rv_pc% KA.earlyAlloc [49]),
        ⟨updateRegs r size tail b, put bump 8 (tail + size) m⟩) := by
  let t := updateRegs r size tail b
  have eq : program.step b.ram (rv_pc% KA.earlyAlloc [48]) ⟨t,m⟩ =
      (Act.run (rv_pc% KA.earlyAlloc [48]) (rv_pc% KA.earlyAlloc [49]) ⟨t,m⟩
        (.store .sd 10 13 0) b.ram).bind (suffixRun earlyAlloc_at48 1 b.ram) := by kernel_rfl
  rw [store (op := .sd) (r := t) (rs := 10) (rt := 13) (k := 0)
    (va := KA.allocator + 0x30) (a := bump) (by rfl) (by rfl)
    (imageLegal p (KA.allocator + 0x30) 8) ⟨_,h.cursor⟩, Option.bind_some] at eq
  exact eq

private theorem unlock (p : imageBank.Within b.ram) (h : Has m alloc 1) :
    suffixRun earlyAlloc_at48 1 b.ram ((rv_pc% KA.earlyAlloc [49]), ⟨updateRegs r size tail b,m⟩) =
      suffixRun earlyAlloc_at48 4 b.ram ((rv_pc% KA.earlyAlloc [52]),
        ⟨successRegs r size tail b, put alloc 1 0 m⟩) := by
  let t := successRegs r size tail b
  have eq : suffixRun earlyAlloc_at48 1 b.ram ((rv_pc% KA.earlyAlloc [49]), ⟨updateRegs r size tail b,m⟩) =
      (Act.run (rv_pc% KA.earlyAlloc [51]) (rv_pc% KA.earlyAlloc [52]) ⟨t,m⟩
        (.store .sb 12 0 0) b.ram).bind (suffixRun earlyAlloc_at48 4 b.ram) := by unfold t; kernel_rfl
  rw [store (op := .sb) (r := t) (rs := 12) (rt := 0) (k := 0)
    (va := KA.allocator) (a := alloc) (by rfl) (by rfl)
    (imageLegal p KA.allocator 1) h, Option.bind_some] at eq
  exact eq

private theorem restore (p : imageBank.Within b.ram) (sp : r.get 2 = f.sp) (h : Word m f.slot 8 (r.get 1)) :
    suffixRun earlyAlloc_at48 4 b.ram ((rv_pc% KA.earlyAlloc [52]), ⟨successRegs r size tail b,m⟩) =
      some (jumpPc (r.get 1), ⟨resultRegs r size tail b,m⟩) := by
  let t := successRegs r size tail b
  have eq : suffixRun earlyAlloc_at48 4 b.ram ((rv_pc% KA.earlyAlloc [52]), ⟨t,m⟩) =
      (Act.run (rv_pc% KA.earlyAlloc [52]) (rv_pc% KA.earlyAlloc [53]) ⟨t,m⟩
        (.load .ld 1 2 8) b.ram).bind (suffixRun earlyAlloc_at48 5 b.ram) := by kernel_rfl
  have addr : t.get 2 + BitVec.signExtend 64 (8#12) = f.sp - 8 := by
    change r.get 2 - 16 + BitVec.signExtend 64 (8#12) = f.sp - 8
    rw [sp,spillOffset]
  rw [load (op := .ld) (r := t) (d := 1) (rs := 2) (k := 8)
    (va := f.sp - 8) (a := f.slot) addr f.mapped
    (imageLegal p _ _ f.legal) h (by decide), Option.bind_some] at eq
  refine eq.trans ?_
  have finish : suffixRun earlyAlloc_at48 5 b.ram ((rv_pc% KA.earlyAlloc [53]), ⟨t.set 1 (r.get 1),m⟩) =
      some (withWord (r.get 1) (fun x => jumpPc (x + 0#64)),
        ⟨(t.set 1 (r.get 1)).set 2 (applyWord (· + ·) (r.get 2 - 16) 16),m⟩) := by
    unfold t
    kernel_rfl
  rw [withWord_eq, BitVec.add_zero, applyWord_eq,popOffset] at finish
  exact finish

theorem commit (p : imageBank.Within b.ram) (sp : r.get 2 = f.sp) (h : Fields b m tail 0 upper f) :
    program.step b.ram (rv_pc% KA.earlyAlloc [48])
        ⟨updateRegs r size tail b, locked m (r.get 1) f⟩ =
      some (jumpPc (r.get 1), ⟨resultRegs r size tail b,
        returned m (r.get 1) (tail + size) f⟩) := by
  have acq := (h.save (r.get 1)).acquire
  have written := acq.commit (tail + size)
  have hv := (release written.whole written.flag).1
  exact (update p acq).trans ((unlock p hv).trans (restore p sp (saved h _ _)))

end M0.Runtime.Allocation
