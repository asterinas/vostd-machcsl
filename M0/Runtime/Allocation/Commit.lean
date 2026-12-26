import M0.Runtime.Allocation.Rounding

/-! The last block stores the advanced main cursor, releases the lock,
restores the caller's return address from its stack slot and returns a
successful allocation. All writes use the original memory list. -/

namespace M0.Runtime.Allocation
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Report M0.Runtime.Blocks

set_option maxHeartbeats 3000000
set_option maxRecDepth 65536

def successRegs (r : RegMap) (size tail lim : PAddr) :=
  (updateRegs r size tail lim).set 10 1

def resultRegs (r : RegMap) (size tail lim : PAddr) :=
  ((successRegs r size tail lim).set 1 (r.get 1)).set 2 callerSP

variable {b : BootConfig} {m : Memory} {r : RegMap} {tail size : PAddr}

private theorem update (p : Plan b) (h : Fields b m tail 1) :
    program.step b.ram (KA.earlyAlloc + 0x9a) ⟨updateRegs r size tail b.dtb,m⟩ =
      suffixRun b318 1 b.ram (KA.earlyAlloc + 0x9c,
        ⟨updateRegs r size tail b.dtb, put bump 8 (tail + size) m⟩) := by
  let t := updateRegs r size tail b.dtb
  have eq : program.step b.ram (KA.earlyAlloc + 0x9a) ⟨t,m⟩ =
      (Act.run (KA.earlyAlloc + 0x9a) (KA.earlyAlloc + 0x9c) ⟨t,m⟩
        (.store .sd 10 13 0) b.ram).bind (suffixRun b318 1 b.ram) := by kernel_rfl
  rw [store (op := .sd) (r := t) (rs := 10) (rt := 13) (k := 0)
    (va := KA.allocator + 0x30) (a := bump) (by rfl) (by rfl)
    (p.legal (KA.allocator + 0x30) 8) ⟨_,h.cursor⟩, Option.bind_some] at eq
  exact eq

private theorem unlock (p : Plan b) (h : Has m alloc 1) :
    suffixRun b318 1 b.ram (KA.earlyAlloc + 0x9c, ⟨updateRegs r size tail b.dtb,m⟩) =
      suffixRun b318 4 b.ram (KA.earlyAlloc + 0xa6,
        ⟨successRegs r size tail b.dtb, put alloc 1 0 m⟩) := by
  let t := successRegs r size tail b.dtb
  have eq : suffixRun b318 1 b.ram (KA.earlyAlloc + 0x9c, ⟨updateRegs r size tail b.dtb,m⟩) =
      (Act.run (KA.earlyAlloc + 0xa2) (KA.earlyAlloc + 0xa6) ⟨t,m⟩
        (.store .sb 12 0 0) b.ram).bind (suffixRun b318 4 b.ram) := by unfold t; kernel_rfl
  rw [store (op := .sb) (r := t) (rs := 12) (rt := 0) (k := 0)
    (va := KA.allocator) (a := alloc) (by rfl) (by rfl)
    (p.legal KA.allocator 1) h, Option.bind_some] at eq
  exact eq

private theorem restore (p : Plan b) (h : Word m savedPC 8 (r.get 1)) :
    suffixRun b318 4 b.ram (KA.earlyAlloc + 0xa6, ⟨successRegs r size tail b.dtb,m⟩) =
      some (jumpPc (r.get 1), ⟨resultRegs r size tail b.dtb,m⟩) := by
  let t := successRegs r size tail b.dtb
  have eq : suffixRun b318 4 b.ram (KA.earlyAlloc + 0xa6, ⟨t,m⟩) =
      (Act.run (KA.earlyAlloc + 0xa6) (KA.earlyAlloc + 0xa8) ⟨t,m⟩
        (.load .ld 1 2 8) b.ram).bind (suffixRun b318 5 b.ram) := by kernel_rfl
  have addr : t.get 2 + BitVec.signExtend 64 (8#12) = callerSP - 8 := by
    change callerSP - 16 + BitVec.signExtend 64 (8#12) = callerSP - 8
    decide +kernel
  rw [load (op := .ld) (r := t) (d := 1) (rs := 2) (k := 8)
    (va := callerSP - 8) (a := savedPC) addr (by decide +kernel)
    (p.legal (callerSP - 8) 8) h (by decide), Option.bind_some] at eq
  refine eq.trans ?_
  have finish : suffixRun b318 5 b.ram (KA.earlyAlloc + 0xa8, ⟨t.set 1 (r.get 1),m⟩) =
      some (withWord (r.get 1) (fun x => jumpPc (x + 0#64)), ⟨resultRegs r size tail b.dtb,m⟩) := by
    unfold t
    kernel_rfl
  rw [withWord_eq, BitVec.add_zero] at finish
  exact finish

theorem commit (p : Plan b) (h : Fields b m tail) :
    program.step b.ram (KA.earlyAlloc + 0x9a)
        ⟨updateRegs r size tail b.dtb, locked m (r.get 1)⟩ =
      some (jumpPc (r.get 1), ⟨resultRegs r size tail b.dtb,
        returned m (r.get 1) (tail + size)⟩) := by
  have acq := (h.save (r.get 1)).acquire
  have written := acq.commit (tail + size)
  have hv := (release written.whole written.flag).1
  exact (update p acq).trans ((unlock p hv).trans (restore p (saved h _ _)))

end M0.Runtime.Allocation
