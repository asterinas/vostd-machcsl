import M0.Runtime.Allocation.Fallback

/-! On success only the selected cursor is written. On failure both
cursors retain their values. Both branches release the AMO lock and
restore the caller's stack and return address. -/

namespace M0.Runtime.Allocation.Fallback
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Report M0.Runtime.Blocks
open M0.Regions.Normalize

set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

variable {b : Pools.Arena} {m : Memory} {r : RegMap} {lo hi n : PAddr} {f : CallFrame}

def restoreRegs (f : CallFrame) (t : RegMap) (ra : PAddr) := (t.set 1 ra).set 2 f.sp

/-- Shared epilogue at the failure target and after the successful store. -/
theorem finish (p : imageBank.Within b.ram) {t : RegMap} {ra : PAddr}
    (stack : t.get 2 = f.sp - 16) (base : t.get 12 = KA.allocator)
    (h : Fields b m lo 1 hi f) (ret : Word m f.slot 8 ra) :
    program.step b.ram (rv_pc% KA.earlyAlloc [50]) ⟨t,m⟩ =
      some (jumpPc ra,⟨restoreRegs f t ra,put alloc 1 0 m⟩) := by
  have start : program.step b.ram (rv_pc% KA.earlyAlloc [50]) ⟨t,m⟩ =
      (Act.run (rv_pc% KA.earlyAlloc [51]) (rv_pc% KA.earlyAlloc [52]) ⟨t,m⟩
        (.store .sb 12 0 0) b.ram).bind (suffixRun earlyAlloc_at50 2 b.ram) := by kernel_rfl
  let u := put alloc 1 0 m
  have read : suffixRun earlyAlloc_at50 2 b.ram ((rv_pc% KA.earlyAlloc [52]),⟨t,u⟩) =
      (Act.run (rv_pc% KA.earlyAlloc [52]) (rv_pc% KA.earlyAlloc [53]) ⟨t,u⟩
        (.load .ld 1 2 8) b.ram).bind (suffixRun earlyAlloc_at50 3 b.ram) := by kernel_rfl
  have addr : t.get 2 + BitVec.signExtend 64 (8#12) = f.sp - 8 := by
    rw [stack,spillOffset]
  have last : suffixRun earlyAlloc_at50 3 b.ram ((rv_pc% KA.earlyAlloc [53]),⟨t.set 1 ra,u⟩) =
      some (withWord ra (fun x => jumpPc (x + 0#64)),
        ⟨(t.set 1 ra).set 2 (applyWord (· + ·) (t.get 2) 16),u⟩) := by kernel_rfl
  rw [withWord_eq,BitVec.add_zero,applyWord_eq,stack,
    popOffset] at last
  have saved : Word u f.slot 8 ra := other ret (f.after _ _) _
  rw [start,store (op := .sb) (r := t) (rs := 12) (rt := 0) (k := 0)
    (va := KA.allocator) (a := alloc) (by rw [base]; rfl) (by rfl)
    (imageLegal p KA.allocator 1) (release h.whole h.flag).1, Option.bind_some]
  change suffixRun earlyAlloc_at50 2 b.ram ((rv_pc% KA.earlyAlloc [52]),⟨t,u⟩) = _
  rw [read,load (op := .ld) (r := t) (d := 1) (rs := 2) (k := 8)
    (va := f.sp - 8) (a := f.slot) addr f.mapped
    (imageLegal p _ _ f.legal) saved (by decide),Option.bind_some]
  exact last

def success (r : RegMap) (n lo hi : PAddr) (b : Pools.Arena) :=
  (chooseRegs r n lo hi b).set 10 1

def failedMem (f : CallFrame) (m : Memory) (ra : PAddr) := put alloc 1 0 (locked m ra f)
def highMem (f : CallFrame) (m : Memory) (ra tail : PAddr) :=
  put alloc 1 0 (put (alloc + 0x38) 8 tail (locked m ra f))

theorem writeHigh (p : imageBank.Within b.ram) (h : Fields b m lo 1 hi f) :
    program.step b.ram (rv_pc% KA.earlyAlloc [48]) ⟨chooseRegs r n lo hi b,m⟩ =
      program.step b.ram (rv_pc% KA.earlyAlloc [50])
        ⟨success r n lo hi b,put (alloc + 0x38) 8 (hi+n) m⟩ := by
  let t := chooseRegs r n lo hi b
  have eq : program.step b.ram (rv_pc% KA.earlyAlloc [48]) ⟨t,m⟩ =
      (Act.run (rv_pc% KA.earlyAlloc [48]) (rv_pc% KA.earlyAlloc [49]) ⟨t,m⟩
        (.store .sd 10 13 0) b.ram).bind (suffixRun earlyAlloc_at48 1 b.ram) := by kernel_rfl
  rw [eq,store (op := .sd) (r := t) (rs := 10) (rt := 13) (k := 0)
    (va := KA.allocator + 0x38) (a := alloc + 0x38) (by rfl) (by rfl)
    (imageLegal p (KA.allocator + 0x38) 8) ⟨_,h.last⟩,Option.bind_some]
  exact rfl

theorem savedLocked (h : Fields b m lo 0 hi f) (ra : PAddr) : Word (locked m ra f) f.slot 8 ra :=
  other (same h.stack ra) (f.after _ _) _

theorem commitHigh (p : imageBank.Within b.ram) (h : Fields b m lo 0 hi f) (sp : r.get 2 = f.sp) :
    program.step b.ram (rv_pc% KA.earlyAlloc [48]) ⟨chooseRegs r n lo hi b,locked m (r.get 1) f⟩ =
      some (jumpPc (r.get 1),⟨restoreRegs f (success r n lo hi b) (r.get 1),
        highMem f m (r.get 1) (hi+n)⟩) := by
  have acquired := (h.save (r.get 1)).acquire
  have saved := savedLocked h (r.get 1)
  refine (writeHigh (r := r) (n := n) p acquired).trans ?_
  exact finish p (congrArg (· - 16) sp) rfl (acquired.commitHigh (hi+n)) (other saved (f.after _ _) _)

theorem failed (p : imageBank.Within b.ram) (h : Fields b m lo 0 hi f) (sp : r.get 2 = f.sp) :
    program.step b.ram (rv_pc% KA.earlyAlloc [50]) ⟨endRegs r n lo hi b,locked m (r.get 1) f⟩ =
      some (jumpPc (r.get 1),⟨restoreRegs f (endRegs r n lo hi b) (r.get 1),failedMem f m (r.get 1)⟩) :=
  finish p (congrArg (· - 16) sp) rfl (h.save (r.get 1)).acquire (savedLocked h (r.get 1))

end M0.Runtime.Allocation.Fallback
