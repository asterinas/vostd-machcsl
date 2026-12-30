import M0.Runtime.Kspace.Table.AllocEntry.Zero.Spec
import M0.Runtime.Kspace.Table.Clear.Proof
import M0.Runtime.Kspace.Table.Guard.Proof
import M0.Runtime.Kspace.Table.Lock.Link

/-! Clear exactly one child page. The parent's preemption guard is
still active, so the child lock call simply forwards the guard and
the caller location saved before allocating the page. -/
namespace M0.Runtime.Kspace.Table.AllocEntry.Zero
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Pool.Finish.Drop (offset)
open PadIntegral (load branch literal core move)

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

variable {b : BootConfig} {s t u : State} {a sp : PAddr} {x : BitVec 32}

def filling (s : State) (a : PAddr) :=
  let r := ((s.regs.set 10 0).set 21 (Slot.va a 0)).set 10 (Slot.va a 0 >>> 6)
  let r := ((r.set 11 15).set 22 (offset a)).set 23 Clear.delta
  let r := ((r.set 10 (direct a)).set 12 4096).set 11 0
  let r := (r.set 1 (PcRel.upper (rv_pc% KA.tableAllocEntry [49]) KA.memset)).set 1 clearReturn
  State.mk r s.mem

def locking (u : State) (a : PAddr) :=
  let r := ((u.regs.set 9 1).set 10 ((1 : PAddr) <<< 45)).set 11 (-4096)
  let r := ((r.set 10 (a >>> 6)).set 11 ((-4096 : PAddr) >>> 6)).set 12 (-1)
  let r := ((r.set 10 (a >>> 6)).set 12 Setup.metaBase).set 10 (Unused.cursor a)
  let r := (r.set 11 (u.regs.get 19)).set 12 (u.regs.get 18)
  let r := (r.set 1 (PcRel.upper (rv_pc% KA.tableAllocEntry [62]) KA.rootLock)).set 1 lockReturn
  State.mk r u.mem

theorem fillRun (args : Clear.Args s a sp) (aligned : a.toNat % 4096 = 0) :
    Early.run claimReturn s clear imageBank = some (KA.memset,filling s a) := by
  have slot : Slot.va a 0 = Unused.cursor a := BitVec.add_zero _
  have add : offset a + Clear.delta = direct a := by
    have h := Clear.address aligned
    rw [slot] at h
    exact h
  apply Instruction.link (ops := rv_ops% clear) (by kernel_rfl)
  erw [load (op := .lbu) args.tag (by change s.regs.get 2 + 8 = _; rw [args.stack]),
    branch (dest := rv_pc% KA.tableAllocEntry [109]) false (by decide +kernel) (by kernel_rfl)
      (by kernel_rfl),
    load (op := .ld) args.slot (by change s.regs.get 2 + 16 = _; rw [args.stack]),
    Segment.shr (Slot.va a 0 >>> 6),literal 15,
    Segment.shl (offset a) (by change ((Slot.va a 0 >>> 6) <<< 12) = _; rw [slot]; rfl),
    Segment.shl Clear.delta,Segment.add (direct a) (by exact add),core 12 4096,literal 0,
    core 1 (PcRel.upper (rv_pc% KA.tableAllocEntry [49]) KA.memset)]
  kernel_rfl

theorem fillArgs (s : State) (a : PAddr) :
    Memset.Args (filling s a).regs a clearReturn 4096 := ⟨rfl,rfl,rfl,rfl⟩

theorem lockRun (filled : Memset.Post (filling s a) u) (aligned : a.toNat % 4096 = 0) :
    Early.run clearReturn u lock imageBank = some (Table.Lock.entry,locking u a) := by
  have slot : u.regs.get 21 = Unused.cursor a := (filled.preserve 21 (by decide)).trans
    (show Slot.va a 0 = Unused.cursor a from BitVec.add_zero _)
  have unbias : ((1 : PAddr) <<< 45) + u.regs.get 21 = a >>> 6 := by
    rw [slot,BitVec.add_comm,Pool.Remove.unbias]
  apply Instruction.link (ops := rv_ops% lock) (by kernel_rfl)
  erw [literal 1,Segment.shl ((1 : PAddr) <<< 45),core 11 (-4096),
    Segment.add (a >>> 6) (by exact unbias),Segment.shr ((-4096 : PAddr) >>> 6),
    core 12 (-1),Segment.mask (a >>> 6) (by exact Pool.Remove.masked aligned),
    Segment.shl Setup.metaBase (by exact (by decide +kernel : (-1 : PAddr) <<< 45 = Setup.metaBase)),
    Segment.add (Unused.cursor a),move (u.regs.get 19),move (u.regs.get 18),
    core 1 (PcRel.upper (rv_pc% KA.tableAllocEntry [62]) KA.rootLock)]
  kernel_rfl

theorem post (h : Input b s a sp x) (filled : Memset.Post (filling s a) u)
    (held : Table.Lock.Post (locking u a) t (Table.Claim.flag b a) x) :
    Post b s t a x := by
  have addr : t.regs.get 22 = offset a :=
    (held.keeps 22 (by decide)).trans (filled.preserve 22 (by decide))
  refine ⟨held.keeps 9 (by decide),held.frame.trans (BitVec.add_zero _).symm,
    (held.keeps 21 (by decide)).trans (filled.preserve 21 (by decide)),?_,
    (held.keeps 23 (by decide)).trans (filled.preserve 23 (by decide)),?_,held.word,?_⟩
  · rw [addr,BitVec.add_comm,Pool.Finish.Drop.physicalAddress h.frame.aligned]
  · intro k hk
    have valid : ∀ k : BitVec 5, k ∉ [1,5,9,10,11,12,13,14,15,16,17,21,22,23] →
        k ∉ [5,11,12,13,14,15,16,17] ∧ (k < 12 ∨ 16 < k) := by decide +kernel
    obtain ⟨saved,kept⟩ := valid k hk
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
    obtain ⟨a1,_,a9,a10,a11,a12,_,_,_,_,_,a21,a22,a23⟩ := hk
    rw [held.keeps k saved]
    simp only [locking,RegMap.get,RegMap.set,ite_eq_right a1,ite_eq_right a9,
      ite_eq_right a10,ite_eq_right a11,ite_eq_right a12]
    have eq := filled.preserve k kept
    simp only [filling,RegMap.get,RegMap.set,ite_eq_right a1,ite_eq_right a10,
      ite_eq_right a11,ite_eq_right a12,ite_eq_right a21,ite_eq_right a22,ite_eq_right a23] at eq
    exact eq
  have edit : Writes u.mem t.mem (Table.Claim.flag b a) 4 := held.writes
  rw [filled.mem] at edit
  exact edit

end M0.Runtime.Kspace.Table.AllocEntry.Zero
