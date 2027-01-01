import M0.Runtime.Kspace.Table.Cursor.Child.Spec
import M0.Runtime.Kspace.Table.Cursor.Lock.Read

/-! Acquire the parent descriptor after the optimistic empty PTE
test. The call preserves the slot index and proposed child level. -/
namespace M0.Runtime.Kspace.Table.Cursor.Child
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

variable {b : BootConfig} {bank : RamBank} {s t u v : State} {a lo hi source limit : PAddr}
    {d i : Nat} {x : BitVec 32} {stop : Bool}

def called (s : State) (a : PAddr) (d : Nat) (source : PAddr) :=
  let t := (s.set 10 (a >>> 6)).set 11 New.indexMask
  let t := (t.set 10 (a >>> 6)).set 10 (Slot.va a 0)
  let t := (t.set 11 (Stack.addr d + 327)).set 12 source
  (t.set 1 (PcRel.upper lockPC KA.rootLock)).set 1 returnPC

abbrev Acquired (b : BootConfig) (s t : State) (a : PAddr) (x : BitVec 32) (d : Nat)
    (source : PAddr) := Table.Lock.Post (called s a d source) t (Lock.field b a) x

theorem takeRun (h : Lock.ReadyAt b s a limit x d source lo hi) :
    Early.run takePC s take imageBank = some (KA.rootLock,called s a d source) := by
  have add : (a >>> 6) + s.regs.get 25 = Slot.va a 0 := by
    rw [h.bias]
    exact (BitVec.add_zero _).symm
  apply Instruction.link (ops := rv_ops% take) (by kernel_rfl)
  erw [Segment.shr (a >>> 6) (by change s.regs.get 9 >>> 6 = _; rw [h.selected]),
    PadIntegral.load (op := .ld) (x := New.indexMask) h.locals.mask
      (by exact congrArg (· + 40) h.stack),
    Segment.mask (a >>> 6) (by exact Pool.Detach.masked h.frame.aligned),
    Segment.add (Slot.va a 0) (by exact add),
    PadIntegral.load (op := .ld) (x := Stack.addr d + 327) h.locals.token
      (by exact congrArg (· + 48) h.stack),
    PadIntegral.load (op := .ld) (x := source) h.locals.location
      (by exact congrArg (· + 56) h.stack),
    PadIntegral.core 1 (PcRel.upper lockPC KA.rootLock)]
  kernel_rfl

def takeRows := code take ++ Table.Lock.rows

open Iris Iris.BI Iris.ProofMode

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem acquire (h : Lock.ReadyAt b s a limit x d source lo hi) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg takePC
      (s.own cpu) takeRows returnPC (t.own cpu) ∧ Acquired b s t a x d source := by
  have first := Early.run_pathWith image cpu cfg hc (Tree.access cpu hc b rsw) _ _ _ _ _ (takeRun h)
  obtain ⟨t,exec,out⟩ := Table.Lock.runSlot (s := called s a d source) (rsw := rsw)
    cpu hc image p cov ram h.frame rfl h.lock h.clear
  have address : jumpPc ((called s a d source).regs.get 1) = returnPC := by
    change jumpPc returnPC = _
    decide +kernel
  rw [address] at exec
  exact ⟨t,first.append exec,out⟩

end M0.Runtime.Kspace.Table.Cursor.Child
