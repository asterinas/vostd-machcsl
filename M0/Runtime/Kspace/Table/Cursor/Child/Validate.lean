import M0.Runtime.Kspace.Table.Cursor.Child.Guard
import M0.Runtime.Kspace.Table.Cursor.Child.Index

/-! Recompute the PTE address from the locked descriptor, then read
the same empty entry a second time. -/
namespace M0.Runtime.Kspace.Table.Cursor.Child
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

variable {b : BootConfig} {bank : RamBank} {s t u v : State} {a lo hi source limit : PAddr}
    {d i : Nat} {x : BitVec 32} {stop : Bool}

def address (s : State) (a : PAddr) (i : Nat) :=
  let t := s.set 10 0
  let t := (t.set 10 (Slot.va a 0 >>> 6)).set 10 ((Slot.va a 0 >>> 6) <<< 12)
  let t := (t.set 11 (Enter.offset i)).set 10 (((Slot.va a 0 >>> 6) <<< 12) + Enter.offset i)
  (t.set 11 Clear.delta).set 10 (wordAt (direct a) i)

theorem addressRunAt {l : BitVec 8} {rank : PAddr} (h : GuardedAt b s t a l rank d source hi i) (bound : i < 512) :
    Early.run retryPC (t.set 10 0) retry imageBank = some (checkPC,address t a i) := by
  have key : ((Slot.va a 0 >>> 6) <<< 12) + Enter.offset i + Clear.delta = wordAt (direct a) i := by
    rw [BitVec.add_assoc,BitVec.add_comm (Enter.offset i)]
    exact Enter.address h.lock.frame.aligned i
  apply Instruction.link (ops := rv_ops% retry) (by kernel_rfl)
  erw [PadIntegral.branch (dest := rv_pc% KA.cursorNew [81]) false
      (by decide +kernel) (by rfl) (by kernel_rfl),
    Segment.shr (Slot.va a 0 >>> 6) (by change t.regs.get 22 >>> 6 = _; rw [h.slotPtr]),
    Segment.shl ((Slot.va a 0 >>> 6) <<< 12),
    Segment.shl (Enter.offset i) (by change t.regs.get 18 <<< 3 = _; rw [h.index]; exact scale bound),
    Segment.add (((Slot.va a 0 >>> 6) <<< 12) + Enter.offset i),
    PadIntegral.load (op := .ld) (x := Clear.delta) h.locals.offset
      (by exact congrArg (· + 32) h.stack),
    Segment.add (wordAt (direct a) i) (by exact key)]
  rfl

theorem addressRun (h : Guarded b s t a limit x d source lo hi i) (bound : i < 512) :
    Early.run retryPC (t.set 10 0) retry imageBank = some (checkPC,address t a i) :=
  addressRunAt h.toAt bound

def checked (s : State) (a : PAddr) (i : Nat) := (address s a i).set 11 0

theorem checkRun (h : Memset.Region bank a 4096) (bound : i < 512) (s : State) :
    Early.run checkPC (Memset.lend (address s a i) a 4096 (fun _ => 0)) check bank =
      some (recordPC,Memset.lend (checked s a i) a 4096 (fun _ => 0)) := by
  have pte := Enter.loaded h bound s.mem (fun _ => 0)
  rw [Enter.selectedZero] at pte
  apply Instruction.link (ops := rv_ops% check) (by kernel_rfl)
  unfold Memset.lend
  erw [Segment.deref pte]
  rfl

open Iris Iris.BI Iris.ProofMode

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem validate (h : Missing b s a limit x d source lo hi i) (out : Acquired b s t a x d source)
    (region : Memset.Region b.ram a 4096) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg returnPC
      iprop(t.own cpu ∗ block a 4096 (fun _ => 0)) validateRows recordPC
      iprop((checked (protectedNode t a d) a i).own cpu ∗ block a 4096 (fun _ => 0)) := by
  have access := Tree.access cpu hc b rsw
  have guard := protect h out p
  have first := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (saveRun h out)
  have flag := AllocEntry.loadField (rsw := rsw) (s := protectedNode t a d) 2 cpu hc p cov ram
    h.frame alivePC alive 22 10 guard.slotPtr guard.lock.alive
  have addr := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (addressRun guard h.bound)
  have read := Enter.lendPath cpu hc access ram (checkRun region h.bound (protectedNode t a d))
  exact (((first.append flag).append addr).frame _).append read

end M0.Runtime.Kspace.Table.Cursor.Child
