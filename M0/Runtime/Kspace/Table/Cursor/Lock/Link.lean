import M0.Runtime.Kspace.Table.Cursor.Lock.Proof
import M0.Runtime.Kspace.Table.Cursor.Lock.Client

/-! The page-table lock call and both subword loads reuse the
descriptor translations of the allocator and entry installer. -/
namespace M0.Runtime.Kspace.Table.Cursor.Lock
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

open PadIntegral (Read)

variable {b : BootConfig} {s t u v : State} {a root limit first : PAddr}
    {d : Nat} {x y : BitVec 32} {m n : Memory}

open Iris Iris.BI Iris.ProofMode

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
include hc bank p cov ram

theorem runAt {source lo hi baseVA : PAddr} (h : ReadyAt b s a limit x d source lo hi)
    (aligned : alignedMask limit &&& lo = baseVA) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg entry
      (s.own cpu) rows exitPC (t.own cpu) ∧ PostAt b s t a limit x d source lo hi baseVA := by
  have access := Tree.access cpu hc b rsw
  have firstPath := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (enterRun h)
  obtain ⟨t,exec,out⟩ := Table.Lock.runSlot (s := called s a d source) (rsw := rsw)
    cpu hc bank p cov ram h.frame rfl h.lock h.clear
  have address : jumpPc ((called s a d source).regs.get 1) = resumePC := by
    change jumpPc resumePC = _
    decide +kernel
  rw [address] at exec
  have reads := fieldPath (rsw := rsw) cpu hc bank p cov ram h out
  have send := argsPathAt (s := identified t a limit d) cpu hc bank access rfl (legalShift limit).1
    (ptr h out) (beginAt h out) (locals p h out) aligned
  exact ⟨_,(firstPath.append exec).append (reads.append send),post p h out⟩

theorem run (h : Ready b s a limit x d) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg entry
      (s.own cpu) rows exitPC (t.own cpu) ∧ Post b s t a limit x d :=
  runAt cpu hc bank p cov ram h (legalShift limit).2

theorem valid (h : Ready b s a limit x d) :
    (contract (GF := GF) cpu b s a limit x d).Valid phys (Tree.token cpu b rsw) cpu cfg := by
  obtain ⟨t,path,proof⟩ := run (rsw := rsw) cpu hc bank p cov ram h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact proof

end M0.Runtime.Kspace.Table.Cursor.Lock
