import M0.Runtime.Kspace.Table.Cursor.Child.Install

/-! The missing-child path acquires the lock, rechecks the PTE and
reaches the allocation arm. The lock word and the count are distinct
from the slot holding the proposed entry. -/
namespace M0.Runtime.Kspace.Table.Cursor.Child
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

variable {b : BootConfig} {bank : RamBank} {s t u v : State} {a lo hi source limit : PAddr}
    {d i : Nat} {x : BitVec 32} {stop : Bool}

open Iris Iris.BI Iris.ProofMode

def tested (t : State) (a limit : PAddr) (d : Nat) :=
  AllocEntry.tested t (depth d) a (Lock.byteLevel limit) 0 (arg d) (refPtr d)

def rows := ((takeRows ++ validateRows) ++ dispatchRows) ++ AllocEntry.decisionRows

structure Requested (b : BootConfig) (s u : State) (a limit : PAddr) (x : BitVec 32) (d : Nat)
    (source lo hi : PAddr) (i : Nat) : Prop where
  origin : Missing b s a limit x d source lo hi i
  trace : ∃ t, Sent b s t a limit x d source lo hi i ∧
    AllocEntry.Indirect b t a (depth d) (arg d) (refPtr d) 0 (Lock.byteLevel limit) ∧
    u = tested t a limit d

theorem Requested.fields (h : Requested b s u a limit x d source lo hi i) :
    u.regs.get 2 = Stack.addr (depth d) ∧ u.regs.get 8 = arg d ∧
    u.regs.get 20 = refPtr d ∧ u.regs.get 21 = Cursor.level limit ∧ u.regs.get 10 = 0 ∧
    u.regs.get 11 = Stack.addr d + 327 ∧ u.regs.get 12 = source ∧ u.regs.get 1 = afterPC ∧
    Walk.StackSpace u.mem := by
  obtain ⟨t,out,call,rfl⟩ := h.trace
  obtain ⟨_,ret,_,tok,loc,_⟩ := Sent.registers h.origin out
  exact ⟨rfl,rfl,rfl,show (Lock.byteLevel limit).setWidth 64 = Cursor.level limit by
    unfold Lock.byteLevel Cursor.level; split <;> decide +kernel,
    rfl,tok,loc,ret,fun hit => (call.room.writes t).has (call.space hit)⟩

def requestContract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (b : BootConfig) (s : State) (a limit : PAddr) (x : BitVec 32) (d : Nat)
    (source lo hi : PAddr) (i : Nat) : Binary.Contract GF where
  entry := takePC
  exitPC := AllocEntry.allocatePC
  code := rows
  pre := iprop(s.own cpu ∗ block a 4096 (fun _ => 0))
  post := iprop% ∃ t : State, ⌜Requested b s t a limit x d source lo hi i⌝ ∗
    t.own cpu ∗ block a 4096 (fun _ => 0)

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem request (h : Missing b s a limit x d source lo hi i) (room : 336 ≤ d)
    (region : Memset.Region b.ram a 4096) :
    ∃ u, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg takePC
      iprop(s.own cpu ∗ block a 4096 (fun _ => 0)) rows AllocEntry.allocatePC
      iprop(u.own cpu ∗ block a 4096 (fun _ => 0)) ∧ Requested b s u a limit x d source lo hi i := by
  obtain ⟨t,first,acq⟩ := acquire (rsw := rsw) cpu hc image p cov ram h.toReadyAt
  have second := validate (rsw := rsw) cpu hc image p cov ram h acq region
  let z := dispatched (protectedNode t a d) a d i source
  have sent : Sent b s z a limit x d source lo hi i := ⟨t,acq,rfl⟩
  have third := Early.run_pathWith image cpu cfg hc (Tree.access cpu hc b rsw) _ _ _ _ _
    (dispatch h.toReadyAt.layout (protect h acq p))
  have call := Sent.indirect h sent p room
  have last := AllocEntry.decision (rsw := rsw) cpu hc image p cov ram call
    (by unfold Lock.byteLevel Cursor.level; split <;> decide +kernel) rfl
  exact ⟨tested z a limit d,(((first.frame _).append second).append (third.frame _)).append
    (last.frame _),h,z,sent,call,rfl⟩

theorem requestValid (h : Missing b s a limit x d source lo hi i) (room : 336 ≤ d)
    (region : Memset.Region b.ram a 4096) :
    (requestContract (GF := GF) cpu b s a limit x d source lo hi i).Valid phys
      (Tree.token cpu b rsw) cpu cfg := by
  obtain ⟨u,path,out⟩ := request (rsw := rsw) cpu hc image p cov ram h room region
  unfold Binary.Contract.Valid
  dsimp only [requestContract]
  apply path.consequence .rfl
  iintro H
  iexists u
  iframe H
  ipureintro
  exact out

end M0.Runtime.Kspace.Table.Cursor.Child
