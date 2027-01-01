import M0.Runtime.Kspace.Table.Cursor.New.Locked.Frame
import M0.Runtime.Kspace.Table.Cursor.Dfs.Clear.Link

/-! Return an owning cursor and the same (empty) borrowed page
after descending to the selected newly allocated guard. -/
namespace M0.Runtime.Kspace.Table.Cursor.New.Locked
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

open Iris
open PadIntegral (Read)

variable {b : BootConfig} {s t u v z : State} {a source lo hi : PAddr} {d : Nat}
    {g : Pack.Guard} {q : RegMap}

open Iris.BI Iris.ProofMode

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem dispatch (h : Ready b s a d source lo hi g) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Lock.savePC (s.own cpu)
      setupRows Lock.exitPC ((outgoing s a d source lo hi g).own cpu) := by
  have access := Tree.access cpu hc b rsw
  have save := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ h.saveRun
  have read := AllocEntry.loadLevel (rsw := rsw) (s := spilled s d a) cpu hc p cov ram h.held.frame
    Lock.levelPC Lock.levelRow 22 8 h.descriptor (h.retained p).level
  rw [(legal g).2] at read
  have call := Lock.argsPathAt (s := ranked s d a g) cpu hc image access rfl (legal g).1
    h.stack h.start h.localsAfter (show Lock.alignedMaskAt g.level &&& lo = base g lo from rfl)
  exact (save.append read).append call

theorem run (h : Ready b s a d source lo hi g) (region : Memset.Region b.ram a 4096)
    (caller : q.get 2 = Stack.addr d) (saved : Callee.Frame.Saved sizeBytes (sp d) q s.mem) :
    ∃ z, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Lock.savePC
      iprop(s.own cpu ∗ block a 4096 (fun _ => 0)) rows (jumpPc (q.get 1))
      iprop(z.own cpu ∗ block a 4096 (fun _ => 0)) ∧ Post b s z a d source lo hi g q := by
  have start := dispatch (rsw := rsw) cpu hc image p cov ram h
  have sent := h.sent p
  obtain ⟨u,dfs,done⟩ := Dfs.Clear.run (rsw := rsw) cpu hc image p cov ram (ready h sent) region
  have ret : Dfs.Empty.exitPC (outgoing s a d source lo hi g) = Lock.returnPC := by
    rw [Dfs.Empty.exitPC,sent.ra]
    decide +kernel
  rw [ret] at dfs
  have packed := Pack.fromRestored (g := g) h.layout sent.stack sent.level sent.descriptor
    sent.locals done.restored
  obtain ⟨z,path,v,body,out⟩ := publish cpu hc image (Tree.access cpu hc b rsw)
    packed sent.ending sent.origin done.restored caller (afterDfs h sent done.restored saved)
  exact ⟨z,((start.frame _).append dfs).append (path.frame _),_,u,v,sent,done,body,out⟩

theorem valid (h : Ready b s a d source lo hi g) (region : Memset.Region b.ram a 4096)
    (caller : q.get 2 = Stack.addr d) (saved : Callee.Frame.Saved sizeBytes (sp d) q s.mem) :
    (contract (GF := GF) cpu b s a d source lo hi g q).Valid phys (Tree.token cpu b rsw) cpu cfg := by
  obtain ⟨z,path,out⟩ := run (rsw := rsw) cpu hc image p cov ram h region caller saved
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists z
  iframe H
  ipureintro
  exact out

end M0.Runtime.Kspace.Table.Cursor.New.Locked
