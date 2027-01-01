import M0.Runtime.Kspace.Table.Cursor.New.Return.Client
import M0.Runtime.Kspace.Table.Cursor.New.Pack.Link
import M0.Runtime.Kspace.Table.Cursor.New.Return.Link

/-! Finish either cursor after the recursive lock returns. Only the
selected guard, bounds and caller registers determine the result. -/
namespace M0.Runtime.Kspace.Table.Cursor.New
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

variable {b : BootConfig} {bank : RamBank} {s t u v : State} {a lo hi source limit : PAddr}
    {d i : Nat} {x : BitVec 32} {stop : Bool}

open Iris

def publishRows := Pack.rows ++ Return.rows

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
include hc image access

theorem publish {r : RegMap} {g : Pack.Guard} (ready : Pack.ReadyAt u a d source hi g)
    (stop : t.regs.get 9 = hi) (start : t.regs.get 19 = lo)
    (restored : Dfs.Restored t u (d-240)) (caller : r.get 2 = Stack.addr d)
    (saved : Callee.Frame.Saved sizeBytes (sp d) r u.mem) :
    ∃ q, Binary.path phys K cpu cfg Lock.returnPC (u.own cpu) publishRows (jumpPc (r.get 1))
      (q.own cpu) ∧ ∃ v, Pack.PostAt u v a d source hi g ∧ Return.PostAt v q r d source lo hi g.level := by
  obtain ⟨v,pack,packed⟩ := Pack.runAt cpu hc image access ready
  obtain ⟨q,ret,out⟩ := Return.runAt cpu hc image access
    (Return.ofRestored ready.layout stop start restored packed caller saved)
  exact ⟨q,pack.append ret,v,packed,out⟩

theorem publishAt {r : RegMap} {baseVA : PAddr}
    (p : Plan b) (ready : Lock.ReadyAt b s a limit x d source lo hi)
    (lock : Lock.PostAt b s t a limit x d source lo hi baseVA)
    (restored : Dfs.Restored t u (d-240)) (caller : r.get 2 = Stack.addr d)
    (saved : Callee.Frame.Saved sizeBytes (sp d) r s.mem) :
    ∃ q, Binary.path phys K cpu cfg Lock.returnPC (u.own cpu) publishRows (jumpPc (r.get 1))
      (q.own cpu) ∧ ∃ v, Pack.PostAt u v a d source hi (Pack.directGuard limit) ∧
        Return.PostAt v q r d source lo hi (level limit) :=
  publish cpu hc image access (Pack.fromDfsAt ready.layout lock restored) lock.ending lock.origin
    restored caller (Pack.savedAfterDfs p ready lock restored saved)

end M0.Runtime.Kspace.Table.Cursor.New
