import M0.Runtime.Kspace.Table.DirectMap.Initial.Spec
import M0.Runtime.Kspace.Table.DirectMap.Enter.Link
import M0.Runtime.Kspace.Table.DirectMap.Check.Link
import M0.Runtime.Kspace.Table.DirectMap.Branch.Link

/-! Follow the actual loaded PTE through the valid-bit test. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Initial
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Replenish.Cycle (Output)

set_option maxRecDepth 32768
set_option maxHeartbeats 2400000

variable {s t u : State} {a child limit : PAddr} {d : Nat} {b : BootConfig}
    {out : Output}

open Iris.BI Iris.ProofMode
variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
include hc image access
variable (ram : b.ram.Within machine.ram)
include ram

theorem run (h : Ready s b a child limit d out) (real : BootImage) :
    ∃ t, Binary.path phys K cpu cfg DirectMap.exitPC
      iprop(s.own cpu ∗ Cursor.Dfs.Root.owned real a out) rows (Branch.target limit)
      iprop(t.own cpu ∗ Cursor.Dfs.Root.owned real a out) ∧ Post s t a child limit d := by
  obtain ⟨u,entry,post⟩ := Enter.run cpu hc image access h.call
  have args : Check.Ready u limit d := ⟨post.cursor,post.level,post.factor,post.bias⟩
  obtain ⟨v,read,test⟩ := Check.run cpu hc image access ram args post.object h.frame h.lookup real
  have ready : Branch.Ready v (Enter.sp d) (Stack.addr d + 48) (Stack.addr d + 208) :=
    ⟨(test.keeps 2 (by decide)).trans post.stack,(test.keeps 8 (by decide)).trans post.cursor,
     (test.keeps 9 (by decide)).trans post.arg⟩
  obtain ⟨t,call,done⟩ := Branch.run cpu hc image access limit ready
  exact ⟨t,((entry.frame _).append read).append (call.frame _),u,v,post,test,done⟩

theorem valid (h : Ready s b a child limit d out) (real : BootImage) :
    (contract (GF := GF) cpu real s a child limit d out).Valid phys K cpu cfg := by
  obtain ⟨t,path,post⟩ := run cpu hc image access ram h real
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact post

end M0.Runtime.Kspace.Table.DirectMap.Initial
