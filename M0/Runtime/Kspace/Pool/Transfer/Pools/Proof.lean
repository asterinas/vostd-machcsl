import M0.Runtime.Kspace.Pool.Transfer.Pools.Allocate
import M0.Runtime.Kspace.Pool.Transfer.Pools.Insert
import M0.Runtime.Kspace.Pool.Transfer.Global.Link
import M0.Runtime.Kspace.Pool.Transfer.Caller.Link

/-! Discharge the two callback obligations with the linked machine
paths. The client supplies a legal sequence of allocator operations,
without any execution assumptions about the two callees. -/
namespace M0.Runtime.Kspace.Pool.Transfer.Pools
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open FrameAllocator.Lists (Model)

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2}
    {b : BootConfig} {g : Model} {s : State} {d k : Nat}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
include hc bank p cov ram

theorem callbacks (g : Model) (before : Memory) :
    Caller.Callbacks (GF := GF) ⟨cpu,cfg,Tree.token cpu b rsw,rows⟩ (model (heap p g before)) := by
  refine ⟨transferRows,?_,?_⟩
  · intro x y k out d s step small lo hi al live space stack src order
    change 240 ≤ d at lo
    change Live b g before x s.mem at live
    obtain ⟨clear,rfl,room,rfl⟩ := step
    have h : Global.Ready b x.g d k s :=
      ⟨⟨stack,src,order,small,by omega,hi,al,space⟩,lo,Global.buckets live.stored,
        live.pub,live.dispatch,fun hit => live.inventory _ hit _ (Global.member small hit),room⟩
    obtain ⟨t,path,post⟩ := Global.run (rsw := rsw) cpu hc bank p cov ram h
    refine ⟨t,Replay.Program.embedTransition path globalRows,
      ⟨post.regs,post.effect,live.allocate h post clear⟩,?_,?_⟩
    · rw [post.tag]
      split <;> rfl
    intro a eq
    split at eq
    · rename_i hit
      exact (post.addr hit).trans (Option.some.inj eq)
    cases eq
  intro x y k a d s step small lo hi al live space args
  change 240 ≤ d at lo
  change Live b g before x s.mem at live
  obtain ⟨⟨n,pending⟩,away,room,rfl⟩ := step
  have q := live.pending pending
  have ready := LocalInsert.fromArgs args small (by omega) hi al q.align q.frame q.head
    live.stored live.pub space away room
  obtain ⟨t,path,post⟩ := LocalInsert.run (rsw := rsw) cpu hc bank p cov ram ready
  have save : (Insertion.first (Stack.addr (d-192))).toNat = initStackPA.toNat + (d-192+88) :=
    (allocationLayout (d-192) (by omega) (by omega)).2
  exact ⟨t,Replay.Program.embedTransition path localRows,post.keeps,
    post.caller p ready (by omega) hi al,live.insert p ready post pending (by omega)⟩

theorem run {y : View} (h : Ready b g s d k)
    (eval : ∀ H : Heap, Caller.Eval (model H) (initial g) k y) (done : y.pending = none) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Transfer.entry
      (s.own cpu) rows (jumpPc (s.regs.get 1)) (t.own cpu) ∧ Post b g s t d y := by
  have access := Tree.access cpu hc b rsw
  have calls := callbacks (rsw := rsw) cpu hc bank p cov ram g s.mem
  obtain ⟨t,path,post⟩ := Caller.run ⟨hc,bank,access,calls⟩ (h.caller p) (eval _)
  exact ⟨t,path,post.holds,post.regs,post.effect,done,_,h.order,h.small,eval⟩

end M0.Runtime.Kspace.Pool.Transfer.Pools
