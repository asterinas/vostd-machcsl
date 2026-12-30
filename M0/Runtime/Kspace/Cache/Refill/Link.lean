import M0.Runtime.Kspace.Cache.Refill.Proof
import M0.Runtime.Kspace.Cache.Enter.Link

/-! A single-page miss reaches the count scan of the current hart's
local buddy set with both the cache and the pool exclusively borrowed. -/
namespace M0.Runtime.Kspace.Cache.Refill
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF} {s : State} {d : Nat}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K)
include hc image access

theorem run (h : Ready s d) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows exitPC (t.own cpu) ∧ Post s t d := by
  obtain ⟨u,head,jump⟩ := Next.Request.run cpu hc image access h.align h.size
    (h.room.writable h.stack h.space)
  obtain ⟨v,call,entered⟩ := Enter.path cpu hc image access (cacheReady h jump)
  obtain ⟨w,push,saved⟩ := save h.room
    (entered.sp.trans (jump.sp.trans (h.room.position h.stack)))
    (entered.gp.trans ((jump.keeps 3 (by decide)).trans h.gp)) (poolSpace h jump entered)
  obtain ⟨x,acquire,held⟩ := Pool.Borrow.runAt (borrowReady h jump entered saved) h.room.tag.1
    (stampApart h.room)
  obtain ⟨y,invoke,order,upper⟩ := Pool.Order.runKeeping imageBank (s := x)
    ⟨held.alignment.trans (saved.alignment.trans entered.alignment),held.a1,held.a3,held.pool⟩
  obtain ⟨t,start,frame⟩ := beginSearch h jump entered saved held order
  have pushPath := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ push
  have lockPath := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ acquire
  have callPath := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ invoke
  have startPath := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ start
  exact ⟨t,(((((head.append call).append pushPath).append lockPath).append callPath).append startPath),
    post h ⟨u,v,w,x,y,jump,entered,saved,held,order,upper,frame⟩⟩

theorem valid (h : Ready s d) : (contract (GF := GF) cpu s d).Valid phys K cpu cfg := by
  obtain ⟨t,path,out⟩ := run cpu hc image access h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact out

end M0.Runtime.Kspace.Cache.Refill
