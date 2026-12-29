import M0.Runtime.FrameAllocator.Take.Proof
import M0.Runtime.FrameAllocator.Live

/-! The first frame allocator call can reuse the previous callee's
save area. The allocator fields are those kept through the descriptor
constructors. The EARLY_INFO table remains readable afterwards. -/
namespace M0.Runtime.FrameAllocator.Take
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow Pools
open M0.Regions.Normalize Iris Iris.BI Iris.ProofMode

set_option maxHeartbeats 1800000
set_option maxRecDepth 65536

variable {a : Arena} {low high : PAddr} {s t : State} {b : BootConfig} {c : Cursors}
    {done : List Mark.Kind} {rs : List Region}

theorem ready (fields : Live b c t.mem) (post : Mark.MetadataPage.Complete b c done s t) :
    Ready t b c.low.tail c.high.tail := by
  obtain ⟨_,saved⟩ := post.stock.saved
  exact ⟨post.sp,fun x hit => ⟨_,saved.read x hit⟩,post.stock.space,fields⟩

theorem Post.table (post : Post s t a low high) (old : Mark.Table rs s.mem) :
    Mark.Table rs t.mem := by
  obtain ⟨_,_,save,lock,cache⟩ := post.trace
  exact ((old.keep save).keep lock).keep cache

theorem Post.gp (post : Post s t a low high) : t.regs.get 3 = s.regs.get 3 :=
  post.keeps 3 (by decide)

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}

theorem path (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (h : Ready s a low high) :
    ∃ t : State, Binary.path phys K cpu cfg entry (s.own cpu) rows exitPC (t.own cpu) ∧
      Post s t a low high := by
  have save := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (setupRun h)
  have step := Atomic.allocatorValidWith cpu hc access lockPC amo 12 10 11
  have set := Atomic.Update.liftWith step (acquire h)
  have clear := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (runTake h)
  exact ⟨_,(save.append set).append clear,postOf h⟩

theorem valid (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (h : Ready s a low high) :
    (contract (GF := GF) cpu s a low high).Valid phys K cpu cfg := by
  obtain ⟨out,step,post⟩ := path cpu hc bank access h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply Binary.path.consequence step .rfl
  iintro H
  iexists out
  iframe H
  ipureintro
  exact post

end M0.Runtime.FrameAllocator.Take
