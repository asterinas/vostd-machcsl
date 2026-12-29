import M0.Runtime.FrameAllocator.Begin.Proof

namespace M0.Runtime.FrameAllocator.Begin
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow Pools Iris M0.Regions.Normalize

set_option maxHeartbeats 1200000
set_option maxRecDepth 65536

variable {b : BootConfig} {c : Cursors} {s t u : State}

open Iris.BI Iris.ProofMode

theorem ready {done : List Mark.Kind} (fields : Live b c t.mem)
    (post : Mark.MetadataPage.Complete b c done s t) (frames : Mark.Classified b c t.mem) :
    Ready b c t :=
  ⟨Take.ready fields post,post.stock.table,frames⟩

theorem Post.inputs (post : Post b c s t) :
    Inputs (layoutFor b).regions b c.low.tail c.high.tail t.mem := by
  obtain ⟨_,take,start,out⟩ := post.trace
  exact out.inputs start take.cached

theorem Post.keep {a k v} (post : Post b c s t) (old : Report.Word s.mem a k v)
    (save : apart Caller.first 104 a k := by decide +kernel)
    (lock : apart Report.alloc 16 a k := by decide +kernel)
    (cache : apart (physical (Take.stack+32)) 32 a k := by decide +kernel)
    (zero : apart (physical (Take.stack+64)) 16 a k := by decide +kernel) :
    Report.Word t.mem a k v := by
  obtain ⟨_,take,_,out⟩ := post.trace
  exact out.writes.keep (take.keep old save lock cache) zero

theorem Post.unlocked (post : Post b c s t) : Report.Word t.mem Report.alloc 4 0 := by
  obtain ⟨_,take,_,out⟩ := post.trace
  exact out.writes.keep take.unlocked (by decide +kernel)

theorem Post.empty (post : Post b c s t) : Report.Word t.mem (Report.alloc+8) 8 0 := by
  obtain ⟨_,take,_,out⟩ := post.trace
  exact out.writes.keep take.empty (by decide +kernel)

theorem valid [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (p : Plan b) (h : Ready b c s) :
    (contract (GF := GF) cpu b c s).Valid phys K cpu cfg := by
  obtain ⟨t,execution,post⟩ := path cpu hc bank access p h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply Binary.path.consequence execution .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact post

end M0.Runtime.FrameAllocator.Begin
