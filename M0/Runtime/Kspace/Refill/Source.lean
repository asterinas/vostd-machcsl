import M0.Runtime.Format.Allocator
import M0.Runtime.Kspace.Refill
import M0.Runtime.Kspace.Pool.Finish.Spec

/-! Recover the descriptor partition, list model and two tracking
bounds from the same allocator trace that produced the CPU-local
initialization facts. -/
namespace M0.Runtime.Kspace.Refill
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator

set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

structure Source (img : Image) (b : BootConfig) (t : State) : Prop where
  supply : ∃ r, Captured.Supply b (Mapping.remaining b) r
  published : Drain.Published b (Mapping.remaining b) t.mem
  track : Track.Published (Track.region b) t.mem
  returned : Drain.Returned img t
  cache : Cache.Live img b t.mem (Cache.credited img b (Mapping.remaining b))

variable {img : Image} {b : BootConfig} {s t u : State} {r : FreeRAM} {tree : Tree.Model}

theorem origin (p : Plan b) (all : Input.mappedAll b)
    (h : Input.allocatorPost img b s t r tree) :
    Source img b t ∧ Captured.Supply b (Mapping.remaining b) r ∧
      ∃ n, Report.Word t.mem preemptPA 4 n := by
  obtain ⟨_,prior,path⟩ := h
  rw [ite_eq_left all] at path
  obtain ⟨v,w,x,z,a,used,init,iter,call,charge,complete,returned,cache⟩ := path
  have frames := charge.classified p (call.classified p init.frames)
  have result := Drain.result p used.supply all.1 complete frames
  have fields := (used.returned p).published
  have track : Track.Published (Track.region b) t.mem :=
    ⟨complete.keep (charge.keep (call.keep (init.keep fields.beginAt))),
      complete.keep (charge.keep (call.keep (init.keep fields.endAt)))⟩
  rw [Input.borrowPost,ite_eq_left all.1] at prior
  obtain ⟨n,_,_,_,_,_,_,_,_,_,_,_,left⟩ := prior
  rw [Input.returnPost,ite_eq_left all.2] at left
  exact ⟨⟨⟨r,used.supply⟩,result.toPublished,track,returned,cache⟩,used.supply,
    n,complete.keep (charge.keep (call.keep (init.keep (used.keep p left.counter))))⟩

theorem source (p : Plan b) (all : Input.mappedAll b)
    (h : Input.allocatorPost img b s t r tree) : Source img b t :=
  (origin p all h).1

theorem Source.stock (h : Source img b t) : Stock b t.mem :=
  ⟨h.published.lockWord,h.published.stored⟩

theorem Post.track (h : Post img b s u) (src : Source img b s) :
    Track.Published (Track.region b) u.mem :=
  ⟨h.keep src.track.beginAt,h.keep src.track.endAt⟩

theorem Post.dispatch (h : Post img b s u) (image : ImageOK img) : Pool.Finish.Dispatch u.mem := by
  obtain ⟨_,miss,lookup⟩ := h.trace
  have d := image.drop.dispatch miss.service.ro
  exact ⟨lookup.keep d.destructor,lookup.keep d.callback⟩

theorem Post.framed (h : Post img b s u) : Framed u.mem := by
  obtain ⟨_,miss,lookup⟩ := h.trace
  exact miss.service.stack.keep lookup.shape

theorem Post.cpu (h : Post img b s u) (src : Source img b s) :
    Report.Word u.mem (KA.highPA KA.numCpus) 4 (BitVec.ofNat 32 b.harts) :=
  h.keep src.cache.cpus

theorem Post.empty (h : Post img b s u) (src : Source img b s) (image : ImageOK img) :
    Cache.LocalEmpty u.mem := by
  have ok : ∀ i : Fin 73, let a := Cache.poolWordPA i
      apart initStackPA (Release.depthAt .kspace) a 8 ∧ apart Caller.first 104 a 8 ∧
      apart (physical Record.ptr) 69 a 8 ∧ apart Rust.serialPA 4 a 8 ∧
      apart Cache.Enter.borrowPA 8 a 8 ∧ apart Pool.borrowPA 8 a 8 ∧
      apart buddyLockPA 4 a 8 := by decide +kernel
  intro i
  obtain ⟨a,c,d,e,f,g,j⟩ := ok i
  exact h.keep (src.cache.seed.localEmpty image.initial i) a c d e f g j

end M0.Runtime.Kspace.Refill
