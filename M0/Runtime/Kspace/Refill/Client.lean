import M0.Runtime.Kspace.Refill.Frames

/-! The client keeps its original spills, a counter and a separate
page cache. A transfer can touch arbitrary free-list words and nested
call frames, provided it restores this small interface. -/
namespace M0.Runtime.Kspace.Refill
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

variable {img : Image} {b : BootConfig} {s t u v w : State} {r q : RegMap} {m n : Memory}

structure Client (b : BootConfig) (r q : RegMap) (old : PAddr) (s : State) : Prop where
  caller : Caller b r s
  frames : Frames q s.mem
  slot : ∀ i, Has s.mem (physical (Cache.pageVA KA.frameCache i)) 8
  counter : Word s.mem Feed.counter 8 old
  cpu : Word s.mem (KA.highPA KA.currentCpu) 4 0
  borrowed : Word s.mem Pool.borrowPA 8 (-1)
  held : Word s.mem Cache.Enter.borrowPA 8 (-1)
  empty : Word s.mem Cache.Enter.countPA 8 0
  locked : Word s.mem buddyLockPA 4 1

theorem Issued.client (issue : Issued img b s u v) (p : Plan b) (src : Source img b s)
    (bal : Pool.Balance.Post v w (inputs b)) :
    ∃ r q old, Client b r q old w ∧ w.regs.get 1 = Pool.BalanceCall.returnPC := by
  obtain ⟨r,caller,ra⟩ := issue.caller p src bal
  obtain ⟨q,frames⟩ := issue.frames bal
  obtain ⟨x,z,k,miss,look,_,_,done⟩ := issue.trace
  obtain ⟨_,_,_,_,_,held,empty,borrow⟩ := miss.ready
  obtain ⟨old,word⟩ := miss.service.count
  refine ⟨r,q,old,⟨caller,frames,?_,?_,?_,?_,?_,?_,?_⟩,ra⟩ <;> rw [bal.mem]
  · intro i
    exact ((miss.shape.trans look.shape).trans done.shape).has ⟨_,src.cache.seed (.page i)⟩
  · exact issue.keep (look.keep word)
  · exact issue.keep (look.keep miss.service.current)
  · exact issue.keep (look.keep borrow)
  · exact issue.keep (look.keep held)
  · exact issue.keep (look.keep empty)
  exact issue.keep look.locked

variable {old total : PAddr}
def success (b : BootConfig) : Bool := decide (granted b)

theorem Client.exit (h : Client b r q old s) (count : Word s.mem Buddy.totalPA 8 total) :
    Pool.Exit.Ready r s total :=
  h.caller.ready count h.locked h.borrowed

theorem Client.complete (h : Client b r q old s) (step : Pool.Exit.Post r s t total) :
    Cache.Complete.Ready (Cache.Restore.caller q) t (t.regs.get 11) old (success b) := by
  obtain ⟨tag,_,gp,regs⟩ := step.result
  have matchTag : t.regs.get 10 = if success b then 1 else 0 := by
    simpa only [success,decide_eq_true_eq] using tag.trans h.caller.success
  have ready := Cache.Batch.ready ((regs 18 (by decide)).trans h.caller.cache)
    ((regs 19 (by decide)).trans h.caller.page) matchTag (step.keep h.held)
    (step.keep h.empty) (fun _ i => step.shape.has (h.slot i))
  exact Cache.Complete.ready q ready (gp.trans h.caller.gp)
    ((regs 8 (by decide)).trans h.caller.bytes) ((regs 9 (by decide)).trans h.caller.sie)
    ((regs 2 (by decide)).trans h.caller.caller)
    (Cache.Restore.initial (h.frames.afterExit step)) (step.keep h.cpu) (step.keep h.counter)

end M0.Runtime.Kspace.Refill
