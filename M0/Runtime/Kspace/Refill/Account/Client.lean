import M0.Runtime.Kspace.Refill.Client

/-! The value debited by the first refill is exactly the number of
bytes charged by the initialization schedule. Keeping the address of
the counter separate from both pool totals avoids confusing a local
cache transfer with a user-visible allocation. -/
namespace M0.Runtime.Kspace.Refill
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

variable {img : Image} {b : BootConfig} {s u v w : State} {r q : RegMap} {old : PAddr}

def freeBefore (b : BootConfig) := BitVec.ofNat 64 (Drain.availableBytes b (Mapping.remaining b))

theorem Source.free (src : Source img b s) (ok : ImageOK img) :
    Word s.mem Feed.counter 8 (freeBefore b) := by
  have word := src.cache.seed.free
  rw [Cache.credited,Cache.Seed.initialCounter ok.initial] at word
  erw [BitVec.zero_add] at word
  exact word

theorem Issued.free (issue : Issued img b s u v) (src : Source img b s) (ok : ImageOK img)
    (bal : Pool.Balance.Post v w (inputs b)) :
    Word w.mem Feed.counter 8 (freeBefore b) := by
  rw [bal.mem]
  exact issue.keep (issue.search.keep (src.free ok))

theorem Result.free (h : Result img b s w) (src : Source img b s) :
    Word w.mem Feed.counter 8 (freeBefore b) := by
  obtain ⟨u,v,t,issue,bal,progress⟩ := h.trace
  exact progress.stack.keep (issue.free src h.linked bal) (by decide +kernel)

theorem Client.old_eq (client : Client b r q old w)
    (counter : Word w.mem Feed.counter 8 (freeBefore b)) : old = freeBefore b :=
  congrArg Prod.fst (Option.some.inj (client.counter.symm.trans counter))

theorem Issued.exactClient (issue : Issued img b s u v) (p : Plan b)
    (src : Source img b s) (ok : ImageOK img) (bal : Pool.Balance.Post v w (inputs b)) :
    ∃ r q, Client b r q (freeBefore b) w ∧ w.regs.get 1 = Pool.BalanceCall.returnPC := by
  obtain ⟨r,q,old,client,ra⟩ := issue.client p src bal
  exact ⟨r,q,client.old_eq (issue.free src ok bal) ▸ client,ra⟩

end M0.Runtime.Kspace.Refill
