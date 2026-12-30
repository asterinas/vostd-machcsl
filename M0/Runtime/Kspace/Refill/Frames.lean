import M0.Runtime.Kspace.Refill.Caller
import M0.Runtime.Kspace.Cache.Complete.Link

/-! Keep the two frames above pools::alloc through arbitrary nested
pool operations. The saved words refer to the real table constructor
caller, independently of the data pointer and vtable in the ELF. -/
namespace M0.Runtime.Kspace.Refill
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

variable {img : Image} {b : BootConfig} {s t u v w : State} {r q : RegMap} {m n : Memory}

def Frames (q : RegMap) (m : Memory) :=
  ∀ x ∈ Next.spills q, Word m (physical x.1) 8 x.2

abbrev inner (p : PAddr) :=
  (physical Next.allocSP).toNat ≤ p.toNat ∧ p.toNat + 8 ≤ initStackPA.toNat + initStackSize

theorem Frames.move (h : Frames q m)
    (keep : ∀ {p x}, Word m p 8 x → inner p → Word n p 8 x) : Frames q n := by
  have checks : ((Next.spills q).map Prod.fst).all (fun v => decide (inner (physical v))) = true :=
    by kernel_rfl
  exact fun x hx => keep (h x hx)
    (of_decide_eq_true (List.all_eq_true.mp checks _ (List.mem_map_of_mem hx)))

private theorem above {p a : PAddr} {k : Nat} (h : inner p)
    (hi : a.toNat + k ≤ (physical Next.allocSP).toNat := by decide +kernel) :
    apart a k p 8 := .inl (Nat.le_trans hi h.1)

private theorem below {p a : PAddr} {k : Nat} (h : inner p)
    (lo : initStackPA.toNat + initStackSize ≤ a.toNat := by decide +kernel) :
    apart a k p 8 := .inr (Nat.le_trans h.2 lo)

theorem Issued.frames (issue : Issued img b s u v) (bal : Pool.Balance.Post v w (inputs b)) :
    ∃ q, Frames q w.mem := by
  obtain ⟨x,z,a,miss,look,_,_,done⟩ := issue.trace
  obtain ⟨entry,_,_,_,invoke,_,cache,pool⟩ := miss.trace
  rw [bal.mem]
  refine ⟨entry.regs,Frames.move invoke.saved ?_⟩
  intro p x old ok
  have localStep := pool.keep (cache.writes.keep old (below ok)) (above ok) (below ok)
  have locked := look.keep localStep (below ok) (above ok) (above ok)
  exact done.keep locked ⟨above ok,above ok,below ok,below ok,Nat.le_trans ok.2 (by decide +kernel)⟩

theorem Frames.transfer (h : Frames q m) (effect : Pool.Transfer.Caller.Effect m n depth) :
    Frames q n :=
  h.move (fun old ok => effect.keep old (Nat.le_trans (by decide +kernel) ok.1) ok.2)

theorem Frames.afterExit {total : PAddr} (h : Frames q s.mem)
    (step : Pool.Exit.Post r s t total) : Frames q t.mem :=
  h.move (fun old ok => step.keep old (below ok) (below ok) (below ok))

theorem Frames.finish {a old : PAddr} {hit : Bool} (h : Frames q s.mem)
    (step : Cache.Complete.Post r s t a old hit) : Frames q t.mem :=
  h.move (fun word ok => step.keep word ⟨below ok,below ok⟩)

end M0.Runtime.Kspace.Refill
