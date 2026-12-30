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

theorem Issued.saved (issue : Issued img b s u v) (bal : Pool.Balance.Post v w (inputs b)) :
    ∃ q, Frames q w.mem ∧ q.get 9 = s.regs.get 8 ∧ q.get 18 = s.regs.get 9 := by
  obtain ⟨x,z,a,miss,look,_,_,done⟩ := issue.trace
  obtain ⟨entry,_,_,record,invoke,_,cache,pool⟩ := miss.trace
  rw [bal.mem]
  refine ⟨entry.regs,Frames.move invoke.saved ?_,record.lo,record.hi⟩
  intro p x old ok
  have localStep := pool.keep (cache.writes.keep old (below ok)) (above ok) (below ok)
  have locked := look.keep localStep (below ok) (above ok) (above ok)
  exact done.keep locked ⟨above ok,above ok,below ok,below ok,Nat.le_trans ok.2 (by decide +kernel)⟩

theorem Issued.frames (issue : Issued img b s u v) (bal : Pool.Balance.Post v w (inputs b)) :
    ∃ q, Frames q w.mem := by
  obtain ⟨q,frames,_⟩ := issue.saved bal
  exact ⟨q,frames⟩

theorem Frames.agree (h : Frames q m) (other : Frames r m) :
    q.get 9 = r.get 9 ∧ q.get 18 = r.get 18 := by
  have same (k : BitVec 5) (off : BitVec 12) (hit : (k,off) ∈ Next.tableSave)
      (ne : k ≠ 1) (sp : k ≠ 2) : q.get k = r.get k := by
    have get (p : RegMap) (fr : Frames p m) :
        Word m (physical (Next.tableSP + off.signExtend 64)) 8 (p.get k) := by
      have x := fr _ (List.mem_append_left _ (List.mem_map_of_mem
        (f := fun c => ((Next.tableRegs p).get 2 + c.2.signExtend 64,
          (Next.tableRegs p).get c.1)) hit))
      change Word m _ 8 ((Next.tableRegs p).get k) at x
      simp only [Next.tableRegs,RegMap.get,RegMap.set,ite_eq_right ne,ite_eq_right sp] at x
      exact x
    exact congrArg Prod.fst (Option.some.inj ((get q h).symm.trans (get r other)))
  exact ⟨same 9 88 (by decide) (by decide) (by decide),same 18 80 (by decide) (by decide) (by decide)⟩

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
