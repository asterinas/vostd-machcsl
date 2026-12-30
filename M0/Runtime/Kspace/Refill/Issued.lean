import M0.Runtime.Kspace.Refill.Source
import M0.Runtime.Kspace.Pool.Serve.Link
import M0.Runtime.Kspace.Pool.Balance.Link

/-! The first balancing call sees the live post-debit amount. Both
the requested size and the empty local pool follow from the caller. -/
namespace M0.Runtime.Kspace.Refill
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

def inputs (b : BootConfig) : Pool.Balance.Inputs :=
  ⟨KA.localPool + 8,Pool.stack,Buddy.lock,0,BitVec.ofNat 32 b.harts,
    Pool.Serve.amount (model b) 3,0⟩

def balanceTarget (b : BootConfig) :=
  if (inputs b).move = some true then KA.balanceToLocal else Pool.BalanceCall.returnPC

structure Issued (img : Image) (b : BootConfig) (s u t : State) : Prop where
  trace : ∃ x z, ∃ r : RegMap, Kspace.Post img s x ∧ Pool.Fallback.Post (model b) 3 x u ∧
    (∀ k ∈ [2,3,8,9,18,19,20,21,22,23,24,25,26,27], r.get k = x.regs.get k) ∧
    Pool.Serve.Ready b (model b) 3 u r z ∧ Pool.Serve.Post b (model b) 3 u r t

variable {img : Image} {b : BootConfig} {s u t : State}

theorem count (p : Plan b) : (inputs b).cpus.toNat = b.harts :=
  Nat.mod_eq_of_lt p.count

theorem positive (p : Plan b) : (inputs b).cpus.setWidth 64 ≠ 0 := by
  intro eq
  have zero := congrArg BitVec.toNat eq
  rw [BitVec.toNat_setWidth,count p,Nat.mod_eq_of_lt (Nat.lt_trans p.count (by decide))] at zero
  exact (Nat.ne_of_gt p.valid.hartsPos) zero

theorem route (b : BootConfig) :
    (inputs b).move = if 16 ≤ (inputs b).total.toNat / (inputs b).cpus.toNat then some true else none :=
  (inputs b).empty rfl

namespace Issued
variable (h : Issued img b s u t)
include h

theorem search : Post img b s u := by
  obtain ⟨x,_,_,miss,lookup,_⟩ := h.trace
  exact ⟨x,miss,lookup⟩

theorem keep {a n x} (old : Word u.mem a n x)
    (outside : Pool.Success.Outside a n := by decide +kernel) : Word t.mem a n x := by
  obtain ⟨_,_,_,_,_,_,_,post⟩ := h.trace
  exact post.keep old outside

theorem framed : Framed t.mem := by
  obtain ⟨_,_,_,_,_,_,_,post⟩ := h.trace
  exact h.search.framed.keep post.shape

theorem empty (src : Source img b s) (image : ImageOK img) : Cache.LocalEmpty t.mem := by
  obtain ⟨_,_,_,_,_,_,_,post⟩ := h.trace
  exact Pool.Success.Outside.localEmpty post.keep (h.search.empty src image)

theorem balance (p : Plan b) (src : Source img b s) (image : ImageOK img) :
    Pool.Balance.Ready t (inputs b) := by
  obtain ⟨_,_,r,miss,lookup,saved,_,post⟩ := h.trace
  obtain ⟨_,_,_,_,_,_,_,pool⟩ := miss.trace
  obtain ⟨guard,tag⟩ := lookup.guard
  refine ⟨post.lists.trans ((saved _ (by decide)).trans pool.lists),post.guard,?_,?_,?_,?_,?_,
    positive p,?_⟩ <;> dsimp only [inputs]
  · exact ⟨by decide +kernel,h.keep tag⟩
  · decide +kernel
  · exact ⟨by decide +kernel,h.keep guard⟩
  · exact ⟨by decide +kernel,post.total⟩
  · exact ⟨by decide +kernel,h.keep (h.search.cpu src)⟩
  · exact ⟨by decide +kernel,h.empty src image 72⟩

theorem target : (inputs b).exitPC t = balanceTarget b := by
  obtain ⟨_,_,_,_,_,_,_,post⟩ := h.trace
  rw [Pool.Balance.Inputs.exitPC,balanceTarget,route b,post.ra]
  by_cases enough : 16 ≤ (inputs b).total.toNat / (inputs b).cpus.toNat
  · rw [ite_eq_left enough]; rfl
  · rw [ite_eq_right enough]; rfl

end Issued
end M0.Runtime.Kspace.Refill
