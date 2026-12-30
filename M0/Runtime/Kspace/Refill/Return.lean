import M0.Runtime.Kspace.Refill.Settlement
import M0.Runtime.Kspace.Refill.Preserve
import M0.Runtime.Kspace.Refill.Account.Debit

/-! Return an actual batch to the client, including the seven
interior pages in the boot CPU's cache. The total published at unlock
is the global amount after the optional transfer. -/
namespace M0.Runtime.Kspace.Refill
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

variable {img : Image} {b : BootConfig} {s t u v w : State} {r q : RegMap} {m n : Memory}
open Iris
open Pool.Transfer.Pools (View)

def returning := Pool.Transfer.Pools.rows ++ delivery

structure Returned (b : BootConfig) (s t : State) (y : View) (old : PAddr) : Prop where
  receipt : Receipt b s
  trace : ∃ u r q, Settlement b s u y ∧ Delivered b r q u t old y.g.amount

namespace Returned
variable {y : View} {old : PAddr} (h : Returned b s t y old)
include h

theorem stored (p : Plan b) : Pool.Local.Stored b t.mem Pool.Local.primary y.g y.l := by
  obtain ⟨_,_,_,step,out⟩ := h.trace
  exact out.stored p (step.stored h.receipt)

theorem published : Word t.mem buddySizePA 8 y.g.amount ∧ Word t.mem Buddy.totalPA 8 y.g.amount ∧
    Word t.mem buddyLockPA 4 0 ∧ Word t.mem Pool.borrowPA 8 0 ∧
    Word t.mem Cache.Enter.borrowPA 8 0 := by
  obtain ⟨_,_,_,_,out⟩ := h.trace
  exact out.published

theorem cpus : Word t.mem (KA.highPA KA.numCpus) 4 (BitVec.ofNat 32 b.harts) := by
  obtain ⟨_,_,_,step,out⟩ := h.trace
  exact out.keep (step.shared h.receipt.cpus)

theorem pages (p : Plan b) (hit : granted b) :
    Insertion.Released b t.mem (block b) ∧ Pool.Split.Interior b t.mem (block b) 3 := by
  obtain ⟨u,_,_,step,out⟩ := h.trace
  have old := h.receipt.interior hit
  have frame := old.frame
  have start : allocated b (block b).toNat :=
    ⟨hit,Nat.le_refl _,Nat.lt_add_of_pos_right (Pool.Split.pos 3)⟩
  refine ⟨out.released p frame ((h.receipt.granted hit).keep step.shape
    (step.copy h.receipt frame start)),old.toBlock,?_⟩
  intro a f lo hi
  have keep : Lists.Copy b s.mem u.mem a := step.copy h.receipt f ⟨hit,Nat.le_of_lt lo,hi⟩
  exact Lists.Copy.cell (out.copy p f) (Lists.Copy.cell keep (old.free f lo hi))

end Returned

theorem Returned.counter {y} (h : Returned b s t y (freeBefore b)) :
    Word t.mem Feed.counter 8 (freeAfter b) := by
  obtain ⟨_,_,_,_,out⟩ := h.trace
  exact out.counter

theorem finish [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
    (src : Source img b s) (h : Result img b s u) (ordinary : ¬ recursive b)
    (full : Whole buddyLockPA 4 u.mem) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (balanceTarget b)
      (u.own cpu) returning Next.allocReturn (t.own cpu) ∧ ∃ y, Returned b u t y (freeBefore b) := by
  have receipt := h.receipt p src
  obtain ⟨r,q,client,ra⟩ := h.client p src ordinary
  obtain ⟨y,v,first,step⟩ := settle (rsw := rsw) cpu hc bank p cov ram src h ordinary ra
  have count := (step.stored receipt).globalAmount
  obtain ⟨t,last,out⟩ := deliver cpu hc bank (Tree.access cpu hc b rsw)
    (step.client client) count (step.shape.whole full)
  exact ⟨t,first.append last,y,receipt,v,r,q,step,out⟩

end M0.Runtime.Kspace.Refill
