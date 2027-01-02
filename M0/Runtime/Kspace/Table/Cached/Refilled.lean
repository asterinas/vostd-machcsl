import M0.Runtime.Kspace.Table.Cached.Available
import M0.Runtime.Kspace.Table.Cached.Link

/-! A successful refill returns the first page directly. The other
seven pages are in the local cache. The ownership and counter equations
are independent of the pool that supplied the block. -/
namespace M0.Runtime.Kspace.Table.Cached
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Pool.Transfer.Pools (View)

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

variable {b : BootConfig} {r : FreeRAM} {root a z old : PAddr} {y y' : View}
    {history : Refill.History} {k : Nat} {used : List PAddr} {m n : Memory}
    {img : Image} {real : BootImage} {d : Nat}

def received (r : FreeRAM) (a old : PAddr) (used : List PAddr) : Inventory :=
  ⟨r.takeRange a 4096,pending a,a :: used,old-4096⟩

structure Refilled (b : BootConfig) (root : PAddr) (r : FreeRAM) (a old : PAddr)
    (y : View) : Prop where
  frame : Pool.Split.Block b a 3
  fresh : ∀ z ∈ a :: pending a, Fresh b root r z
  away : ∀ z ∈ a :: pending a, Reserve.Away y z
  balance : old.toNat = y.g.amount.toNat + y.l.amount.toNat + 32768
  free : Available b (remainder r (a :: pending a)) y

theorem Available.refilled (h : Available b r y) (prior : Refill.Ledger b y history)
    (later : Refill.Ledger b y' (history.take a 3)) (frame : Pool.Split.Block b a 3)
    (count : old.toNat = y.g.amount.toNat + y.l.amount.toNat)
    (fresh : ∀ z ∈ a :: pending a, Fresh b root r z) :
    Refilled b root r a old y' := by
  refine ⟨frame,fresh,?_,?_,h.after prior later frame⟩
  · intro z mem hit
    exact ((later.remaining _).mp hit).2 (.inr (batchPage frame mem).2)
  have before := prior.bytes
  have after := later.bytes
  change y'.g.amount.toNat + y'.l.amount.toNat + (history.bytes + 32768) = _ at after
  omega

theorem Available.localRefill (h : Available b r y) (prior : Refill.Ledger b y history)
    (frame : Pool.Split.Block b a 3) (parent : Reserve.Away y root)
    (lo : Bare.entryPC.toNat ≤ a.toNat) (hi : a.toNat + 4096 ≤ linearLimit)
    (count : old.toNat = y.g.amount.toNat + y.l.amount.toNat)
    (change : Pool.LocalTake.Change y.g y.l 3 k a) :
    Refilled b root r a old (Pool.LocalTake.after y 3 k a) :=
  h.refilled prior (change.ledger prior) frame count (h.localBatch frame parent lo hi change)

namespace Refilled
variable (h : Refilled b root r a old y)
include h

theorem head : Fresh b root r a := h.fresh a List.mem_cons_self

theorem remaining (z : PAddr) (mem : z ∈ pending a) :
    Fresh b root (r.takeRange a 4096) z := by
  obtain ⟨diff,region,free⟩ := h.fresh z (List.mem_cons_of_mem _ mem)
  have lt := (Pages.pos h.frame (Nat.le_refl _) (List.mem_reverse.mp mem)).1
  have al := h.frame.frame.aligned
  have cl := (batchPage h.frame (List.mem_cons_of_mem _ mem)).1.aligned
  exact ⟨diff,region,free.after_range (by unfold apart; omega)⟩

theorem paid (used : List PAddr) :
    (finish (received r a old used)).count.toNat = y.g.amount.toNat + y.l.amount.toNat := by
  have sum := h.balance
  change (charge (old-4096) (pending a).length).toNat = _
  rw [length]
  change (old - 4096 - (28672 : PAddr)).toNat = _
  rw [BitVec.sub_sub,show (4096 : PAddr) + 28672 = 32768 from rfl,
    BitVec.toNat_sub_of_le (by change 32768 ≤ old.toNat; omega)]
  change old.toNat - 32768 = _
  omega

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem sequence (img : Image) (real : BootImage) (history : Refill.History)
    (used : List PAddr) :
    Loop.Sequence (supply (GF := GF) y img b root real history)
      (received r a old used) (pending a) (finish (received r a old used)) :=
  Cached.sequence y img real h.remaining (separated h.frame) history

theorem acquired (p : Plan b) (room : AllocEntry.Room d) (low : 48 ≤ d)
    (parent : Slot.Frame b root) (reserve : Reserve b m root y history)
    (pages : Pages b m (Cache.Hit.batch a 7) (old-4096)) (ro : ReadOnly img m)
    (effect : AllocEntry.Success.Effect b root a d m n)
    (archive : Archive b root y used (a :: pending a) m)
    (cell : ∃ word, DirectMap.PTE.Encode.ISA m word b.harts) :
    (supply (GF := GF) y img b root real history).acquired (received r a old used) a n := by
  have direct := h.away a List.mem_cons_self
  have live : Ready img b (received r a old used) m := by
    refine ⟨?_,ro,cell⟩
    simpa only [received,pending,List.reverse_reverse] using pages
  have first : a ∉ pending a := fun mem => Pages.headFree h.frame (List.mem_reverse.mp mem)
  refine ⟨Cached.acquired live p room low parent h.frame.frame first ?_ effect,
    reserve.acquired p room (by omega) parent h.frame.frame direct effect,direct,
    archive.acquire p room (by omega) h.frame.frame h.head.1 first direct effect,
    fun z mem => h.away z (List.mem_cons_of_mem _ mem)⟩
  exact fun mem => (h.fresh root (List.mem_cons_of_mem _ mem)).1 rfl

end Refilled
end M0.Runtime.Kspace.Table.Cached
