import M0.Runtime.Kspace.Table.Replenish.Protected
import M0.Runtime.Kspace.Table.Replenish.Admissible

/-! A result suitable for the page-table constructor. The count is a
natural byte budget as well as a machine word. Derive the seven cached
pages, ownership and the new budget from the same ledger change. -/
namespace M0.Runtime.Kspace.Table.Replenish
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {img : Image} {b : BootConfig} {s t u v w : State} {r : FreeRAM} {xs : List PAddr}
    {a z old : PAddr} {x : BitVec 32} {m n : Memory} {d : Nat}
open Iris.BI Iris.ProofMode
variable {root : PAddr} {real : BootImage} {l : BitVec 8} {used : List PAddr} {i : Nat}
open Pool.Transfer.Pools (View)
variable {y : View} {f : Bytes} {regs : RegMap} {cnt : BitVec 16}
open Pool
variable {r₀ q : RegMap}
variable {history : Refill.History} {inv : Cached.Inventory} {y' : View}
    {prev : State} {value : PAddr}

structure Receipt (img : Image) (b : BootConfig) (s z : State) (root a : PAddr)
    (d : Nat) (inv : Cached.Inventory) (prior y : View) (history : Refill.History) : Prop where
  restored : AllocEntry.Restored s.regs z.regs
  tag : z.regs.get 10 = 1
  payload : z.regs.get 11 = a
  preserved : AllocEntry.Success.Preserved b root d s.mem z.mem
  outside : ∀ {page} {q : PAddr} {k x}, Slot.Frame b page → Reserve.Away prior page →
    (Slot.pa b page 0).toNat ≤ q.toNat → q.toNat + k ≤ (Slot.pa b page 0).toNat + 64 →
    Word s.mem q k x → Word z.mem q k x
  away : ∀ {page}, Reserve.Away prior page → Reserve.Away y page
  removed : ∀ page ∈ a :: Cached.pending a, ¬ Reserve.Away prior page
  released : Insertion.Released b z.mem a
  ro : ReadOnly img z.mem
  reserve : Reserve b z.mem root y (history.take a 3)
  pages : Pages b z.mem (Cache.Hit.batch a 7) (inv.count-4096)
  batch : Cached.Refilled b root inv.pool a inv.count y

theorem receipt {z : State} (p : Plan b) (frame : Slot.Frame b root) (room : AllocEntry.Room d)
    (ledger : Refill.Ledger b y history)
    (budget : inv.count.toNat = y.g.amount.toNat + y.l.amount.toNat)
    (supply : Cached.Available b inv.pool y)
    (low : Bare.entryPC.toNat ≤ a.toNat) (high : a.toNat + 4096 ≤ linearLimit)
    (h : Prior img b s t root d inv.count y r₀ q)
    (hold : Recovered img b t u a d y y')
    (post : Cache.Refill.Resume.Post s u z inv.count a true) :
    Receipt img b s z root a d inv y y' history := by
  have record := hold.ledger ledger
  have away {page} (before : Reserve.Away y page) : Reserve.Away y' page := by
    intro hit
    obtain ⟨found,out⟩ := (record.remaining _).mp hit
    exact before ((ledger.remaining _).mpr ⟨found,fun yes => out (.inl yes)⟩)
  have eligible := supply.fresh hold.inside.toBlock h.post.held.away low high hold.removed
  have batch := supply.refilled ledger record hold.inside.toBlock budget eligible
  have fund : 32768 ≤ inv.count.toNat := by have := batch.balance; omega
  have saved {page : PAddr} (fr : Slot.Frame b page) (off : Reserve.Away y page) :=
    chain (h.protected p fr room) (chain (hold.preserved fr off) (returning p fr post))
  refine ⟨?_,post.tag,post.payload rfl,saved frame h.post.held.away,
    ?_,@away,?_,hold.released.keep post.shape
    (post.copy p hold.inside.frame),post.ro hold.ro,
    post.reserve p record (away h.post.held.away) hold.stored hold.glob hold.loc hold.size hold.lock hold.cpus,
    post.pages rfl p hold.inside hold.cpu hold.bounds fund,batch⟩
  · intro k hk
    by_cases eq : k = 3
    · subst k; exact post.gp.trans h.input.ready.gp.symm
    exact post.regs k (by simpa only [List.mem_cons,eq,false_or] using hk)
  · intro page addr k x fr off lo hi word
    exact (saved fr off).keep word (.inr (.inl ⟨lo,hi⟩))
  intro page mem off
  exact off (hold.removed (Cached.batchPage hold.inside.toBlock mem).2)

theorem Receipt.resume {z : State}
    (h : Receipt img b s z root a d inv y' y history) (p : Plan b)
    (iter : Loop.Iteration b regs prev root d i x l cnt)
    (ready : AllocEntry.Ready b prev root d i value l)
    (called : AllocEntry.Called prev s d l) (lower : 16 ≤ d) :
    AllocEntry.Success.Input b prev z root a d i l cnt := by
  have head := h.batch.fresh a List.mem_cons_self
  have args : AllocEntry.Claimed.Input b z a d l :=
    ⟨(h.restored 2 (by decide)).trans called.stack,h.tag,h.payload,
      (h.restored 21 (by decide)).trans called.level,
      fun hit => h.preserved.has (called.space iter.live.space hit),
      h.batch.frame.frame,h.pages.bounds,h.released,ready.room⟩
  exact AllocEntry.Success.resume p ready called args iter.count h.restored h.preserved
    iter.region head.2.1 head.1 lower

end M0.Runtime.Kspace.Table.Replenish
