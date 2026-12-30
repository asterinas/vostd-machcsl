import M0.Runtime.Kspace.Table.Replenish.Recovered
import M0.Runtime.Kspace.Table.Replenish.Locked
import M0.Runtime.Kspace.Pool.Transfer.Pools.Allocate
import M0.Runtime.Kspace.Pool.Release.Stored

/-! A successful global fallback debits the shared pool. Updating
the common list-ID counter leaves the local coverage unchanged.
The bounds below are independent of the preceding allocation history. -/
namespace M0.Runtime.Kspace.Table.Replenish.Locked
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)
open Pool Pool.Transfer
open Pool.Transfer.Pools (View)
open Cache.Refill (poolSP)
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

variable {img : Image} {b : BootConfig} {s t u v w : State} {root old : PAddr}
    {d : Nat} {y : View} {r q : RegMap}

open Pool.Success (Covered Coverage Inventory)
open Pool.Serve (block current granted)

theorem ledgerOfHit {history req} (small : req < 32) (hit : granted y.g req)
    (cov : Coverage y.g (current y.g req) (block y.g req) req)
    (prev : Refill.Ledger b y history) :
    Refill.Ledger b ⟨current y.g req,Global.sync (current y.g req) y.l,none⟩
      (history.take (block y.g req) req) := by
  obtain ⟨exactG,debit⟩ := prev.globalExact.debit (req := req) small
  rw [Serve.consumed,ite_eq_left hit] at debit
  refine ⟨exactG,prev.localExact.move rfl rfl,?_,cov.unique,prev.localUnique,?_,?_⟩
  · change (current y.g req).amount.toNat + y.l.amount.toNat +
      (history.bytes + Buddy.chunkBytes req) = _
    have old := prev.bytes
    omega
  · intro pos
    change Covered (current y.g req) pos ∨ Covered y.l pos ↔ _
    rw [cov.remaining pos]
    have apart : Covered y.l pos → ¬ (Lists.Block.mk (block y.g req) req).contains pos :=
      fun localHit inside => prev.disjoint pos (cov.inside inside) localHit
    have remaining := prev.remaining pos
    simp only [Refill.History.take,not_or]
    constructor
    · rintro (⟨old,off⟩ | old)
      · exact ⟨(remaining.mp (.inl old)).1,(remaining.mp (.inl old)).2,off⟩
      exact ⟨(remaining.mp (.inr old)).1,(remaining.mp (.inr old)).2,apart old⟩
    rintro ⟨old,free,off⟩
    exact (remaining.mpr ⟨old,free⟩).imp_left fun yes => ⟨yes,off⟩
  intro pos yes
  exact prev.disjoint pos ((cov.remaining pos).mp yes).1

structure Assets (b : BootConfig) (m : Memory) (y : View) : Prop where
  stored : Reserve.Stored b m (globalAfter y)
  glob : Inventory b m (globalAfter y).g
  loc : Inventory b m (globalAfter y).l
  inside : Split.Interior b m (block y.g 3) 3
  released : Insertion.Released b m (block y.g 3)
  coverage : Coverage y.g (current y.g 3) (block y.g 3) 3

theorem assets (p : Plan b) (h : Prior img b s t root d old y r q)
    (f : Fallback b t w d y q) (hit : granted y.g 3) : Assets b w.mem y := by
  obtain ⟨x,z,guard,ready,post,call⟩ := f.trace
  have room := h.input.ready.room
  have held := h.post.held
  obtain ⟨history,ledger⟩ := held.ledger
  have prev := guard.stored p room held.stored
  have globalInv := held.inventory.copy (fun frame _ => guard.copy p room frame)
  have localInv := held.localInventory.copy (fun frame _ => guard.copy p room frame)
  obtain ⟨inv,_,sub⟩ := Pools.inventory ready post globalInv ledger.globalUnique
  rw [call.mem]
  refine ⟨post.pair ready Local.table (by decide +kernel) prev,inv,?_,post.interior hit,
    post.released hit,Pools.hitCoverage ready hit ledger.globalUnique⟩
  change Inventory b z.mem y.l
  refine localInv.copy ?_
  intro a frame member
  have off : ¬ Covered y.g a.toNat := fun yes => ledger.disjoint _ yes member
  intro j x word hi
  exact post.copy frame (Pools.absent off) (.inr (Pools.absent (fun yes => off (sub _ yes))))
    word hi

theorem Assets.release (p : Plan b) (prev : Assets b v.mem y) (post : Released v u y) :
    Assets b u.mem y := by
  have copy {a} (frame : Slot.Frame b a) : Lists.Copy b v.mem u.mem a := post.copy p frame
  exact ⟨post.stored p prev.stored,prev.glob.copy (fun frame _ => copy frame),
    prev.loc.copy (fun frame _ => copy frame),
    ⟨prev.inside.toBlock,fun frame lo hi => Lists.Copy.cell (copy frame)
      (prev.inside.free frame lo hi)⟩,
    prev.released.keep post.shape (copy prev.inside.frame),prev.coverage⟩

end M0.Runtime.Kspace.Table.Replenish.Locked
