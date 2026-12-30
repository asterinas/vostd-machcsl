import M0.Runtime.Kspace.Pool.LocalTake.Account
import M0.Runtime.Kspace.Refill.FreeLists

/-! The first global refill initialized both pools. The next local
allocation needs exactly the table-level part of its ledger. -/
namespace M0.Runtime.Kspace.Pool.LocalTake
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open Transfer.Pools (View)
open Success (Inventory)

variable {b : BootConfig} {s t : State} {r : RegMap} {d req k : Nat}
    {a base : PAddr} {xs : List PAddr} {y : View} {history : Refill.History}

theorem Account.boot (h : Refill.Ledger b y history) : Account y.g y.l :=
  ⟨h.globalExact,h.localExact,h.globalUnique,h.localUnique,h.disjoint⟩

theorem Post.accounted (post : Post b s t r d req k a base y.g y.l)
    (h : Ready b s r d req k a xs base y.g y.l) (old : Refill.Ledger b y history)
    (glob : Inventory b s.mem y.g) (loc : Inventory b s.mem y.l) :
    Updated b t.mem y.g y.l req k a :=
  post.update h (.boot old) glob loc


/-- Both released pools have the same ID counter and no transfer is
pending. The physical state update is in Post.stored. -/
def after (y : View) (req k : Nat) (a : PAddr) : View :=
  ⟨globalAfter y.g y.l req k a,result y.l req k a,none⟩

theorem Change.ledger (c : Change y.g y.l req k a) (h : Refill.Ledger b y history) :
    Refill.Ledger b (after y req k a) (history.take a req) := by
  refine ⟨c.account.globalExact,c.account.localExact,?_,c.account.globalUnique,
    c.account.localUnique,?_,c.account.disjoint⟩
  · change y.g.amount.toNat + (result y.l req k a).amount.toNat +
      (history.bytes + Buddy.chunkBytes req) = _
    have old := h.bytes
    have cost := c.bytes
    omega
  intro pos
  exact (c.remaining pos).trans (by
    rw [h.remaining pos]
    simp only [Refill.History.take,not_or,and_assoc])

theorem Change.debit {old : PAddr} (c : Change y.g y.l 3 k a)
    (exactSize : old.toNat = y.g.amount.toNat + y.l.amount.toNat) :
    32768 ≤ old.toNat ∧
    (old - 4096).toNat = (after y 3 k a).g.amount.toNat +
      (after y 3 k a).l.amount.toNat + 7*4096 := by
  have cost : (result y.l 3 k a).amount.toNat + 32768 = y.l.amount.toNat := c.bytes
  have le : (4096 : PAddr) ≤ old := by change 4096 ≤ old.toNat; omega
  rw [BitVec.toNat_sub_of_le le]
  change _ ∧ old.toNat - 4096 = y.g.amount.toNat + (result y.l 3 k a).amount.toNat + 7*4096
  omega

end M0.Runtime.Kspace.Pool.LocalTake
