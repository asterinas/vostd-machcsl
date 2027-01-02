import M0.Runtime.Kspace.Pool.Transfer.Pools.Stack
import M0.Runtime.Kspace.Pool.LocalInsert.Caller

/-! The first pending descriptor was just released by alloc_chunk.
Later ones were strictly interior to that block, so they are free
and different from the node being spliced into the local list. -/
namespace M0.Runtime.Kspace.Pool.Transfer.Pools
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model)
open Buddy (chunkBytes)

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

variable {b : BootConfig} {g m l : Model} {s t : State} {before : Memory} {x : View}
    {k n : Nat} {a sp : PAddr}

theorem Queue.step (q : Queue b s.mem ⟨a,17,n+2⟩)
    (plan : Plan b) (h : LocalInsert.Ready b s Local.primary sp a 17 m l)
    (post : LocalInsert.Post b s t Local.primary sp a 17 m l) :
    Queue b t.mem ⟨a + Buddy.size 17,17,n+1⟩ := by
  let y := a + Buddy.size 17
  let p : Pending := ⟨a,17,n+2⟩
  have size : 0 < chunkBytes 17 := Split.pos _
  have stop : p.stop = a.toNat + (n+2) * chunkBytes 17 := rfl
  rw [Nat.succ_mul,Nat.succ_mul] at stop
  have top : p.stop ≤ b.limit.toNat := q.endAt
  obtain ⟨addr,bound⟩ := Pending.advance (a := a) (n := n) (Nat.lt_of_le_of_lt top b.limit.isLt)
  change y.toNat = a.toNat + chunkBytes 17 at addr
  change (Pending.mk y 17 (n+1)).stop = p.stop at bound
  have align : y.toNat % chunkBytes 17 = 0 := by
    rw [addr,Nat.add_mod_right]; exact q.align
  have frame : Slot.Frame b y := by
    have lo := q.frame.lower
    refine ⟨?_,?_,Nat.mod_eq_zero_of_dvd
      (Nat.dvd_trans (Nat.dvd_mul_left 4096 (2^17)) (Nat.dvd_of_mod_eq_zero align))⟩
    · exact BitVec.le_trans lo (by rw [BitVec.le_def]; change a.toNat ≤ y.toNat; omega)
    rw [BitVec.lt_def]; omega
  have old : Slot.Cell b s.mem y := q.rest frame (by change a.toNat < _; omega)
    (by change _ < p.stop; omega)
  have diff : a ≠ y := fun eq => Nat.ne_of_lt (show a.toNat < y.toNat by omega)
    (congrArg BitVec.toNat eq)
  refine ⟨Nat.succ_pos _,fun _ => rfl,frame,align,bound.symm ▸ top,
    .ofCell (post.cell plan h frame diff old),?_⟩
  intro u f lo hi
  change y.toNat < _ at lo
  rw [bound] at hi
  have lt : a.toNat < u.toNat := by omega
  exact post.cell plan h f (fun eq => Nat.ne_of_lt lt (congrArg BitVec.toNat eq))
    (q.rest f lt hi)

theorem Queue.credit (q : Queue b s.mem ⟨a,k,n+1⟩)
    (plan : Plan b) (h : LocalInsert.Ready b s Local.primary sp a k x.g x.l)
    (post : LocalInsert.Post b s t Local.primary sp a k x.g x.l)
    (pending : x.pending = some ⟨a,k,n+1⟩)
    {p} (still : (credit x a k).pending = some p) :
    Queue b t.mem p := by
  cases n with
  | zero => simp [Pools.credit,pending] at still
  | succ n =>
    have size : k = 17 := q.long (by simp)
    subst k
    simp only [Pools.credit,pending,Option.some.injEq] at still
    subst p
    exact q.step plan h post

theorem Live.insert (old : Live b g before x s.mem) (plan : Plan b)
    (h : LocalInsert.Ready b s Local.primary sp a k x.g x.l)
    (post : LocalInsert.Post b s t Local.primary sp a k x.g x.l)
    (pending : x.pending = some ⟨a,k,n+1⟩)
    (fits : (Insertion.first sp).toNat + 104 ≤ initStackPA.toNat + initStackSize) :
    Live b g before (credit x a k) t.mem := by
  have queue := old.pending pending
  have origin : Success.Covered g a.toNat ∧ ¬Success.Covered x.g a.toNat :=
    old.partition.reserved pending
  refine ⟨post.stored,post.pub,
    ⟨post.shared plan h old.dispatch.destructor,post.shared plan h old.dispatch.callback⟩,
    ?_,?_,old.unique,fun still => queue.credit plan h post pending still,
    old.partition.credit pending queue.long (Nat.lt_of_le_of_lt queue.endAt b.limit.isLt),?_,?_⟩
  · change Success.Inventory b t.mem x.g
    apply old.inventory.move
    intro z frame covered cell
    exact post.cell plan h frame (fun eq => origin.2 (eq ▸ covered)) cell
  · intro i small y mem
    have inflight : InFlight x a.toNat := by
      rw [InFlight,pending]
      exact ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.succ_pos _) (Split.pos _))⟩
    rcases (Partition.local_mem x.l a k ⟨y,i⟩).mp mem with matchHead | prior
    · obtain ⟨eq,ord⟩ := Lists.Block.mk.inj matchHead
      subst y i
      have gap : a.toNat + chunkBytes k ≤ (Pending.mk a k (n+1)).stop := by
        simp only [Pending.stop,Nat.succ_mul]
        omega
      refine ⟨⟨queue.frame,queue.align,Nat.le_trans gap queue.endAt⟩,?_⟩
      intro z frame lo hi
      exact post.cell plan h frame (fun eq => Nat.ne_of_lt lo (congrArg BitVec.toNat eq))
        (queue.rest frame lo (Nat.lt_of_lt_of_le hi gap))
    have held := old.localInventory i small y prior
    refine ⟨held.toBlock,?_⟩
    intro z frame lo hi
    have diff : a ≠ z := by
      intro eq
      subst z
      exact (old.partition.removed _ inflight).2 ⟨⟨y,i⟩,prior,Nat.le_of_lt lo,hi⟩
    exact post.cell plan h frame diff (held.free frame lo hi)
  · intro q len v word ok
    exact post.shared plan h (old.keep word ok) ok.2.2.2.2 (Nat.le_trans fits ok.1) ok.2.2.2.1 ok.2.1
  intro y frame outside j v word hj
  have diff : a ≠ y := fun eq => outside (eq ▸ origin.1)
  exact post.effect.descriptor plan h frame diff (fun hit => outside (old.localFrom k h.small y hit))
    (old.copy frame outside word hj) hj

end M0.Runtime.Kspace.Pool.Transfer.Pools
