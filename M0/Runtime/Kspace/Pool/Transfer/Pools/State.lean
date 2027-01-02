import M0.Runtime.Kspace.Pool.Transfer.Pools.Credit
import M0.Runtime.Kspace.Pool.Transfer.Pools.Code
import M0.Runtime.Kspace.Pool.Transfer.Global.Pair
import M0.Runtime.Kspace.Pool.Success.Retained

/-! The two pools share their source of list IDs. Track both the
global and local inventories and the contiguous suffix of a large
block waiting to be inserted into the local pool. -/
namespace M0.Runtime.Kspace.Pool.Transfer.Pools
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open FrameAllocator.Lists (Model)
open Report (Word)

abbrev Shared (q : PAddr) (n : Nat) :=
  initStackPA.toNat + initStackSize ≤ q.toNat ∧ apart ListId.counter 8 q n ∧
  apart buddyListsPA buddyListBytes q n ∧ q.toNat + n ≤ Input.Tail.apPA.toNat ∧
  apart (physical Local.primary) (Insertion.bytes 18) q n

structure Queue (b : BootConfig) (mem : Memory) (p : Pending) : Prop where
  count : 0 < p.count
  long : 1 < p.count → p.order = 17
  frame : Slot.Frame b p.addr
  align : p.addr.toNat % Buddy.chunkBytes p.order = 0
  endAt : p.stop ≤ b.limit.toNat
  head : Insertion.Released b mem p.addr
  rest : ∀ {a}, Slot.Frame b a → p.addr.toNat < a.toNat → a.toNat < p.stop → Slot.Cell b mem a

structure Live (b : BootConfig) (g : Model) (before : Memory) (x : View) (mem : Memory) : Prop where
  stored : Local.Stored b mem Local.primary x.g x.l
  pub : Track.Published (Track.region b) mem
  dispatch : Finish.Dispatch mem
  inventory : Success.Inventory b mem x.g
  localInventory : Success.Inventory b mem x.l
  unique : Success.Exclusive x.g
  pending : ∀ {p}, x.pending = some p → Queue b mem p
  partition : Partition g x
  keep : ∀ {q n v}, Word before q n v → Shared q n → Word mem q n v
  copy : ∀ {a}, Slot.Frame b a → ¬Success.Covered g a.toNat → Lists.Copy b before mem a

theorem Live.globalFrom {b g before x mem} (h : Live b g before x mem) (pos : Nat)
    (old : Success.Covered x.g pos) : Success.Covered g pos :=
  (h.partition.cover pos).mpr (.inl old)

theorem Live.localFrom {b g before x mem} (h : Live b g before x mem) (i : Nat)
    (_ : i < 18) (a : PAddr) (old : a ∈ x.l.heads i) : Success.Covered g a.toNat :=
  (h.partition.cover _).mpr (.inr (.inl ⟨⟨a,i⟩,old,Nat.le_refl _,Lists.Block.lt ⟨a,i⟩⟩))

structure Ready (b : BootConfig) (g : Model) (s : State) (d k : Nat) : Prop
    extends Args s Buddy.set Local.primary (Stack.addr d) k where
  small : k < 32
  room : Caller.Room 240 d k
  space : Walk.StackSpace s.mem
  stored : Stock.Stored b s.mem g
  empty : Cache.LocalEmpty s.mem
  pub : Track.Published (Track.region b) s.mem
  dispatch : Finish.Dispatch s.mem
  inventory : Success.Inventory b s.mem g
  unique : Success.Exclusive g

structure Post (b : BootConfig) (g : Model) (s t : State) (d : Nat) (y : View) : Prop
    extends Live b g s.mem y t.mem where
  regs : Caller.Restored s.regs t.regs
  effect : Caller.Effect s.mem t.mem d
  complete : y.pending = none
  trace : ∃ k, s.regs.get 12 = ord k ∧ k < 32 ∧ ∀ H : Heap, Caller.Eval (model H) (initial g) k y

/-- At return, every original byte is in exactly one of the two pools.
The global and local uniqueness fields also exclude overlapping blocks
within either pool. -/
theorem Post.coverage {b g s t d y} (h : Post b g s t d y) (pos : Nat) :
    (Success.Covered g pos ↔ Success.Covered y.g pos ∨ Success.Covered y.l pos) ∧
    (Success.Covered y.g pos → ¬Success.Covered y.l pos) := by
  have cover := h.partition.cover pos
  rw [iff_false_intro (InFlight.clear h.complete),or_false] at cover
  exact ⟨cover,h.partition.disjoint pos⟩

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (b : BootConfig) (g : Model) (s : State) (d : Nat) (y : View) :
    Binary.Contract GF where
  entry := Transfer.entry
  exitPC := jumpPc (s.regs.get 1)
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post b g s t d y⌝ ∗ t.own cpu

end M0.Runtime.Kspace.Pool.Transfer.Pools
