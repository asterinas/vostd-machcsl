import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Allocate.Transfer
import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Waiting.Seed

/-! Both exits preserve the caller and leave a nonempty, usable
cache. The consumed prefix length depends on the actual level test. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap.Allocate
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear
open Cursor.Child (arg refPtr)
open Report (Word)

set_option maxHeartbeats 3200000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u v w y z c : State} {a fresh word old limit source lo hi : PAddr}
    {img : Image} {x : BitVec 32} {i d : Nat} {xs : List PAddr}

open Linear.Fill
variable {r : FreeRAM} {second active : PAddr}

abbrev First (img : Image) (b : BootConfig) (t z : State) (r : FreeRAM) (a word : PAddr) :=
  Survey img b a t z (t.regs.get 9) (child b r a) ((reserve b r a).count-4096) word 2 (descriptorLevel b)
    cursorDepth DirectMap.Next.location (descriptorStart b) (descriptorEnd b)
    (pendingTail b r a) (deeper b)

abbrev Last (img : Image) (b : BootConfig) (t z : State) (r : FreeRAM) (a word : PAddr) :=
  Survey img b a t z (child b r a) (grandchild b r a) ((reserve b r a).count-4096-4096) word 1 (descriptorLevel b)
    cursorDepth DirectMap.Next.location (descriptorStart b) (descriptorEnd b)
    (reserve b r a).pending.tail.tail.reverse false

theorem level (small : Cursor.wide b.limit = false) :
    Cursor.Lock.byteLevel b.limit = 3 := by
  rw [Cursor.Lock.byteLevel,Cursor.level,small]
  rfl

theorem interval (h : Probed img b s t r a x word) (p : Plan b)
    (small : Cursor.wide b.limit = false) :
    Interval t (descriptorLevel b) (descriptorStart b) (descriptorEnd b) := by
  obtain ⟨q,prior,out⟩ := h.trace
  obtain ⟨_,_,_,_,lo,hi,order,_⟩ := prior.fields
  refine ⟨(out.kept 19 (by decide)).trans lo,(out.kept 24 (by decide)).trans hi,
    (out.kept 21 (by decide)).trans order,?_,
    (out.kept 26 (by decide)).trans (start p small prior).ready.base⟩
  rw [descriptorOrder p small]
  split
  · exact .inr (.inr rfl)
  split
  · exact .inr (.inl rfl)
  exact .inl rfl

theorem usable (h : Probed img b s t r a x word) (small : Cursor.wide b.limit = false) :
    Cached.Usable b a (inventory b r a) := by
  obtain ⟨_,prior,_⟩ := h.trace
  exact (prior.usable small).spend _

theorem Allocated.pairAt (h : Allocated img b t v r a word) :
    ∃ xs, Pair b r a (t.regs.get 9) (child b r a) (grandchild b r a) xs := by
  obtain ⟨second,xs,pair⟩ := h.pair
  refine ⟨xs,?_⟩
  rw [grandchild,pair.order]
  exact pair

theorem afterOne (pair : Pair b r a active (child b r a) second xs)
    (stop : deeper b = false) :
    (inventory b r a).pending.reverse = pendingTail b r a ∧
    (inventory b r a).count = (reserve b r a).count - 4096 ∧
    resultPool b r a = rest b r a := by
  have slots := pair.order
  have base := reservePool b r a
  rw [resultPool,inventory,stop,rest,pendingTail,← base]
  generalize first : child b r a = f at *
  generalize bank : reserve b r a = inv at *
  obtain ⟨pool,pending,used,count⟩ := inv
  change pending = _ at slots
  subst pending
  exact ⟨rfl,rfl,rfl⟩

theorem afterTwo (pair : Pair b r a active (child b r a) (grandchild b r a) xs)
    (go : deeper b = true) :
    (inventory b r a).pending.reverse = (reserve b r a).pending.tail.tail.reverse ∧
    (inventory b r a).count = (reserve b r a).count - 4096 - 4096 ∧
    resultPool b r a = (rest b r a).takeRange (grandchild b r a) 4096 := by
  have slots := pair.order
  have base := reservePool b r a
  rw [resultPool,inventory,go,rest,← base]
  generalize first : child b r a = f at *
  generalize last : grandchild b r a = g at *
  generalize bank : reserve b r a = inv at *
  obtain ⟨pool,pending,used,count⟩ := inv
  change pending = _ at slots
  subst pending
  exact ⟨rfl,rfl,rfl⟩

theorem Preserved.advance {inv : Cached.Inventory}
    (h : Preserved b s.mem t.mem active fresh cursorDepth)
    (pre : Waiting b s.mem a active inv) (eq : inv.pending = fresh :: xs) :
    Waiting b t.mem a fresh (Cached.spend inv 1) :=
  pre.spend (h.upper pre.root (by decide +kernel) (by decide +kernel)) eq h.idle

theorem twice (inv : Cached.Inventory) :
    Cached.spend inv 2 = Cached.spend (Cached.spend inv 1) 1 := by
  rcases inv with ⟨_,_ | ⟨_,_⟩,_,_⟩ <;> rfl

theorem stopped (h : Probed img b s t r a x word)
    (p : Plan b) (cov : Descriptor.covered b) (small : Cursor.wide b.limit = false)
    (pair : Pair b r a (t.regs.get 9) (child b r a) second xs)
    (first : First img b t z r a word) (stop : deeper b = false) :
    Locked img b t z r a word := by
  obtain ⟨order,balance,_⟩ := afterOne pair stop
  refine ⟨first.stack,first.gp,first.interval.start,?_,?_,?_,?_,first.space,first.locals,
    fun prior => first.saved prior,?_,usable h small,?_,?_⟩
  · rw [guardPage,stop]; exact first.descriptor
  · rw [guardPage,choice,stop]; exact first.held
  · rw [guardPage,stop]; exact first.count
  · rw [guardPage,stop]; exact pair.one.2.1
  · rw [order,balance]; exact first.stock
  · rw [guardPage,stop,order,pendingTail,pair.order]
    exact pair.firstSpent
  rw [inventory,guardPage,stop]
  exact first.keep.advance (h.waiting p cov small) pair.order

theorem descended (h : Probed img b s t r a x word)
    (p : Plan b) (cov : Descriptor.covered b) (small : Cursor.wide b.limit = false)
    (pair : Pair b r a (t.regs.get 9) (child b r a) (grandchild b r a) xs)
    (first : First img b t v r a word) (last : Last img b v z r a word)
    (go : deeper b = true) : Locked img b t z r a word := by
  obtain ⟨order,balance,_⟩ := afterTwo pair go
  refine ⟨last.stack,last.gp.trans first.gp,last.interval.start,?_,?_,?_,?_,last.space,last.locals,
    fun prior => last.saved (first.saved prior),?_,usable h small,?_,?_⟩
  · rw [guardPage,go]; exact last.descriptor
  · rw [guardPage,choice,go]; exact last.held
  · rw [guardPage,go]; exact last.count
  · rw [guardPage,go]; exact pair.two.2.1
  · rw [order,balance]; exact last.stock
  · rw [guardPage,go,order,pair.order]
    exact pair.secondSpent
  simp only [inventory,guardPage,go,ite_true,twice]
  refine last.keep.advance (first.keep.advance (h.waiting p cov small) pair.order) (xs := xs) ?_
  rw [Cached.spend_pending,pair.order]
  rfl

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Allocate
