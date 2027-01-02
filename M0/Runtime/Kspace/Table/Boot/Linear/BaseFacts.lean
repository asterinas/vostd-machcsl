import M0.Runtime.Kspace.Table.Boot.Linear.AfterSecond
import M0.Runtime.Kspace.Table.Boot.Linear.PackedState
import M0.Runtime.Kspace.Table.Boot.Linear.LeafCall

/-! The second callback cannot consume or overwrite any of the five
remaining cache slots. Its child starts at level one with a zero
occupancy, and the original leaf request survives both callbacks. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 3200000

variable {b : BootConfig} {s u t z w j y : State} {a word : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32}

def afterSecondCount (b : BootConfig) (r : FreeRAM) (a : PAddr) := afterFirst b r a - 4096

structure NestedInventory (img : Image) (b : BootConfig) (m : Memory) (r : FreeRAM)
    (a word : PAddr) : Prop where
  child : ClaimedChild b m (nestedPage b r a) 2
  stock : Stock img b m (result b r a).cache.pending.tail.tail.reverse (afterSecondCount b r a) word a
  remaining : (result b r a).cache.pending.tail.tail.length = 5
  debit : (afterSecondCount b r a).toNat + 8192 = (result b r a).cache.count.toNat

theorem Reached.usable (entry : Reached img b s u r a x word)
    (small : Cursor.wide b.limit = false) : Cached.Usable b a (result b r a).cache := by
  obtain ⟨_,first⟩ := entry.first
  obtain ⟨_,⟨_,_,_,closed,_⟩,_⟩ := (first.install small).1.edits small
  exact closed.usable

/-- Both paths through the second allocation consume the same cache
slot. Only the pre-existing middle-table count differs. -/
theorem SecondTrace.nested {v q : State} {n : BitVec 16} (hit : SecondTrace img b w v r a)
    (p : Plan b) (entry : Reached img b s u r a x word) (small : Cursor.wide b.limit = false)
    (prior : CacheState img b (secondCall img w (newPage b r a)).mem r a word)
    (old : (afterFirst b r a).toNat + 4096 = (result b r a).cache.count.toNat)
    (parent : Slot.Frame b (newPage b r a))
    (packed : AllocEntry.Success.Packed b v y (nestedPage b r a) callDepth 2)
    (store : AllocEntry.Install.PostAt b y q (newPage b r a) entrySP secondRef
      (nestedPointer b r a) n) (back : Back q j (nestedPage b r a)) :
    NestedInventory img b j.mem r a word := by
  obtain ⟨xs,eq,len,_,diff,served⟩ := hit.pick
  have away : newPage b r a ∉ xs.reverse ∧ nestedPage b r a ∉ xs.reverse := by
    have sep := (entry.usable small).disjoint
    obtain ⟨first,ys,head,_⟩ := entry.pending small
    rw [head] at eq sep
    change ys = _ at eq
    rw [eq] at sep
    obtain ⟨one,tail⟩ := List.pairwise_cons.mp sep
    have two := (List.pairwise_cons.mp tail).1
    constructor
    · rw [newPage,head]
      intro bad
      have gap := one first (List.mem_cons_of_mem _ (List.mem_reverse.mp bad))
      unfold apart at gap
      omega
    intro bad
    have gap := two _ (List.mem_reverse.mp bad)
    unfold apart at gap
    omega
  obtain ⟨fresh,bank⟩ := cacheContents p cacheRoom.lower served packed store
    prior.constants prior.isa prior.guardWord prior.slotRef parent diff away.1 away.2 (by decide +kernel)
  rw [back.mem]
  refine ⟨fresh,by rw [eq]; exact bank,by rw [eq]; exact len,?_⟩
  have debit := served.debit
  unfold afterSecondCount
  omega

theorem Reattached.nested (attached : Reattached img b w j r a word)
    (p : Plan b) (entry : Reached img b s u r a x word) (small : Cursor.wide b.limit = false) :
    NestedInventory img b j.mem r a word := by
  obtain ⟨_,_,_,hit,packed,store,_,back⟩ := attached.trace
  exact hit.trace.nested p entry small hit.before.toStock hit.before.debit
    hit.before.child.frame packed store back

theorem Reattached.facts (attached : Reattached img b w j r a word) (p : Plan b)
    (_cov : Descriptor.covered b) (h : Attached img b s u t r a word)
    (entry : Reached img b s u r a x word) (small : Cursor.wide b.limit = false)
    (rest : b.limit.toNat % 2^30 ≠ 0) (base : tailPage b = .base)
    (post : Resume.Post t z (Stack.addr cursorDepth + 48) (Slot.va (newPage b r a) 0) .third)
    (deep : Deeper b z w (newPage b r a)) :
    DirectMap.Enter.RequestFor j.mem cursorDepth .base (offset (count b)) ∧
    Slot.Frame b (nestedPage b r a) ∧
    Report.Word j.mem (Slot.pa b (nestedPage b r a) 0) 4 0x01000000 ∧
    PTE.Encode.ISA j.mem word b.harts := by
  have req := requestAfterResume post (h.request p entry small rest).1
  rw [base] at req
  have stock := attached.nested p entry small
  exact ⟨⟨attached.read deep req.present,attached.read deep req.level,
    attached.read deep req.flags,attached.read deep req.kind,attached.read deep req.address⟩,
    stock.child.frame,stock.child.data,stock.stock.isa⟩

end M0.Runtime.Kspace.Table.Boot.Linear
