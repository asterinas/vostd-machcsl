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
  stock : Stock img b m (result b r a).cache.pending.tail.tail.reverse (afterSecondCount b r a) word
  remaining : (result b r a).cache.pending.tail.tail.length = 5
  debit : (afterSecondCount b r a).toNat + 8192 = (result b r a).cache.count.toNat

theorem Reattached.nested (attached : Reattached img b w j r a word)
    (p : Plan b) (entry : Reached img b s u r a x word) (small : Cursor.wide b.limit = false) :
    NestedInventory img b j.mem r a word := by
  obtain ⟨v,src,_,hit,packed,store,_,back⟩ := attached.trace
  obtain ⟨xs,eq,len,_,diff,served⟩ := hit.pick
  have parentAway : newPage b r a ∉ xs.reverse := by
    have away := hit.before.childAway
    rw [eq,List.mem_reverse] at away
    rw [List.mem_reverse]
    exact fun mem => away (List.mem_cons_of_mem _ mem)
  have childAway : nestedPage b r a ∉ xs.reverse := by
    obtain ⟨_,⟨⟨_,first⟩,_⟩,_⟩ := entry.trace
    obtain ⟨_,⟨_,_,_,closed,_⟩,_⟩ := (first.install small).1.edits small
    have usable : Cached.Usable b a (result b r a).cache := closed.usable
    have sep := usable.disjoint
    obtain ⟨_,ys,prior,_⟩ := entry.pending small
    rw [prior] at eq sep
    change ys = _ at eq
    rw [eq] at sep
    intro bad
    have gap := (List.pairwise_cons.mp (List.pairwise_cons.mp sep).2).1 _
      (List.mem_reverse.mp bad)
    unfold apart at gap
    omega
  have child := served.input.frame
  have parent := hit.before.child.frame
  have initial : Stock img b v.mem xs.reverse (afterSecondCount b r a) word :=
    ⟨served.rest,served.ro cacheRoom.lower hit.before.constants,
      served.isa cacheRoom.lower hit.before.isa⟩
  have bank := initial.pack p child childAway packed
  have fresh := ClaimedChild.ofPacked p child packed
  obtain ⟨_,copy,inc⟩ := store.writes
  have nextStock := (bank.stack p copy (by decide +kernel)).descriptor p parent parentAway
    inc (Nat.le_refl _) (by omega)
  have disjoint := AllocEntry.Success.slotsApart p child parent (Ne.symm diff)
  rw [back.mem]
  refine ⟨(fresh.stack p copy (by decide +kernel)).keep p inc ?_,
    by rw [eq]; exact nextStock,by rw [eq]; exact len,?_⟩
  · unfold apart at disjoint ⊢
    omega
  have debit := served.debit
  have old := hit.before.debit
  change (afterFirst b r a).toNat + 4096 = _ at old
  unfold afterSecondCount
  omega

theorem Reattached.facts (attached : Reattached img b w j r a word) (p : Plan b)
    (_cov : Descriptor.covered b) (h : Attached img b s u t r a word)
    (entry : Reached img b s u r a x word) (small : Cursor.wide b.limit = false)
    (rest : b.limit.toNat % 2^30 ≠ 0) (base : tailPage b = .base)
    (post : Resume.Post t z (Stack.addr cursorDepth + 48) (Slot.va (newPage b r a) 0) .third)
    (deep : Deeper b z w (newPage b r a)) :
    DirectMap.Enter.RequestFor j.mem cursorDepth .base (offset (count b)) ∧
    Slot.Frame b (nestedPage b r a) ∧
    Report.Word j.mem (Slot.pa b (nestedPage b r a) 0) 4 0x01000000 ∧
    PTE.Encode.ISA j.mem word := by
  have req := requestAfterResume post (h.request p entry small rest).1
  rw [base] at req
  have stock := attached.nested p entry small
  exact ⟨⟨attached.read deep req.present,attached.read deep req.level,
    attached.read deep req.flags,attached.read deep req.kind,attached.read deep req.address⟩,
    stock.child.frame,stock.child.data,stock.stock.isa⟩

end M0.Runtime.Kspace.Table.Boot.Linear
