import M0.Runtime.Kspace.Table.Boot.Linear.PackedState

/-! The new table is held at level two. Its packed descriptor has no
children yet, whereas the parent already contains the complete GiB
prefix. Track both descriptors through publication independently. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator Iris
open DirectMap
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 3400000

variable {b : BootConfig} {s u z : State} {a word addr q : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32} {n : BitVec 16}
    {m t : Memory} {k : Nat}

abbrev Child (b : BootConfig) (m : Memory) (addr : PAddr) :=
  ClaimedChild b m addr 3

theorem Child.count [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] (h : Child b m addr) :
    owns (GF := GF) m ⊢ ⌜Word m (Slot.pa b addr 0) 2 0⌝ :=
  Table.Lock.half h.data

abbrev CacheState (img : Image) (b : BootConfig) (m : Memory) (r : FreeRAM) (a word : PAddr) :=
  Stock img b m (result b r a).cache.pending.tail.reverse ((result b r a).cache.count-4096) word a

structure Inventory (img : Image) (b : BootConfig) (m : Memory) (r : FreeRAM) (a word : PAddr)
    (n : BitVec 16 := BitVec.ofNat 16 (count b)) : Prop extends
    Stock img b m (result b r a).cache.pending.tail.reverse ((result b r a).cache.count-4096) word a where
  remaining : (result b r a).cache.pending.tail.length = 6
  debit : ((result b r a).cache.count-4096).toNat + 4096 = (result b r a).cache.count.toNat
  rootCount : Word m (Slot.pa b a 0) 2 256
  parentHeld : Cursor.Lock.Held b m (a+4096) b.limit
  parentCount : Word m (Slot.pa b (a+4096) 0) 2 n
  parentAway : a+4096 ∉ (result b r a).cache.pending.tail.reverse
  child : Child b m (newPage b r a)
  childAway : newPage b r a ∉ (result b r a).cache.pending.tail.reverse
  distinct : newPage b r a ≠ a+4096
  siblings : Siblings b m r a

theorem Inventory.root (h : Inventory img b m r a word n) : Slot.Frame b a :=
  h.slotRef.frame

theorem Inventory.stack (h : Inventory img b m r a word n) (p : Plan b)
    (edit : Writes m t q k) (low : q.toNat + k ≤ initStackPA.toNat + initStackSize) :
    Inventory img b t r a word n := by
  have before := Nat.le_trans low AllocEntry.Success.between.1
  have above {pa} (f : Slot.Frame b pa) := Nat.le_trans low
    (Nat.le_trans Cursor.Dfs.Root.stackBelow (f.afterDataAt p 0 (by decide)))
  exact ⟨h.toStock.stack p edit low,h.remaining,h.debit,
    edit.keep h.rootCount (.inl (above h.root)),h.parentHeld.keep p edit low,
    edit.keep h.parentCount (.inl (above h.parentHeld.frame)),h.parentAway,
    h.child.stack p edit before,h.childAway,h.distinct,
    h.siblings.below p edit (Nat.le_trans low Cursor.Dfs.Root.stackBelow)⟩

theorem Inventory.increment (h : Inventory img b m r a word n) (p : Plan b)
    (edit : Writes m t (Slot.pa b (a+4096) 0) 2)
    (stored : Word t (Slot.pa b (a+4096) 0) 2 (n+1)) : Inventory img b t r a word (n+1) := by
  have diff : a+4096 ≠ a := fun eq =>
    (by decide : (4096 : PAddr) ≠ 0) (BitVec.add_right_eq_self.mp eq)
  have frame := h.parentHeld.frame
  have root := AllocEntry.Success.slotsApart p h.root frame diff
  have child := AllocEntry.Success.slotsApart p h.child.frame frame (Ne.symm h.distinct)
  refine ⟨h.toStock.descriptor p frame h.parentAway edit (Nat.le_refl _) (by omega),
    h.remaining,h.debit,edit.keep h.rootCount ?_,PTE.Count.keepLock p h.parentHeld edit,
    stored,h.parentAway,h.child.keep p edit ?_,h.childAway,h.distinct,
    h.siblings.after (fun diff node => node.descriptor p frame diff edit (Nat.le_refl _) (by omega))⟩
  all_goals unfold apart at root child ⊢; omega

theorem Inventory.published (h : Inventory img b m r a word n) (p : Plan b)
    (edits : ∃ w, Writes m w (physical (entrySP+8)) 8 ∧ Writes w t (Slot.pa b (a+4096) 0) 2)
    (stored : Word t (Slot.pa b (a+4096) 0) 2 (n+1)) : Inventory img b t r a word (n+1) := by
  obtain ⟨_,copy,inc⟩ := edits
  exact (h.stack p copy (by decide +kernel)).increment p inc stored

theorem Siblings.claim (h : Siblings b m r a) (p : Plan b)
    (member : addr ∈ (result b r a).cache.pending)
    (keep : ∀ {c}, Slot.Frame b c → addr ≠ c → AllocEntry.Success.Preserved b c callDepth m t) :
    Siblings b t r a := by
  apply h.pending p member
  intro c frame ne loc width value old lo hi
  exact (keep frame ne).keep old (.inr (.inl ⟨lo,by omega⟩))

theorem Encoded.inventory (h : Encoded img b s u z r a word)
    (p : Plan b) (cov : Descriptor.covered b) (small : Cursor.wide b.limit = false)
    (reached : Reached img b s u r a x word) :
    Inventory img b z.mem r a word ∧ z.regs.get 3 = KA.cpuLocal := by
  obtain ⟨v,ret,packed⟩ := h.trace
  obtain ⟨w,xs,call,eq,len,fresh,served⟩ := ret.pick
  obtain ⟨diff,unique⟩ := reached.distinct small eq
  have tail : (result b r a).cache.pending.tail = xs := by rw [eq]; rfl
  have away : newPage b r a ∉ (result b r a).cache.pending.tail.reverse := by
    rw [tail]; exact unique
  have parentAway : a+4096 ∉ (result b r a).cache.pending.tail.reverse := by
    obtain ⟨_,first⟩ := reached.first
    have absent := ((first.install small).1.localPages p cov small).1
    rw [eq,List.mem_reverse] at absent
    rw [tail,List.mem_reverse]
    exact fun mem => absent (List.mem_cons_of_mem _ mem)
  have child := served.input.frame
  have cache : CacheState img b v.mem r a word :=
    ⟨by rw [tail]; exact served.rest,ret.constants,served.isa cacheRoom.lower call.live.isa,
      served.post.shape.has call.live.guardWord,
      call.live.slotRef.preserved p (served.preserved p call.live.root cacheRoom.lower)⟩
  have stock := cache.pack p child away fresh.1 packed
  have preserve {q : PAddr} (frame : Slot.Frame b q) (neq : newPage b r a ≠ q) :=
    (served.preserved p frame cacheRoom.lower).trans
      (packed.preservedFromRequest p frame child neq callRoom (by decide +kernel))
  have root := preserve call.live.root fresh.1
  have parent := preserve call.live.held.frame diff
  obtain ⟨_,first⟩ := reached.first
  have siblings := ((first.install small).1.siblings p cov small).after call.live.siblings
  have member : newPage b r a ∈ (result b r a).cache.pending := by rw [eq]; exact List.mem_cons_self
  have held : Cursor.Lock.Held b z.mem (a+4096) b.limit := by
    apply call.live.held.transfer p
    intro loc width value old lo hi
    exact parent.keep old (.inr (.inl ⟨lo,by omega⟩))
  exact ⟨⟨stock,by rw [tail,len],served.debit,
    root.keep call.live.parent (.inr (.inl ⟨Nat.le_refl _,by omega⟩)),held,
    parent.keep call.live.child (.inr (.inl ⟨Nat.le_refl _,by omega⟩)),parentAway,
    ClaimedChild.ofPacked p child packed,away,diff,siblings.claim p member preserve⟩,
    (packed.keeps 3 (by decide)).trans ret.gp⟩

end M0.Runtime.Kspace.Table.Boot.Linear
