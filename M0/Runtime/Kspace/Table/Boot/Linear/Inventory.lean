import M0.Runtime.Kspace.Table.Boot.Linear.Claim
import M0.Runtime.Kspace.Table.DirectMap.PTE.Count.Client

/-! The new table is held at level two. Its packed descriptor has no
children yet, whereas the parent already contains the complete GiB
prefix. Track both descriptors through publication independently. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator Iris
open DirectMap
open Report (Word)
open AllocEntry.Success (Packed)

set_option maxRecDepth 65536
set_option maxHeartbeats 3400000

variable {b : BootConfig} {s u v z : State} {a word addr q : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32} {n : BitVec 16}
    {m t : Memory} {k : Nat}

structure Child (b : BootConfig) (m : Memory) (addr : PAddr) : Prop where
  frame : Slot.Frame b addr
  data : Word m (Slot.pa b addr 0) 4 0x02000000
  locked : ∃ y : BitVec 32, y &&& 255 = 0 ∧ Word m (Table.Claim.flag b addr) 4 (y ^^^ 1)
  refs : Word m (Slot.pa b addr 5) 8 1
  method : Word m (Slot.pa b addr 6) 8 Table.Claim.method
  unlinked : Word m (Slot.pa b addr 7) 8 0

theorem Child.count [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] (h : Child b m addr) :
    owns (GF := GF) m ⊢ ⌜Word m (Slot.pa b addr 0) 2 0⌝ :=
  Table.Lock.half h.data

theorem Child.keep (h : Child b m addr) (p : Plan b) (edit : Writes m t q k)
    (away : apart q k (Slot.pa b addr 0) 64) : Child b t addr := by
  have sep {loc : PAddr} {j : Nat} (low : (Slot.pa b addr 0).toNat ≤ loc.toNat)
      (high : loc.toNat + j ≤ (Slot.pa b addr 0).toNat + 64) : apart q k loc j := by
    unfold apart at away ⊢
    omega
  obtain ⟨y,free,held⟩ := h.locked
  have flag := Table.Claim.flagPos p h.frame
  have fifth := Table.Claim.position p h.frame 5
  have sixth := Table.Claim.position p h.frame 6
  have seventh := Table.Claim.position p h.frame 7
  exact ⟨h.frame,edit.keep h.data (sep (Nat.le_refl _) (by omega)),
    ⟨y,free,edit.keep held (sep (by omega) (by omega))⟩,
    edit.keep h.refs (sep (by omega) (by omega)),edit.keep h.method (sep (by omega) (by omega)),
    edit.keep h.unlinked (sep (by omega) (by omega))⟩

theorem Child.stack (h : Child b m addr) (p : Plan b) (edit : Writes m t q k)
    (low : q.toNat + k ≤ initRoPA.toNat) : Child b t addr :=
  h.keep p edit (.inl (Nat.le_trans low (Nat.le_trans (by decide +kernel)
    (h.frame.afterDataAt p 0 (by decide)))))

private theorem childOfPacked (p : Plan b) (frame : Slot.Frame b addr)
    (packed : Packed b v z addr callDepth 3) : Child b z.mem addr := by
  obtain ⟨w,fresh,enc⟩ := packed.trace
  obtain ⟨_,y,claim,lock,free⟩ := fresh.trace
  have flag := Table.Claim.flagPos p frame
  have fifth := Table.Claim.position p frame 5
  have sixth := Table.Claim.position p frame 6
  have seventh := Table.Claim.position p frame 7
  have held : Child b w.mem addr :=
    ⟨frame,lock.writes.keep claim.data (.inr (by omega)),⟨y,free,lock.held⟩,
      lock.writes.keep claim.count (.inl (by omega)),lock.writes.keep claim.table (.inl (by omega)),
      lock.writes.keep claim.unlinked (.inl (by omega))⟩
  obtain ⟨_,args,save⟩ := enc.writes
  exact (held.stack p args (by decide +kernel)).stack p save (by decide +kernel)

structure CacheState (img : Image) (b : BootConfig) (m : Memory) (r : FreeRAM)
    (a word : PAddr) : Prop where
  pages : Pages b m (result b r a).cache.pending.tail.reverse ((result b r a).cache.count-4096)
  constants : ReadOnly img m
  isa : PTE.Encode.ISA m word

theorem CacheState.stack (h : CacheState img b m r a word) (p : Plan b) (edit : Writes m t q k)
    (low : q.toNat + k ≤ initRoPA.toNat) : CacheState img b t r a word :=
  ⟨h.pages.stack p edit low,fun {_ _} inside => constantsAfter h.constants edit (.inl low) inside,
    h.isa.stack edit low⟩

theorem CacheState.descriptor (h : CacheState img b m r a word) (p : Plan b)
    (frame : Slot.Frame b addr) (away : addr ∉ (result b r a).cache.pending.tail.reverse)
    (edit : Writes m t q k) (lo : (Slot.pa b addr 0).toNat ≤ q.toNat)
    (hi : q.toNat + k ≤ (Slot.pa b addr 0).toNat + 64) : CacheState img b t r a word := by
  have high := Nat.le_trans (frame.afterDataAt p 0 (by decide)) lo
  exact ⟨h.pages.descriptor p frame away edit lo hi,
    fun {_ _} inside => constantsAfter h.constants edit (.inr (Nat.le_trans (by decide +kernel) high)) inside,
    edit.keep h.isa.armed (.inr (Nat.le_trans (by decide +kernel) high)),
    edit.keep h.isa.mask (.inr (Nat.le_trans (by decide +kernel) high))⟩

structure Inventory (img : Image) (b : BootConfig) (m : Memory) (r : FreeRAM) (a word : PAddr)
    (n : BitVec 16 := BitVec.ofNat 16 (count b)) : Prop extends CacheState img b m r a word where
  remaining : (result b r a).cache.pending.tail.length = 6
  debit : ((result b r a).cache.count-4096).toNat + 4096 = (result b r a).cache.count.toNat
  root : Slot.Frame b a
  rootCount : Word m (Slot.pa b a 0) 2 256
  parentHeld : Cursor.Lock.Held b m (a+4096) b.limit
  parentCount : Word m (Slot.pa b (a+4096) 0) 2 n
  parentAway : a+4096 ∉ (result b r a).cache.pending.tail.reverse
  child : Child b m (newPage b r a)
  childAway : newPage b r a ∉ (result b r a).cache.pending.tail.reverse
  distinct : newPage b r a ≠ a+4096

theorem Inventory.stack (h : Inventory img b m r a word n) (p : Plan b)
    (edit : Writes m t q k) (low : q.toNat + k ≤ initStackPA.toNat + initStackSize) :
    Inventory img b t r a word n := by
  have before := Nat.le_trans low AllocEntry.Success.between.1
  have above {pa} (f : Slot.Frame b pa) := Nat.le_trans low
    (Nat.le_trans Cursor.Dfs.Root.stackBelow (f.afterDataAt p 0 (by decide)))
  exact ⟨h.toCacheState.stack p edit before,h.remaining,h.debit,h.root,
    edit.keep h.rootCount (.inl (above h.root)),h.parentHeld.keep p edit low,
    edit.keep h.parentCount (.inl (above h.parentHeld.frame)),h.parentAway,
    h.child.stack p edit before,h.childAway,h.distinct⟩

theorem Inventory.increment (h : Inventory img b m r a word n) (p : Plan b)
    (edit : Writes m t (Slot.pa b (a+4096) 0) 2)
    (stored : Word t (Slot.pa b (a+4096) 0) 2 (n+1)) : Inventory img b t r a word (n+1) := by
  have diff : a+4096 ≠ a := fun eq =>
    (by decide : (4096 : PAddr) ≠ 0) (BitVec.add_right_eq_self.mp eq)
  have frame := h.parentHeld.frame
  have root := AllocEntry.Success.slotsApart p h.root frame diff
  have child := AllocEntry.Success.slotsApart p h.child.frame frame (Ne.symm h.distinct)
  refine ⟨h.toCacheState.descriptor p frame h.parentAway edit (Nat.le_refl _) (by omega),
    h.remaining,h.debit,h.root,edit.keep h.rootCount ?_,PTE.Count.keepLock p h.parentHeld edit,
    stored,h.parentAway,h.child.keep p edit ?_,h.childAway,h.distinct⟩
  all_goals unfold apart at root child ⊢; omega

theorem Inventory.published (h : Inventory img b m r a word n) (p : Plan b)
    (edits : ∃ w, Writes m w (physical (entrySP+8)) 8 ∧ Writes w t (Slot.pa b (a+4096) 0) 2)
    (stored : Word t (Slot.pa b (a+4096) 0) 2 (n+1)) : Inventory img b t r a word (n+1) := by
  obtain ⟨_,copy,inc⟩ := edits
  exact (h.stack p copy (by decide +kernel)).increment p inc stored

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
    obtain ⟨_,⟨⟨_,first⟩,_⟩,_⟩ := reached.trace
    have absent := ((first.install small).1.localPages p cov small).1
    rw [eq,List.mem_reverse] at absent
    rw [tail,List.mem_reverse]
    exact fun mem => absent (List.mem_cons_of_mem _ mem)
  have child := served.input.frame
  have cache : CacheState img b v.mem r a word :=
    ⟨by rw [tail]; exact served.rest,ret.constants,served.isa cacheRoom.lower call.live.isa⟩
  have stock : CacheState img b z.mem r a word := by
    obtain ⟨_,step,encoded⟩ := packed.trace
    obtain ⟨_,_,claim,lock,_⟩ := step.trace
    obtain ⟨_,one,two⟩ := claim.writes
    obtain ⟨_,four,five⟩ := encoded.writes
    exact AllocEntry.Success.preserveClaim (P := fun mem => CacheState img b mem r a word)
      p callRoom (by decide +kernel) child one two lock.writes four five cache
      (fun old edit low => old.stack p edit low)
      (fun old edit lo hi => old.descriptor p child away edit lo hi)
  have preserve {q : PAddr} (frame : Slot.Frame b q) (neq : newPage b r a ≠ q) :=
    (served.preserved p frame cacheRoom.lower).trans
      (packed.preservedFromRequest p frame child neq callRoom (by decide +kernel))
  have root := preserve call.live.root fresh.1
  have parent := preserve call.live.held.frame diff
  have held : Cursor.Lock.Held b z.mem (a+4096) b.limit := by
    apply call.live.held.transfer p
    intro loc width value old lo hi
    exact parent.keep old (.inr (.inl ⟨lo,by omega⟩))
  exact ⟨⟨stock,by rw [tail,len],served.debit,call.live.root,
    root.keep call.live.parent (.inr (.inl ⟨Nat.le_refl _,by omega⟩)),held,
    parent.keep call.live.child (.inr (.inl ⟨Nat.le_refl _,by omega⟩)),parentAway,
    childOfPacked p child packed,away,diff⟩,(packed.keeps 3 (by decide)).trans ret.gp⟩

end M0.Runtime.Kspace.Table.Boot.Linear
