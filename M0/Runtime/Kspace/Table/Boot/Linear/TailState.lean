import M0.Runtime.Kspace.Table.Boot.Linear.Partial
import M0.Runtime.Kspace.Table.Boot.Install.Headers
import M0.Runtime.Kspace.Table.DirectMap.PTE.Return

/-! After insertion, the active tail table contains one leaf. A
level-two table also has occupancy one on either path, holding the
leaf directly or pointing to the level-one table. The stock and
upper descriptors survive all writes to the caller's stack. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open DirectMap
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 3200000

variable {b : BootConfig} {s u t z w j y v : State} {a child word q : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32} {m m' : Memory} {k : Nat}

def tailFrame (b : BootConfig) (r : FreeRAM) (a : PAddr) :=
  if 2^21 ≤ b.limit.toNat % 2^30 then newPage b r a else nestedPage b r a

def tailPending (b : BootConfig) (r : FreeRAM) (a : PAddr) :=
  let xs := (result b r a).cache.pending.tail
  if 2^21 ≤ b.limit.toNat % 2^30 then xs.reverse else xs.tail.reverse

def tailBalance (b : BootConfig) (r : FreeRAM) (a : PAddr) :=
  if 2^21 ≤ b.limit.toNat % 2^30 then afterFirst b r a else afterSecondCount b r a

structure TailHeader (b : BootConfig) (m : Memory) (a : PAddr) (n : BitVec 16 := 1) : Prop where
  frame : Slot.Frame b a
  count : Word m (Slot.pa b a 0) 2 n
  locked : ∃ y : BitVec 32, y &&& 255 = 0 ∧ Word m (Table.Claim.flag b a) 4 (y ^^^ 1)

structure TailParents (b : BootConfig) (m : Memory) (a : PAddr) : Prop where
  root : Slot.Frame b a
  rootCount : Word m (Slot.pa b a 0) 2 256
  parentHeld : Cursor.Lock.Held b m (a+4096) b.limit
  parentCount : Word m (Slot.pa b (a+4096) 0) 2 (BitVec.ofNat 16 (count b + 1))

/-- The short 4 KiB path descends immediately. The middle descriptor
still identifies a level-two table when DFS release revisits it. -/
structure TailMiddle (b : BootConfig) (m : Memory) (a : PAddr) (n : BitVec 16 := 1) : Prop
    extends TailHeader b m a n where
  level : Word m (Slot.pa b a 0 + 3) 1 2
  region : Memset.Region b.ram a 4096

structure TailState (img : Image) (b : BootConfig) (m : Memory) (r : FreeRAM)
    (a word : PAddr) (n : BitVec 16 := 1) : Prop extends TailHeader b m (tailFrame b r a) n where
  parents : TailParents b m a
  siblings : Siblings b m r a
  middle : ¬ 2^21 ≤ b.limit.toNat % 2^30 → TailMiddle b m (newPage b r a)
  stock : Stock img b m (tailPending b r a) (tailBalance b r a) word
  remaining : (tailPending b r a).length = if 2^21 ≤ b.limit.toNat % 2^30 then 6 else 5
  debit : (tailBalance b r a).toNat + (if 2^21 ≤ b.limit.toNat % 2^30 then 4096 else 8192) =
    (result b r a).cache.count.toNat
  level : Word m (Slot.pa b (tailFrame b r a) 0 + 3) 1 (tailPage b).level
  rootAway : tailFrame b r a ≠ a
  parentAway : tailFrame b r a ≠ a+4096
  middleAway : ¬ 2^21 ≤ b.limit.toNat % 2^30 → tailFrame b r a ≠ newPage b r a
  away : tailFrame b r a ∉ tailPending b r a

variable {n : BitVec 16}

theorem TailState.first (h : TailState img b m r a word) : TailHeader b m (newPage b r a) := by
  by_cases yes : 2^21 ≤ b.limit.toNat % 2^30
  · simpa only [tailFrame,ite_eq_left yes] using h.toTailHeader
  exact (h.middle yes).toTailHeader

theorem TailState.isa (h : TailState img b m r a word n) : PTE.Encode.ISA m word :=
  h.stock.isa

theorem TailHeader.transfer (h : TailHeader b m a n) (p : Plan b)
    (keep : Retains b m m' a) : TailHeader b m' a n := by
  obtain ⟨y,free,lock⟩ := h.locked
  have pos := Table.Claim.flagPos p h.frame
  exact ⟨h.frame,keep h.count (Nat.le_refl _) (by omega),y,free,keep lock (by omega) (by omega)⟩

theorem TailMiddle.transfer (h : TailMiddle b m a n) (p : Plan b)
    (keep : Retains b m m' a) : TailMiddle b m' a n := by
  have pos : (Slot.pa b a 0 + 3).toNat = (Slot.pa b a 0).toNat + 3 :=
    Slot.fieldNat (i := 3) (h.frame.paAligned p 0 (by decide)) (by decide)
  exact ⟨h.toTailHeader.transfer p keep,keep h.level (by omega) (by omega),h.region⟩

theorem TailParents.transfer (h : TailParents b m a) (p : Plan b)
    (keep : ∀ {addr}, Slot.Frame b addr → (addr = a ∨ addr = a+4096) → Retains b m m' addr) :
    TailParents b m' a := by
  have upper : Retains b m m' a := keep h.root (.inl rfl)
  have lower : Retains b m m' (a+4096) := keep h.parentHeld.frame (.inr rfl)
  exact ⟨h.root,upper h.rootCount (Nat.le_refl _) (by omega),h.parentHeld.transfer p lower,
    lower h.parentCount (Nat.le_refl _) (by omega)⟩

theorem TailState.keep (h : TailState img b m r a word n) (p : Plan b) (edit : Writes m m' q k)
    (low : q.toNat + k ≤ initStackPA.toNat + initStackSize) : TailState img b m' r a word n := by
  have keep {addr} (frame : Slot.Frame b addr) : Retains b m m' addr := by
    intro loc width value old lo _
    exact edit.keep old (.inl (Nat.le_trans low (Nat.le_trans Cursor.Dfs.Root.stackBelow
      (Nat.le_trans (frame.afterDataAt p 0 (by decide)) lo))))
  have pos : (Slot.pa b (tailFrame b r a) 0 + 3).toNat = (Slot.pa b (tailFrame b r a) 0).toNat + 3 :=
    Slot.fieldNat (i := 3) (h.frame.paAligned p 0 (by decide)) (by decide)
  exact ⟨h.toTailHeader.transfer p (keep h.frame),h.parents.transfer p (fun frame _ => keep frame),
    h.siblings.below p edit (Nat.le_trans low Cursor.Dfs.Root.stackBelow),
    (fun short => (h.middle short).transfer p (keep (h.middle short).frame)),h.stock.stack p edit
      (Nat.le_trans low AllocEntry.Success.between.1),h.remaining,h.debit,
    keep h.frame h.level (by omega) (by omega),h.rootAway,h.parentAway,h.middleAway,h.away⟩

/-- Single non-stack edit from the cursor update through the PTE
store. The PTE bytes themselves are in the separate page resource. -/
private structure Increment (b : BootConfig) (m m' : Memory) (child : PAddr) (n : BitVec 16 := 1) : Prop where
  frame : Slot.Frame b child
  edits : ∃ before after, Writes m before initStackPA initStackSize ∧
    Writes before after (Slot.pa b child 0) 2 ∧ Writes after m' initStackPA initStackSize
  count : Word m' (Slot.pa b child 0) 2 n

private theorem SlotCall.increment {l : Page} {step : Resume.Step} (call : SlotCall b w y l)
    (p : Plan b) (frame : Slot.Frame b child)
    (post : Resume.Post t z (Stack.addr cursorDepth + 48) (Slot.va child 0) step)
    (args : CheckedSlot b z w child l) (write : TailWrite b y v child word l) :
    Increment b t.mem v.mem child := by
  obtain ⟨_,_,before,inc,after,count⟩ := Install.Insert.Post.edits write.post p frame
  obtain ⟨_,level,guard⟩ := post.writes
  have cursor : Writes t.mem z.mem initStackPA initStackSize :=
    (level.widen (by decide +kernel) (by decide +kernel)).trans
      (guard.widen (by cases step <;> decide +kernel) (by cases step <;> decide +kernel))
  rw [← args.mem] at cursor
  have locals : Writes w.mem y.mem initStackPA initStackSize :=
    (PTE.Return.visitWrites cursorRoom (by decide +kernel) call).widen
      (by decide +kernel) (by decide +kernel)
  exact ⟨frame,⟨_,_,(cursor.trans locals).trans before,inc,after⟩,count⟩

private theorem Increment.retain (edit : Increment b m m' child n) (p : Plan b)
    (frame : Slot.Frame b a) (diff : child ≠ a) : Retains b m m' a := by
  obtain ⟨_,_,before,inc,after⟩ := edit.edits
  have gap := AllocEntry.Success.slotsApart p frame edit.frame diff
  intro loc width value old lo hi
  have high := Nat.le_trans Cursor.Dfs.Root.stackBelow
    (Nat.le_trans (frame.afterDataAt p 0 (by decide)) lo)
  exact after.keep (inc.keep (before.keep old (.inl high)) (by unfold apart at gap ⊢; omega))
    (.inl high)

private theorem Increment.active (edit : Increment b m m' child n) (p : Plan b)
    (locked : ∃ y : BitVec 32, y &&& 255 = 0 ∧ Word m (Table.Claim.flag b child) 4 (y ^^^ 1)) :
    TailHeader b m' child n := by
  obtain ⟨_,_,before,inc,after⟩ := edit.edits
  have pos := Table.Claim.flagPos p edit.frame
  have low := Nat.le_trans Cursor.Dfs.Root.stackBelow (edit.frame.afterDataAt p 0 (by decide))
  obtain ⟨y,free,old⟩ := locked
  exact ⟨edit.frame,edit.count,y,free,after.keep
    (inc.keep (before.keep old (.inl (by omega))) (.inl (by omega))) (.inl (by omega))⟩

private theorem Increment.stock {xs balance} (edit : Increment b m m' child n) (p : Plan b)
    (stock : Stock img b m xs balance word) (away : child ∉ xs) :
    Stock img b m' xs balance word := by
  obtain ⟨_,_,before,inc,after⟩ := edit.edits
  have prior := stock.stack p before AllocEntry.Success.between.1
  have nextStock := prior.descriptor p edit.frame away inc (Nat.le_refl _) (by omega)
  exact nextStock.stack p after AllocEntry.Success.between.1

private theorem freshFromRefs {xs balance} (pages : Pages b m xs balance)
    (refs : Word m (Slot.pa b child 5) 8 1) : child ∉ xs := by
  intro hit
  have bad : (1 : PAddr) = -1 :=
    congrArg Prod.fst (Option.some.inj (refs.symm.trans (pages.cells child hit).2.unused))
  contradiction

private theorem Inventory.upper (h : Inventory img b m r a word (BitVec.ofNat 16 (count b + 1))) :
    TailParents b m a :=
  ⟨h.root,h.rootCount,h.parentHeld,h.parentCount⟩

private theorem Attached.notRoot (h : Attached img b s u t r a word) : newPage b r a ≠ a := by
  obtain ⟨_,⟨_,⟨_,ret,_⟩,_⟩,_⟩ := h.trace
  obtain ⟨_,_,_,_,_,fresh,_⟩ := ret.pick
  exact fresh.1

private theorem Increment.parents (edit : Increment b m m' child n) (p : Plan b)
    (h : TailParents b m a) (root : child ≠ a) (parent : child ≠ a+4096) :
    TailParents b m' a := by
  apply h.transfer p
  intro addr frame eq
  exact edit.retain p frame (by rcases eq with rfl | rfl <;> assumption)

/-- The two tail allocations consume the first two cached frames.
Neither frame can be a sibling already installed by the root builder. -/
theorem pendingPair (b : BootConfig) (r : FreeRAM) (a : PAddr) :
    newPage b r a ∈ (result b r a).cache.pending ∧
    nestedPage b r a ∈ (result b r a).cache.pending := by
  have length := pendingLength b r a
  unfold newPage nestedPage
  generalize (result b r a).cache.pending = xs at *
  match xs with
  | [] | [_] => simp at length
  | _::_::_ => simp

theorem tailPendingMember (b : BootConfig) (r : FreeRAM) (a : PAddr) :
    tailFrame b r a ∈ (result b r a).cache.pending := by
  unfold tailFrame
  split
  · exact (pendingPair b r a).1
  exact (pendingPair b r a).2

/-- The immediate second descent and the descent after inserting 2 MiB
leaves use the same callback. Publication changes the middle count,
but its lock and level and all other installed children survive. -/
theorem publishNested {target : Memory} {size : BitVec 16} (p : Plan b)
    (upper : TailParents b m a) (siblings : Siblings b m r a)
    (frame : Slot.Frame b (newPage b r a))
    (old : ∃ y : BitVec 32, y &&& 255 = 0 ∧ Word m (Table.Claim.flag b (newPage b r a)) 4 (y ^^^ 1))
    (root : newPage b r a ≠ a) (parent : newPage b r a ≠ a+4096)
    (fresh : nestedPage b r a ≠ a) (second : nestedPage b r a ≠ a+4096)
    (diff : nestedPage b r a ≠ newPage b r a)
    (preserve : ∀ {addr}, Slot.Frame b addr → nestedPage b r a ≠ addr →
      AllocEntry.Success.Preserved b addr callDepth m m')
    (edits : ∃ tmp, Writes m' tmp (physical (entrySP+8)) 8 ∧
      Writes tmp target (Slot.pa b (newPage b r a) 0) 2)
    (stored : Word target (Slot.pa b (newPage b r a) 0) 2 size) :
    TailParents b target a ∧ TailHeader b target (newPage b r a) size ∧ Siblings b target r a ∧
    (Word m (Slot.pa b (newPage b r a) 0 + 3) 1 2 →
      Word target (Slot.pa b (newPage b r a) 0 + 3) 1 2) := by
  obtain ⟨_,copy,inc⟩ := edits
  have keep {addr} (other : Slot.Frame b addr) (distinct : newPage b r a ≠ addr)
      (own : nestedPage b r a ≠ addr) : Retains b m target addr := by
    have sep := AllocEntry.Success.slotsApart p other frame distinct
    intro loc width value prior lo hi
    have kept := (preserve other own).keep prior (.inr (.inl ⟨lo,by omega⟩))
    have high := Nat.le_trans (other.afterDataAt p 0 (by decide)) lo
    exact inc.keep (copy.keep kept (.inl (Nat.le_trans (by decide +kernel) high)))
      (by unfold apart at sep ⊢; omega)
  have middle {q k val} (prior : Word m q k val)
      (low : (Slot.pa b (newPage b r a) 0).toNat + 2 ≤ q.toNat)
      (high : q.toNat+k ≤ (Slot.pa b (newPage b r a) 0).toNat + 8) : Word target q k val := by
    have kept := (preserve frame diff).keep prior (.inr (.inl ⟨by omega,by omega⟩))
    have before := frame.afterDataAt p 0 (by decide)
    exact inc.keep (copy.keep kept (.inl (Nat.le_trans (by decide +kernel)
      (Nat.le_trans before (by omega))))) (.inl low)
  obtain ⟨val,free,lock⟩ := old
  have flag := Table.Claim.flagPos p frame
  have pos : (Slot.pa b (newPage b r a) 0 + 3).toNat =
      (Slot.pa b (newPage b r a) 0).toNat + 3 :=
    Slot.fieldNat (i := 3) (frame.paAligned p 0 (by decide)) (by decide)
  refine ⟨upper.transfer p ?_,⟨frame,stored,val,free,middle lock (by omega) (by omega)⟩,?_,
    fun level => middle level (by omega) (by omega)⟩
  · intro addr other eq
    rcases eq with rfl|rfl
    · exact keep other root fresh
    exact keep other parent second
  intro c hit ne
  obtain ⟨away,node⟩ := siblings c hit ne
  have first : newPage b r a ≠ c := fun eq => away (eq ▸ (pendingPair b r a).1)
  have last : nestedPage b r a ≠ c := fun eq => away (eq ▸ (pendingPair b r a).2)
  exact ⟨away,node.transfer p (keep node.frame first last)⟩

/-- The second callback writes a new child and increments the first
child's count. No other descriptor of the active path was changed. -/
private theorem Reattached.parents (h : Reattached img b w j r a word)
    (p : Plan b) (root : newPage b r a ≠ a) :
    TailParents b j.mem a ∧ TailMiddle b j.mem (newPage b r a) ∧ Siblings b j.mem r a ∧
    nestedPage b r a ≠ a ∧ nestedPage b r a ≠ a+4096 ∧ nestedPage b r a ≠ newPage b r a := by
  obtain ⟨_,y,_,hit,packed,store,_,back⟩ := h.trace
  obtain ⟨_,eq,_,fresh,diff,served⟩ := hit.pick
  have before := hit.before
  have second : nestedPage b r a ≠ a+4096 := by
    intro same
    apply before.parentAway
    rw [eq,List.mem_reverse,same]
    exact List.mem_cons_self
  have preserve {addr} (frame : Slot.Frame b addr) (neq : nestedPage b r a ≠ addr) :
      AllocEntry.Success.Preserved b addr callDepth (secondCall img w (newPage b r a)).mem y.mem :=
    (served.preserved p frame cacheRoom.lower).trans
      (packed.preservedFromRequest p frame served.input.frame neq callRoom (by decide +kernel))
  obtain ⟨upper,header,siblings,_⟩ := publishNested p before.upper before.siblings before.child.frame
    before.child.locked root before.distinct fresh.1 second diff preserve store.writes store.count
  have lvl := h.midLevel
  rw [back.mem] at lvl ⊢
  exact ⟨upper,⟨header,lvl,h.midRegion⟩,siblings,fresh.1,second,diff⟩

theorem TailState.insert {pa : PAddr} {i : Nat} (h : TailState img b s.mem r a word n)
    (p : Plan b) (out : Install.Insert.Post b s t (tailFrame b r a) (tailPage b) pa word i n) :
    TailState img b t.mem r a word (n+1) := by
  obtain ⟨_,_,before,node,after,num⟩ := out.edits p h.frame
  have edit : Increment b s.mem t.mem (tailFrame b r a) (n+1) :=
    ⟨h.frame,⟨_,_,before,node,after⟩,num⟩
  exact ⟨edit.active p h.locked,edit.parents p h.parents h.rootAway h.parentAway,
    h.siblings.pending p (tailPendingMember b r a) (fun frame diff => edit.retain p frame diff),
    fun short => (h.middle short).transfer p (edit.retain p (h.middle short).frame (h.middleAway short)),
    edit.stock p h.stock h.away,h.remaining,h.debit,keepLevel out p h.frame h.level,
    h.rootAway,h.parentAway,h.middleAway,h.away⟩

theorem Resumed.state (h : Resumed img b s u w r a word) (p : Plan b) (cov : Descriptor.covered b)
    (entry : Reached img b s u r a x word) (small : Cursor.wide b.limit = false) :
    TailState img b w.mem r a word := by
  obtain ⟨_,_,attached,post,result⟩ := h.trace
  by_cases enough : 2^21 ≤ b.limit.toNat % 2^30
  · rw [ite_eq_left enough] at result
    obtain ⟨_,_,args,call,write⟩ := result.trace
    have before := attached.inventory p cov entry small
    have edit := SlotCall.increment call p before.child.frame post args write
    have held := edit.active p before.child.locked
    have away := freshFromRefs before.pages before.child.refs
    refine ⟨by rw [tailFrame,ite_eq_left enough]; exact held,
      edit.parents p before.upper attached.notRoot before.distinct,
      before.siblings.pending p (pendingPair b r a).1 (fun frame diff => edit.retain p frame diff),
      fun no => (no enough).elim,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simp only [tailPending,tailBalance,ite_eq_left enough]
      exact edit.stock p ⟨before.pages,before.constants,before.isa⟩ away
    · simpa only [tailPending,ite_eq_left enough,List.length_reverse] using before.remaining
    · simpa only [tailBalance,ite_eq_left enough,afterFirst] using before.debit
    · simpa only [tailFrame,tailPage,ite_eq_left enough] using write.level
    · simpa only [tailFrame,ite_eq_left enough] using attached.notRoot
    · simpa only [tailFrame,ite_eq_left enough] using before.distinct
    · exact fun no => (no enough).elim
    simpa only [tailFrame,tailPending,ite_eq_left enough] using away
  rw [ite_eq_right enough] at result
  obtain ⟨_,_,_,_,_,second,after,call,write⟩ := result.trace
  obtain ⟨_,step,args⟩ := after.trace
  have before := second.nested p entry small
  have edit := SlotCall.increment call p before.child.frame step args write
  have away := freshFromRefs before.stock.pages before.child.refs
  obtain ⟨upper,middle,siblings,root,parent,diff⟩ := second.parents p attached.notRoot
  refine ⟨by rw [tailFrame,ite_eq_right enough]; exact edit.active p before.child.locked,
    edit.parents p upper root parent,
    siblings.pending p (pendingPair b r a).2 (fun frame ne => edit.retain p frame ne),
    fun _ => middle.transfer p (edit.retain p middle.frame diff),
    ?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [tailPending,tailBalance,ite_eq_right enough] using
      edit.stock p before.stock away
  · simpa only [tailPending,ite_eq_right enough,List.length_reverse] using before.remaining
  · simpa only [tailBalance,ite_eq_right enough] using before.debit
  · simpa only [tailFrame,tailPage,ite_eq_right enough] using write.level
  · simpa only [tailFrame,ite_eq_right enough] using root
  · simpa only [tailFrame,ite_eq_right enough] using parent
  · intro _
    simpa only [tailFrame,ite_eq_right enough] using diff
  simpa only [tailFrame,tailPending,ite_eq_right enough] using away

end M0.Runtime.Kspace.Table.Boot.Linear
