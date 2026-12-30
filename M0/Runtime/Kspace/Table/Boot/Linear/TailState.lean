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

structure TailHeader (b : BootConfig) (m : Memory) (a : PAddr) : Prop where
  frame : Slot.Frame b a
  count : Word m (Slot.pa b a 0) 2 1
  locked : ∃ y : BitVec 32, y &&& 255 = 0 ∧ Word m (Table.Claim.flag b a) 4 (y ^^^ 1)

structure TailParents (b : BootConfig) (m : Memory) (a : PAddr) : Prop where
  root : Slot.Frame b a
  rootCount : Word m (Slot.pa b a 0) 2 256
  parentHeld : Cursor.Lock.Held b m (a+4096) b.limit
  parentCount : Word m (Slot.pa b (a+4096) 0) 2 (BitVec.ofNat 16 (count b + 1))

structure TailState (img : Image) (b : BootConfig) (m : Memory) (r : FreeRAM)
    (a word : PAddr) : Prop extends TailHeader b m (tailFrame b r a) where
  parents : TailParents b m a
  first : TailHeader b m (newPage b r a)
  stock : Stock img b m (tailPending b r a) (tailBalance b r a) word
  remaining : (tailPending b r a).length = if 2^21 ≤ b.limit.toNat % 2^30 then 6 else 5
  debit : (tailBalance b r a).toNat + (if 2^21 ≤ b.limit.toNat % 2^30 then 4096 else 8192) =
    (result b r a).cache.count.toNat

theorem TailState.isa (h : TailState img b m r a word) : PTE.Encode.ISA m word :=
  h.stock.isa

private def Retains (b : BootConfig) (m m' : Memory) (a : PAddr) :=
  ∀ {loc width value}, Word m loc width value → (Slot.pa b a 0).toNat ≤ loc.toNat →
    loc.toNat + width ≤ (Slot.pa b a 0).toNat + 8 → Word m' loc width value

private theorem TailHeader.transfer (h : TailHeader b m a) (p : Plan b)
    (keep : Retains b m m' a) : TailHeader b m' a := by
  obtain ⟨y,free,lock⟩ := h.locked
  have pos := Table.Claim.flagPos p h.frame
  exact ⟨h.frame,keep h.count (Nat.le_refl _) (by omega),y,free,keep lock (by omega) (by omega)⟩

private theorem TailParents.transfer (h : TailParents b m a) (p : Plan b)
    (keep : ∀ {addr}, Slot.Frame b addr → (addr = a ∨ addr = a+4096) → Retains b m m' addr) :
    TailParents b m' a := by
  have upper : Retains b m m' a := keep h.root (.inl rfl)
  have lower : Retains b m m' (a+4096) := keep h.parentHeld.frame (.inr rfl)
  exact ⟨h.root,upper h.rootCount (Nat.le_refl _) (by omega),h.parentHeld.transfer p lower,
    lower h.parentCount (Nat.le_refl _) (by omega)⟩

theorem TailState.keep (h : TailState img b m r a word) (p : Plan b) (edit : Writes m m' q k)
    (low : q.toNat + k ≤ initStackPA.toNat + initStackSize) : TailState img b m' r a word := by
  have keep {addr} (frame : Slot.Frame b addr) : Retains b m m' addr := by
    intro loc width value old lo _
    exact edit.keep old (.inl (Nat.le_trans low (Nat.le_trans Cursor.Dfs.Root.stackBelow
      (Nat.le_trans (frame.afterDataAt p 0 (by decide)) lo))))
  exact ⟨h.toTailHeader.transfer p (keep h.frame),h.parents.transfer p (fun frame _ => keep frame),
    h.first.transfer p (keep h.first.frame),h.stock.stack p edit
      (Nat.le_trans low AllocEntry.Success.between.1),h.remaining,h.debit⟩

/-- Single non-stack edit from the cursor update through the PTE
store. The PTE bytes themselves are in the separate page resource. -/
private structure Increment (b : BootConfig) (m m' : Memory) (child : PAddr) : Prop where
  frame : Slot.Frame b child
  edits : ∃ before after, Writes m before initStackPA initStackSize ∧
    Writes before after (Slot.pa b child 0) 2 ∧ Writes after m' initStackPA initStackSize
  count : Word m' (Slot.pa b child 0) 2 1

private theorem SlotCall.increment {l : Page} {step : Resume.Step} (call : SlotCall b w y l)
    (p : Plan b) (frame : Slot.Frame b child)
    (post : Resume.Post t z (Stack.addr cursorDepth + 48) (Slot.va child 0) step)
    (args : CheckedSlot b z w child l) (write : TailWrite b y v child word l) :
    Increment b t.mem v.mem child := by
  obtain ⟨_,_,before,inc,after,count⟩ := Install.Insert.Post.edits write p frame
  obtain ⟨_,level,guard⟩ := post.writes
  have cursor : Writes t.mem z.mem initStackPA initStackSize :=
    (level.widen (by decide +kernel) (by decide +kernel)).trans
      (guard.widen (by cases step <;> decide +kernel) (by cases step <;> decide +kernel))
  rw [← args.mem] at cursor
  have locals : Writes w.mem y.mem initStackPA initStackSize :=
    (PTE.Return.visitWrites cursorRoom (by decide +kernel) call).widen
      (by decide +kernel) (by decide +kernel)
  exact ⟨frame,⟨_,_,(cursor.trans locals).trans before,inc,after⟩,count⟩

private theorem Increment.retain (edit : Increment b m m' child) (p : Plan b)
    (frame : Slot.Frame b a) (diff : child ≠ a) : Retains b m m' a := by
  obtain ⟨_,_,before,inc,after⟩ := edit.edits
  have gap := AllocEntry.Success.slotsApart p frame edit.frame diff
  intro loc width value old lo hi
  have high := Nat.le_trans Cursor.Dfs.Root.stackBelow
    (Nat.le_trans (frame.afterDataAt p 0 (by decide)) lo)
  exact after.keep (inc.keep (before.keep old (.inl high)) (by unfold apart at gap ⊢; omega))
    (.inl high)

private theorem Increment.active (edit : Increment b m m' child) (p : Plan b)
    (locked : ∃ y : BitVec 32, y &&& 255 = 0 ∧ Word m (Table.Claim.flag b child) 4 (y ^^^ 1)) :
    TailHeader b m' child := by
  obtain ⟨_,_,before,inc,after⟩ := edit.edits
  have pos := Table.Claim.flagPos p edit.frame
  have low := Nat.le_trans Cursor.Dfs.Root.stackBelow (edit.frame.afterDataAt p 0 (by decide))
  obtain ⟨y,free,old⟩ := locked
  exact ⟨edit.frame,edit.count,y,free,after.keep
    (inc.keep (before.keep old (.inl (by omega))) (.inl (by omega))) (.inl (by omega))⟩

private theorem Increment.stock {xs balance} (edit : Increment b m m' child) (p : Plan b)
    (stock : Stock img b m xs balance word) (refs : Word m (Slot.pa b child 5) 8 1) :
    Stock img b m' xs balance word := by
  have away : child ∉ xs := by
    intro hit
    have bad : (1 : PAddr) = -1 :=
      congrArg Prod.fst (Option.some.inj (refs.symm.trans (stock.pages.cells child hit).2.unused))
    contradiction
  obtain ⟨_,_,before,inc,after⟩ := edit.edits
  have prior := stock.stack p before AllocEntry.Success.between.1
  have nextStock := prior.descriptor p edit.frame away inc (Nat.le_refl _) (by omega)
  exact nextStock.stack p after AllocEntry.Success.between.1

private theorem Inventory.upper (h : Inventory img b m r a word (BitVec.ofNat 16 (count b + 1))) :
    TailParents b m a :=
  ⟨h.root,h.rootCount,h.parentHeld,h.parentCount⟩

private theorem Attached.notRoot (h : Attached img b s u t r a word) : newPage b r a ≠ a := by
  obtain ⟨_,⟨_,⟨_,ret,_⟩,_⟩,_⟩ := h.trace
  obtain ⟨_,_,_,_,_,fresh,_⟩ := ret.pick
  exact fresh.1

private theorem Increment.parents (edit : Increment b m m' child) (p : Plan b)
    (h : TailParents b m a) (root : child ≠ a) (parent : child ≠ a+4096) :
    TailParents b m' a := by
  apply h.transfer p
  intro addr frame eq
  exact edit.retain p frame (by rcases eq with rfl | rfl <;> assumption)

/-- The second callback writes a new child and increments the first
child's count. No other descriptor of the active path was changed. -/
private theorem Reattached.parents (h : Reattached img b w j r a word)
    (p : Plan b) (root : newPage b r a ≠ a) :
    TailParents b j.mem a ∧ TailHeader b j.mem (newPage b r a) ∧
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
  obtain ⟨_,copy,inc⟩ := store.writes
  rw [back.mem]
  refine ⟨before.upper.transfer p ?_,⟨before.child.frame,store.count,?_⟩,
    fresh.1,second,diff⟩
  · intro addr frame eq
    have own : nestedPage b r a ≠ addr := by
      rcases eq with rfl | rfl
      · exact fresh.1
      exact second
    have distinct : newPage b r a ≠ addr := by
      rcases eq with rfl | rfl
      · exact root
      exact before.distinct
    have sep := AllocEntry.Success.slotsApart p frame before.child.frame distinct
    intro loc width value old lo hi
    have prior := (preserve frame own).keep old (.inr (.inl ⟨lo,by omega⟩))
    have high := Nat.le_trans (frame.afterDataAt p 0 (by decide)) lo
    exact inc.keep (copy.keep prior (.inl (Nat.le_trans (by decide +kernel) high)))
      (by unfold apart at sep ⊢; omega)
  obtain ⟨val,free,old⟩ := before.child.locked
  have frame := before.child.frame
  have start := Table.Claim.flagPos p frame
  have prior := (preserve frame diff).keep old (.inr (.inl ⟨by omega,by omega⟩))
  have high := frame.afterDataAt p 0 (by decide)
  exact ⟨val,free,inc.keep (copy.keep prior (.inl (Nat.le_trans (by decide +kernel)
    (Nat.le_trans high (by omega))))) (.inl (by omega))⟩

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
    refine ⟨by rw [tailFrame,ite_eq_left enough]; exact held,
      edit.parents p before.upper attached.notRoot before.distinct,held,?_,?_,?_⟩
    · simp only [tailPending,tailBalance,ite_eq_left enough]
      exact edit.stock p ⟨before.pages,before.constants,before.isa⟩ before.child.refs
    · simpa only [tailPending,ite_eq_left enough,List.length_reverse] using before.remaining
    simpa only [tailBalance,ite_eq_left enough,afterFirst] using before.debit
  rw [ite_eq_right enough] at result
  obtain ⟨_,_,_,_,_,second,after,call,write⟩ := result.trace
  obtain ⟨_,step,args⟩ := after.trace
  have before := second.nested p entry small
  have edit := SlotCall.increment call p before.child.frame step args write
  obtain ⟨upper,middle,root,parent,diff⟩ := second.parents p attached.notRoot
  refine ⟨by rw [tailFrame,ite_eq_right enough]; exact edit.active p before.child.locked,
    edit.parents p upper root parent,middle.transfer p (edit.retain p middle.frame diff),?_,?_,?_⟩
  · simpa only [tailPending,tailBalance,ite_eq_right enough] using
      edit.stock p before.stock before.child.refs
  · simpa only [tailPending,ite_eq_right enough,List.length_reverse] using before.remaining
  simpa only [tailBalance,ite_eq_right enough] using before.debit

end M0.Runtime.Kspace.Table.Boot.Linear
