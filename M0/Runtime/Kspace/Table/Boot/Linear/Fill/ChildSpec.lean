import M0.Runtime.Kspace.Table.Boot.Linear.Fill.ChildGeometry

/-! A live 4 KiB cursor after the mixed-size descent. The original
lock level and the stop address remain unchanged. The active guard
and descriptor now refer to the last table, independently of its
position in the allocator's list. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear.Fill
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {b : BootConfig} {s t z w v y : State} {a word : PAddr}
    {img : Image} {r : FreeRAM}

open TailGuards (base SlotAt Preserved)
open PadIntegral (Read)
open Report (Word)
variable {m n : Memory} {child pa nextPA q : PAddr} {i k : Nat}

structure ChildCursor (b : BootConfig) (m : Memory) (child pa : PAddr) : Prop where
  small : Cursor.wide b.limit = false
  guard : SlotAt m child .base
  fields : DirectMap.Enter.Fields m cursorDepth b.limit pa .base .third

theorem ChildCursor.active (h : ChildCursor b m child pa) :
    Check.Guard m child cursorDepth .base (direct pa) :=
  ⟨h.guard.active,h.guard.descriptor,h.fields.start⟩

theorem ChildCursor.update (h : ChildCursor b m child pa)
    (value : Read imageBank n (base + 80) 8 (direct nextPA))
    (copy : Preserved m n) : ChildCursor b n child nextPA :=
  ⟨h.small,h.guard.keep copy,value,
    ⟨h.fields.stop.1,copy h.fields.stop.2 (by decide +kernel)⟩,
    ⟨h.fields.level.1,copy h.fields.level.2 (by decide +kernel)⟩,
    ⟨h.fields.current.1,copy h.fields.current.2 (by decide +kernel)⟩⟩

theorem ChildCursor.keep (h : ChildCursor b m child pa) (copy : ∀ {q sz val}, Word m q sz val →
    initStackPA.toNat + cursorDepth ≤ q.toNat →
    q.toNat + sz ≤ initStackPA.toNat + (cursorDepth + 48 + 106) → Word n q sz val) :
    ChildCursor b n child pa :=
  h.update ⟨h.fields.start.1,copy h.fields.start.2 (by decide +kernel) (by decide +kernel)⟩
    (fun old ok => copy old ok.1 ok.2.1)

theorem ResumedChild.cursor (h : ResumedChild img b s y r a word) :
    ChildCursor b y.mem (nestedPage b r a) (pos b (slots b)) := by
  obtain ⟨_,_,_,pub,step,check,call⟩ := h.trace
  have prior := pub.cursor
  obtain ⟨_,_,_,_,space,_⟩ := pub.fields
  have live := (nextGuard step prior.fields.start space).1
  obtain ⟨_,level,guard⟩ := step.writes
  rw [call.mem.trans check.mem]
  exact ⟨prior.small,⟨live.active,live.descriptor⟩,live.start,
    ⟨prior.fields.stop.1,guard.keep (level.keep prior.fields.stop.2 (by decide +kernel)) (by decide +kernel)⟩,
    step.level,⟨prior.fields.current.1,guard.keep (level.keep prior.fields.current.2
      (by decide +kernel)) (by decide +kernel)⟩⟩

structure ChildDescriptor (b : BootConfig) (m : Memory) (child word : PAddr) (i : Nat) : Prop where
  frame : Slot.Frame b child
  region : Memset.Region b.ram child 4096
  isa : PTE.Encode.ISA m word b.harts
  level : Word m (Slot.pa b child 0 + 3) 1 Page.base.level
  count : Word m (Slot.pa b child 0) 2 (BitVec.ofNat 16 i)

theorem ChildDescriptor.keep (h : ChildDescriptor b m child word i) (p : Plan b)
    (edit : Writes m n q k) (low : q.toNat + k ≤ initStackPA.toNat + initStackSize) :
    ChildDescriptor b n child word i := by
  have before := Nat.le_trans low (Nat.le_trans Cursor.Dfs.Root.stackBelow
    (h.frame.afterDataAt p 0 (by decide)))
  have pos : (Slot.pa b child 0 + 3).toNat = (Slot.pa b child 0).toNat + 3 :=
    Slot.fieldNat (i := 3) (h.frame.paAligned p 0 (by decide)) (by decide)
  exact ⟨h.frame,h.region,h.isa.stack edit (Nat.le_trans low (by decide +kernel)),
    edit.keep h.level (.inl (by omega)),edit.keep h.count (.inl before)⟩

theorem childDescriptor (p : Plan b)
    (pre : Install.Insert.Ready b v child .base pa word i (BitVec.ofNat 16 i))
    (out : Install.Insert.Post b v t child .base pa word i (BitVec.ofNat 16 i)) :
    ChildDescriptor b t.mem child word (i+1) := by
  have frame := pre.vacant.request.frame
  obtain ⟨_,_,before,node,after,count⟩ := out.edits p frame
  have high := frame.afterDataAt p 0 (by decide)
  have prior := pre.isa.stack before (by decide +kernel)
  have isa := prior.high node high
  exact ⟨frame,pre.region,isa.stack after (by decide +kernel),
    keepLevel out p frame pre.vacant.request.level,by rw [BitVec.ofNat_add]; exact count⟩

/-- A base-page loop touches the stack and the active count. The
same sequence accounts for protected headers and allocator stock. -/
inductive ChildEdits (b : BootConfig) (child : PAddr) (origin : Memory) : Memory → Prop
  | refl : ChildEdits b child origin origin
  | stack {m n : Memory} {q k} (prior : ChildEdits b child origin m) (write : Writes m n q k)
      (low : q.toNat + k ≤ initStackPA.toNat + initStackSize) : ChildEdits b child origin n
  | count {m n : Memory} (prior : ChildEdits b child origin m)
      (write : Writes m n (Slot.pa b child 0) 2) : ChildEdits b child origin n

structure ChildKeeps (b : BootConfig) (child : PAddr) (origin m : Memory) : Prop where
  cursor : TailGuards.Preserved origin m
  edits : ChildEdits b child origin m

variable {origin : Memory}

theorem ChildEdits.headers (h : ChildEdits b child origin m) {val}
    (old : Word origin q k val) (high : initStackPA.toNat + initStackSize ≤ q.toNat)
    (sep : apart (Slot.pa b child 0) 2 q k) : Word m q k val := by
  induction h with
  | refl => exact old
  | stack _ write low ih => exact write.keep ih (.inl (Nat.le_trans low high))
  | count _ write ih => exact write.keep ih sep

theorem ChildEdits.stock {owner : PAddr} (h : ChildEdits b child origin m) (p : Plan b)
    {xs : List PAddr} {balance : PAddr} (frame : Slot.Frame b child) (away : child ∉ xs)
    (old : Stock img b origin xs balance word owner) : Stock img b m xs balance word owner := by
  induction h with
  | refl => exact old
  | stack _ write low ih => exact ih.stack p write (Nat.le_trans low (by decide +kernel))
  | count _ write ih => exact ih.descriptor p frame away write (Nat.le_refl _) (by omega)

theorem ChildKeeps.headers (h : ChildKeeps b child origin m) {val}
    (old : Word origin q k val) (high : initStackPA.toNat + initStackSize ≤ q.toNat)
    (sep : apart (Slot.pa b child 0) 2 q k) : Word m q k val :=
  h.edits.headers old high sep

theorem ChildKeeps.stock {owner : PAddr} (h : ChildKeeps b child origin m) (p : Plan b)
    {xs : List PAddr} {balance : PAddr} (frame : Slot.Frame b child) (away : child ∉ xs)
    (old : Stock img b origin xs balance word owner) : Stock img b m xs balance word owner :=
  h.edits.stock p frame away old

theorem ChildKeeps.refl (b : BootConfig) (child : PAddr) (origin : Memory) :
    ChildKeeps b child origin origin := ⟨fun old _ => old,.refl⟩

theorem ChildKeeps.stack (h : ChildKeeps b child origin m) (edit : Writes m n q k)
    (low : q.toNat+k ≤ initStackPA.toNat + initStackSize)
    (keep : TailGuards.Preserved m n) : ChildKeeps b child origin n :=
  ⟨fun old ok => keep (h.cursor old ok) ok,h.edits.stack edit low⟩

structure ChildReady (b : BootConfig) (t : State) (child word : PAddr) (i : Nat)
    (origin : Memory) : Prop where
  cursor : ChildCursor b t.mem child (childPos b i)
  descriptor : ChildDescriptor b t.mem child word i
  gp : t.regs.get 3 = KA.cpuLocal
  frame : IteratorFrame t
  keeps : ChildKeeps b child origin t.mem
  test : ∃ z, Loop.Post z t cursorDepth (childPos b i) (childLeft b i)

theorem ChildReady.again (p : Plan b) (cursor : ChildCursor b z.mem child (childPos b i))
    (state : ChildDescriptor b z.mem child word i) (gp : z.regs.get 3 = KA.cpuLocal)
    (frame : IteratorFrame z) (keeps : ChildKeeps b child origin z.mem)
    (out : Loop.Post z t cursorDepth (childPos b i) (childLeft b i)) :
    ChildReady b t child word i origin := by
  have after := frame.afterTest out
  have restored := (Loop.post_gp out).trans gp
  have test := out
  unfold Loop.Post at out
  split at out
  · subst t
    exact ⟨cursor,state,restored,after,keeps,z,test⟩
  obtain ⟨_,_,mem,_,sent⟩ := out
  rw [← mem] at state cursor keeps
  exact ⟨cursor.keep (fun old _ hi => sent.writes.keep old (.inr (Nat.le_trans hi (by decide +kernel)))),
    state.keep p sent.writes (by decide +kernel),restored,after,
    keeps.stack sent.writes (by decide +kernel)
      (fun old ok => sent.writes.keep old (.inr (Nat.le_trans ok.2.1 (by decide +kernel)))),z,test⟩

end M0.Runtime.Kspace.Table.Boot.Linear.Fill
