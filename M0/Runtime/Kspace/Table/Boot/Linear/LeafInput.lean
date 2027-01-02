import M0.Runtime.Kspace.Table.Boot.Linear.LeafCall
import M0.Runtime.Kspace.Table.Boot.Linear.SecondInput
import M0.Runtime.Kspace.Table.DirectMap.PTE.Vacant.Spec

/-! The guard change and replacement frame lie below the original
mapping request. The level and initial occupancy are both extracted
from the packed child descriptor, using ownership of the same memory. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 16384
set_option maxHeartbeats 2100000

variable {b : BootConfig} {s t u z w y : State} {a word : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32} {n : BitVec 16}

theorem LeafCall.inventory (visit : LeafCall b w y) (p : Plan b)
    (hold : Inventory img b w.mem r a word n) : Inventory img b y.mem r a word n := by
  obtain ⟨_,_,save,read,pass⟩ := visit.trace
  have saved := hold.stack p save.writes (by decide +kernel)
  rw [← read.mem] at saved
  exact saved.stack p pass.writes (by decide +kernel)

variable {child : PAddr} {l : Page} {step : DirectMap.Resume.Step}

theorem SlotCall.request {page : Page} {pa : PAddr} (visit : SlotCall b w y l)
    (post : DirectMap.Resume.Post t z (Stack.addr cursorDepth + 48) (Slot.va child 0) step)
    (args : CheckedSlot b z w child l) (req : DirectMap.Enter.RequestFor t.mem cursorDepth page pa) :
    DirectMap.Enter.RequestFor y.mem cursorDepth page pa := by
  have current := requestAfterResume post req
  rw [← args.mem] at current
  obtain ⟨_,_,save,read,pass⟩ := visit.trace
  have saved := requestKeep current save.writes (by decide +kernel)
  rw [← read.mem] at saved
  exact requestKeep saved pass.writes (by decide +kernel)

theorem LeafCall.request {page : Page} {pa : PAddr} (visit : LeafCall b w y)
    (post : DirectMap.Resume.Post t z (Stack.addr cursorDepth + 48) (Slot.va child 0) .third)
    (args : Medium b z w child) (req : DirectMap.Enter.RequestFor t.mem cursorDepth page pa) :
    DirectMap.Enter.RequestFor y.mem cursorDepth page pa :=
  SlotCall.request visit post args req

/-- Both fresh descriptor formats have zero occupancy and encode the
page level in the most significant byte of the first word. -/
def header (l : Page) : BitVec 32 := l.level.zeroExtend 32 <<< 24

private theorem headerFields (l : Page) :
    (header l).extractLsb' 0 16 = 0 ∧ nthByte (n := 4) (header l) 3 = l.level := by
  cases l with
  | base => decide +kernel
  | large d => cases d <;> decide +kernel

private theorem carried (visit : SlotCall b w y l) (p : Plan b)
    (post : DirectMap.Resume.Post t z (Stack.addr cursorDepth + 48) (Slot.va child 0) step)
    (args : CheckedSlot b z w child l) (frame : Slot.Frame b child)
    (data : Report.Word t.mem (Slot.pa b child 0) 4 (header l))
    (cell : PTE.Encode.ISA t.mem word b.harts) :
    Report.Word y.mem (Slot.pa b child 0) 4 (header l) ∧ PTE.Encode.ISA y.mem word b.harts := by
  have keep {m m' : Memory} {q : PAddr} {k : Nat}
      (h : Report.Word m (Slot.pa b child 0) 4 (header l) ∧ PTE.Encode.ISA m word b.harts)
      (edit : Writes m m' q k) (low : q.toNat + k ≤ initStackPA.toNat + initStackSize) :
      Report.Word m' (Slot.pa b child 0) 4 (header l) ∧ PTE.Encode.ISA m' word b.harts :=
    ⟨edit.keep h.1 (.inl (Nat.le_trans low
      (Nat.le_trans (by decide +kernel) (frame.afterDataAt p 0 (by decide))))),h.2.stack edit low⟩
  obtain ⟨_,level,guard⟩ := post.writes
  have now := keep (keep ⟨data,cell⟩ level (by decide +kernel)) guard
    (by cases step <;> decide +kernel)
  rw [← args.mem] at now
  obtain ⟨_,_,save,read,pass⟩ := visit.trace
  have saved := keep now save.writes (by decide +kernel)
  rw [← read.mem] at saved
  exact keep saved pass.writes (by decide +kernel)

theorem vacantInput {exec : Bool} {v : State} {pa va : PAddr} {i : Nat}
    (call : SlotBranch v w)
    (input : Replace.Input w child callDepth l (Stack.addr cursorDepth + 48) va)
    (visit : Replace.Visit w y callDepth l (Stack.addr cursorDepth + 48) va 0 i)
    (item : DirectMap.Enter.RequestFor y.mem cursorDepth l pa exec) (frame : Slot.Frame b child)
    (level : Report.Word y.mem (Slot.pa b child 0 + 3) 1 l.level)
    (num : Report.Word y.mem (Slot.pa b child 0) 2 n) :
    PTE.Vacant.Ready b y child cursorDepth l 0 n pa i va exec := by
  obtain ⟨_,_,save,read,pass⟩ := visit.trace
  have desc := (input.read save).guard.descriptor
  rw [← read.mem] at desc
  have sep : apart (Replace.Pass.base callDepth) 24 (physical (Check.guardAt l cursorDepth + 8)) 8 := by
    cases l with
    | base => decide +kernel
    | large d => cases d <;> decide +kernel
  exact ⟨⟨cursorRoom,by decide +kernel,
    (pass.keeps 2 (by decide)).trans ((read.keeps 2 (by decide)).trans save.stack),
    pass.result,pass.entryPtr,(pass.keeps 12 (by decide)).trans ((read.keeps 12 (by decide)).trans
      ((save.keeps 12 (by decide)).trans call.third)),pass.space,pass.record,
    ⟨desc.1,pass.writes.keep desc.2 sep⟩,item,frame,level⟩,by decide,num⟩

theorem SlotCall.input [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (visit : SlotCall b w y l) (p : Plan b)
    (post : DirectMap.Resume.Post t z (Stack.addr cursorDepth + 48) (Slot.va child 0) step)
    (args : CheckedSlot b z w child l) (matching : step.next.truncate 8 = l.level)
    (req : DirectMap.Enter.RequestFor t.mem cursorDepth l (offset (count b)))
    (frame : Slot.Frame b child) (data : Report.Word t.mem (Slot.pa b child 0) 4 (header l))
    (cell : PTE.Encode.ISA t.mem word b.harts) :
    owns (GF := GF) y.mem ⊢ ⌜PTE.Vacant.Ready b y child cursorDepth l
      0 0 (offset (count b)) 0 (direct (offset (count b))) ∧ PTE.Encode.ISA y.mem word b.harts⌝ := by
  have item := visit.request post args req
  obtain ⟨packed,isa⟩ := carried visit p post args frame data cell
  have byte := Segment.subword (GF := GF) (i := 3) packed
    (Slot.fieldNat (i := 3) (frame.paAligned p 0 (by decide)) (by decide)) (by decide)
  obtain ⟨_,_,call⟩ := args.trace
  iintro Hm
  ihave %level := byte $$ Hm
  ihave %zero := Table.Lock.half (GF := GF) packed $$ Hm
  ipureintro
  rw [(headerFields l).1] at zero
  rw [(headerFields l).2] at level
  exact ⟨vacantInput call (args.input post matching frame) visit item frame level zero,isa⟩

theorem LeafCall.input [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (visit : LeafCall b w y) (p : Plan b) (cov : Descriptor.covered b)
    (h : Attached img b s u t r a word) (entry : Reached img b s u r a x word)
    (small : Cursor.wide b.limit = false) (rest : b.limit.toNat % 2^30 ≠ 0)
    (large : tailPage b = .large .second)
    (post : DirectMap.Resume.Post t z (Stack.addr cursorDepth + 48) (Slot.va (newPage b r a) 0) .third)
    (args : Medium b z w (newPage b r a)) :
    owns (GF := GF) y.mem ⊢ ⌜PTE.Vacant.Ready b y (newPage b r a) cursorDepth
      (.large .second) 0 0 (offset (count b)) 0 (direct (offset (count b))) ∧
      PTE.Encode.ISA y.mem word b.harts⌝ := by
  have req := (h.request p entry small rest).1
  rw [large] at req
  have hold := h.inventory p cov entry small
  exact SlotCall.input visit p post args rfl req hold.child.frame hold.child.data hold.isa

end M0.Runtime.Kspace.Table.Boot.Linear
