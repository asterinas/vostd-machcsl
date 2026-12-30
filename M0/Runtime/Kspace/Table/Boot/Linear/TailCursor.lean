import M0.Runtime.Kspace.Table.Boot.Linear.TailGuards
import M0.Runtime.Kspace.Table.Boot.Linear.TailStep

/-! The cursor can be used for another mapping without rebuilding it.
Byte 104 contains the current level. Byte 105 still records the level
of the first guard, and the original upper bound remains at byte 96. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open DirectMap
open TailGuards (base)
open Report (Word)
open PadIntegral (Read)

set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

variable {b : BootConfig} {s t u w z y : State} {a word child pa nextPA : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32} {m n : Memory} {l : Page}

structure TailCursor (b : BootConfig) (m : Memory) (r : FreeRAM) (a : PAddr)
    (pa : PAddr := tailEnd b) : Prop extends TailGuards b m r a where
  region : Memset.Region b.ram (tailFrame b r a) 4096
  fields : DirectMap.Enter.Fields m cursorDepth b.limit pa (tailPage b) .third

namespace TailCursor

variable (h : TailCursor b m r a pa)
include h

theorem upper : Check.Guard m (a+4096) cursorDepth (.large .third) (direct pa) :=
  ⟨h.parent.active,h.parent.descriptor,h.fields.start⟩

theorem middle : Check.Guard m (newPage b r a) cursorDepth (.large .second) (direct pa) :=
  ⟨h.second.active,h.second.descriptor,h.fields.start⟩

theorem guard : Check.Guard m (tailFrame b r a) cursorDepth (tailPage b) (direct pa) := by
  unfold tailFrame tailPage
  split
  · exact h.middle
  next short =>
    exact ⟨(h.lower short).active,(h.lower short).descriptor,h.fields.start⟩

theorem update (value : Read imageBank n (base + 80) 8 (direct nextPA))
    (copy : TailGuards.Preserved m n) : TailCursor b n r a nextPA := by
  have guards := h.toTailGuards.keep copy
  exact ⟨guards,h.region,value,guards.stop,
    ⟨h.fields.level.1,copy h.fields.level.2 (by decide +kernel)⟩,
    ⟨h.fields.current.1,copy h.fields.current.2 (by decide +kernel)⟩⟩

theorem keep (copy : ∀ {q sz val}, Word m q sz val →
    initStackPA.toNat + cursorDepth ≤ q.toNat →
    q.toNat + sz ≤ initStackPA.toNat + (cursorDepth + 48 + 106) → Word n q sz val) :
    TailCursor b n r a pa :=
  h.update ⟨h.fields.start.1,copy h.fields.start.2 (by decide +kernel) (by decide +kernel)⟩
    (fun old ok => copy old ok.1 ok.2.1)

theorem advance (edit : Writes m n (physical (base + 80)) 8)
    (value : Read imageBank n (base + 80) 8 (direct nextPA)) : TailCursor b n r a nextPA :=
  h.update value (fun old ok => edit.keep old ok.2.2)

theorem afterInside (move : Forward.Inside.Post t z base (Stack.addr cursorDepth)
    (direct pa) (tailPage b)) (before : t.mem = m)
    (endAt : Forward.advanceAt (direct pa) (tailPage b) = direct nextPA) :
    TailCursor b z.mem r a nextPA := by
  obtain ⟨_,spill,edit⟩ := move.edits
  rw [before] at spill
  have value := move.value
  rw [endAt] at value
  exact (h.keep (fun old lo _ => spill.keep old (.inl (Nat.le_trans (by decide +kernel) lo))))
    |>.advance edit value

end TailCursor

private theorem SlotCall.guards (visit : SlotCall b w y l) (p : Plan b)
    (frame : Slot.Frame b child) (write : TailWrite b y t child word l)
    (h : TailGuards b w.mem r a) : TailGuards b t.mem r a := by
  have prior := PTE.Return.visitWrites cursorRoom (by decide +kernel) visit
  obtain ⟨_,⟨_,⟨_,vacant,item⟩,done⟩,address⟩ := write.post
  apply h.keep
  intro q k val old ok
  have stored := prior.keep old (.inl (Nat.le_trans (by decide +kernel) ok.1))
  exact aboveAfterWrite p cursorRoom (by decide +kernel) frame vacant item done address stored
    (Nat.le_trans (by decide +kernel) ok.1) (Nat.le_trans ok.2.1 (by decide +kernel))

private theorem Resumed.guards (out : Resumed img b s u t r a word) (p : Plan b)
    (entry : Reached img b s u r a x word) (small : Cursor.wide b.limit = false) :
    TailGuards b t.mem r a ∧ Memset.Region b.ram (tailFrame b r a) 4096 := by
  obtain ⟨_,_,h,post,branch⟩ := out.trace
  have obj := (h.cursor p entry small).1.object
  have root := h.keep p entry small entry.live.rootSlot (by decide +kernel) (by decide +kernel)
  unfold tailFrame
  split
  next enough =>
    rw [ite_eq_left enough] at branch
    obtain ⟨_,_,args,visit,write⟩ := branch.trace
    obtain ⟨_,⟨_,⟨_,ret,_⟩,_⟩,_⟩ := h.trace
    obtain ⟨_,_,_,_,_,_,served⟩ := ret.pick
    refine ⟨SlotCall.guards visit p served.input.frame write ?_,args.region⟩
    rw [args.mem]
    exact TailGuards.medium obj small post enough root
  next short =>
    rw [ite_eq_right short] at branch
    obtain ⟨_,_,_,_,deep,attached,after,visit,write⟩ := branch.trace
    obtain ⟨_,step,args⟩ := after.trace
    obtain ⟨_,_,_,second,_,_,_,_⟩ := attached.trace
    obtain ⟨_,_,_,_,_,served⟩ := second.pick
    refine ⟨SlotCall.guards visit p served.input.frame write ?_,args.region⟩
    rw [args.mem]
    exact TailGuards.nested obj small post deep attached step short root

theorem Moved.cursor (out : Moved img b s u z r a x word) (p : Plan b)
    (entry : Reached img b s u r a x word) (small : Cursor.wide b.limit = false)
    (bounds : Cursor.Range b.limit) : TailCursor b z.mem r a := by
  obtain ⟨_,_,resumed,back,move⟩ := out.trace
  obtain ⟨guards,region⟩ := resumed.guards p entry small
  have live := guards.keep (fun old ok =>
    back.writes.keep old (.inl (Nat.le_trans (by decide +kernel) ok.1)))
  have current : TailCursor b _ r a (offset (count b)) :=
    ⟨live,region,back.ready.value,live.stop,back.ready.level,back.ready.current⟩
  exact current.afterInside move rfl (tailAdvance bounds)

theorem Continued.cursor (out : Continued img b s u t r a x word) (p : Plan b)
    (entry : Reached img b s u r a x word) (small : Cursor.wide b.limit = false) :
    TailCursor b t.mem r a := by
  obtain ⟨_,move,post⟩ := out.trace
  have cursor := move.cursor p entry small out.range.bounds
  unfold Loop.Post at post
  split at post
  · rw [post]; exact cursor
  obtain ⟨_,_,mem,_,sent⟩ := post
  rw [← mem] at cursor
  exact cursor.keep fun old _ hi => sent.writes.keep old (.inr (Nat.le_trans hi (by decide +kernel)))

end M0.Runtime.Kspace.Table.Boot.Linear
