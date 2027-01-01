import M0.Runtime.Kspace.Table.DirectMap.PTE.Vacant.Spec
import M0.Runtime.Kspace.Table.DirectMap.PTE.Setup.Frame
import M0.Runtime.Kspace.Table.DirectMap.PTE.Count.Preserve

/-! The stack writes that decode the mapping item cannot touch the
descriptor being counted. The only subsequent writes are the result
tag and the first halfword of the selected descriptor. -/
namespace M0.Runtime.Kspace.Table.DirectMap.PTE.Vacant
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

variable {s t u : State} {b : BootConfig} {d i : Nat} {l : Page} {a old pa va : PAddr} {n : BitVec 16} {exec : Bool}

theorem Ready.count (h : Ready b s a d l old n pa i va exec) (p : Plan b)
    (out : Setup.Post s u a d l old i) :
    Count.Ready b u a (Setup.parent d + 24) (Setup.parent d + 8) old n := by
  have frame := h.request.frame
  exact Count.fromSetup p h.request.room out frame
    (out.keep h.request.room h.occupied (frame.afterDataAt p 0 (by decide))) h.absent

theorem Post.held {limit : PAddr} (h : Post b s t a d l old n i) (p : Plan b) (room : Cursor.Room d)
    (guard : Cursor.Lock.Held b s.mem a limit) : Cursor.Lock.Held b t.mem a limit := by
  obtain ⟨_,start,done⟩ := h
  exact done.held p (start.held p room guard) (Count.resultLow room start.lower)

theorem Post.sibling (h : Post b s t a d l old n i) (p : Plan b) (room : Cursor.Room d)
    (frame : Slot.Frame b a) {z : PAddr} (f : Slot.Frame b z) (diff : z ≠ a)
    {k : Nat} {v : BitVec (8*k)} (word : Report.Word s.mem (Slot.pa b z 0) k v)
    (inside : k ≤ 64 := by decide) : Report.Word t.mem (Slot.pa b z 0) k v := by
  obtain ⟨_,start,done⟩ := h
  exact done.sibling p frame (Count.resultLow room start.lower) f diff
    (start.keep room word (f.afterDataAt p 0 (by decide))) inside

theorem Post.record (h : Post b s t a d l old n i) (p : Plan b) (room : Cursor.Room d)
    (frame : Slot.Frame b a) :
    Replace.Pass.Record t.mem (Replace.depth d) (Check.guardAt l d)
      old (Table.Enter.ord i) := by
  obtain ⟨_,start,done⟩ := h
  exact done.record p frame room start.lower start.record

end M0.Runtime.Kspace.Table.DirectMap.PTE.Vacant
