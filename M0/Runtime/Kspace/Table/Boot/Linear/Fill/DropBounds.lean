import M0.Runtime.Kspace.Table.Boot.Linear.Fill.Result

/-! Keep the published descriptor-tracking interval and the stack
slot containing the root descriptor through the last descent. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear.Fill
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {b : BootConfig} {s t z w v y : State} {a word : PAddr}
    {img : Image} {r : FreeRAM}

open Report (Word)
open PadIntegral (Read)
variable {u : State} {x : BitVec 32} {m n : Memory} {child : PAddr}

private theorem stackBounds {q : PAddr} {k : Nat} (h : Track.Published (Track.region b) m)
    (edit : Writes m n q k) (low : q.toNat + k ≤ initRoPA.toNat) :
    Track.Published (Track.region b) n :=
  ⟨edit.keep h.beginAt (.inl (Nat.le_trans low (by decide +kernel))),
   edit.keep h.endAt (.inl (Nat.le_trans low (by decide +kernel)))⟩

private theorem highBounds {q : PAddr} {k : Nat} (p : Plan b) (frame : Slot.Frame b child)
    (h : Track.Published (Track.region b) m) (edit : Writes m n q k)
    (lo : (Slot.pa b child 0).toNat ≤ q.toNat) : Track.Published (Track.region b) n := by
  have high := Nat.le_trans (frame.afterDataAt p 0 (by decide)) lo
  exact ⟨edit.keep h.beginAt (.inr (Nat.le_trans (by decide +kernel) high)),
    edit.keep h.endAt (.inr (Nat.le_trans (by decide +kernel) high))⟩

theorem Published.tracked (h : Published img b s z r a word) (p : Plan b) :
    Track.Published (Track.region b) z.mem := by
  obtain ⟨_,_,t,_,_,_,hit,_,packed,input,store,_,back⟩ := h.trace
  obtain ⟨_,_,_,_,_,served⟩ := hit.pick
  have frame := served.input.frame
  have keep : Track.Published (Track.region b) t.mem := by
    obtain ⟨_,step,encoded⟩ := packed.trace
    obtain ⟨_,_,claim,lock,_⟩ := step.trace
    obtain ⟨_,one,two⟩ := claim.writes
    obtain ⟨_,four,five⟩ := encoded.writes
    exact AllocEntry.Success.preserveClaim (P := Track.Published (Track.region b))
      p callRoom (by decide +kernel) frame one two lock.writes four five
      served.rest.bounds (fun bounds edit low => stackBounds bounds edit low)
      (fun bounds edit lo _ => highBounds p frame bounds edit lo)
  obtain ⟨_,copy,inc⟩ := store.writes
  rw [back.mem]
  exact highBounds p input.valid (stackBounds keep copy (by decide +kernel)) inc (Nat.le_refl _)

theorem Exit.tracked (h : Exit img b t r a word) (p : Plan b) :
    Track.Published (Track.region b) t.mem ∧ RootSlot t.mem a := by
  obtain ⟨_,before,out⟩ := h.trace
  split at out
  · subst t
    exact ⟨before.state.stock.pages.bounds,before.cursor.rootSlot⟩
  obtain ⟨y,resume,ready⟩ := out.ready
  obtain ⟨_,_,_,pub,step,check,call⟩ := resume.trace
  obtain ⟨_,level,guard⟩ := step.writes
  have keep : Track.Published (Track.region b) y.mem := by
    rw [call.mem.trans check.mem]
    exact stackBounds (stackBounds (pub.tracked p) level (by decide +kernel)) guard (by decide +kernel)
  have hi := ready.descriptor.frame.afterDataAt p 0 (by decide)
  have slot : RootSlot y.mem a := by
    rw [call.mem.trans check.mem]
    exact (pub.cursor.rootSlot.after level).after guard
  exact ⟨⟨ready.keeps.headers keep.beginAt (by decide +kernel) (.inr (Nat.le_trans (by decide +kernel) hi)),
    ready.keeps.headers keep.endAt (by decide +kernel) (.inr (Nat.le_trans (by decide +kernel) hi))⟩,
    ready.keeps.cursor slot (by decide +kernel)⟩

end M0.Runtime.Kspace.Table.Boot.Linear.Fill
