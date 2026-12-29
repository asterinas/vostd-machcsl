import M0.Runtime.FrameAllocator.Drain.Coverage

/-! Preserve all doublewords of frames that never head a free
block. The predecessor update is safe because a reserved frame
does not have a list ID. Interior free pages keep their unused
descriptor even though their bytes belong to a larger block. -/
namespace M0.Runtime.FrameAllocator.Drain
open MachCSL M0.Early Allocation Metadata Metadata.Borrow Pools
open M0.Regions.Normalize
open Schedule (Job)
open Advance (value schedule)
open Lists (Model Block)

set_option maxRecDepth 65536
set_option maxHeartbeats 1700000

variable {b : BootConfig} {c : Cursors} {r : FreeRAM}
    {xs : List Job} {job : Job} {x y : Block} {a : PAddr}
open Report (Word)

variable {img : Image} {root : RegMap} {s t : State} {model : Model}

theorem Step.Post.descriptor (h : Post b c job xs root model s t)
    (p : Plan b) (frame : Slot.Frame b a) (clear : Word s.mem (Slot.pa b a 7) 8 0)
    (outside : ∀ k, (⟨a,k⟩ : Block) ∉ portion b c job) : Lists.Copy b s.mem t.mem a := by
  obtain ⟨_,u,v,_,loop,release,it⟩ := h.trace
  have interval : Lists.Copy b s.mem u.mem a := loop.computed.1.descriptor frame clear outside
  obtain ⟨mid,publish,release⟩ := release.writes
  have size : Lists.Copy b u.mem mid a := Lists.Copy.via p frame publish
  have unlock : Lists.Copy b mid v.mem a := Lists.Copy.via p frame release
  have advance : Lists.Copy b v.mem t.mem a := Lists.Copy.via p frame it.edit.broad
  exact fun {_ _} w ok => advance (unlock (size (interval w ok) ok) ok) ok

theorem Trace.descriptor (h : Trace b img c root job xs model s t)
    (p : Plan b) (frame : Slot.Frame b a) (clear : Word s.mem (Slot.pa b a 7) 8 0)
    (outside : ∀ k, (⟨a,k⟩ : Block) ∉ blocks b c (job::xs)) : Lists.Copy b s.mem t.mem a := by
  induction h with
  | last step =>
    apply step.descriptor p frame clear
    exact fun k hit => outside k (List.mem_flatMap.mpr ⟨_,List.mem_cons_self,hit⟩)
  | @more i j ys model s t u v q step charge tail ih =>
    have first : Lists.Copy b s.mem u.mem a := step.descriptor p frame clear
      (fun k hit => outside k (List.mem_flatMap.mpr ⟨_,List.mem_cons_self,hit⟩))
    have nextCall : Lists.Copy b s.mem q.mem a :=
      fun {_ _} w ok => charge.descriptor p frame (first w ok) ok
    have rest : Lists.Copy b q.mem t.mem a := by
      apply ih (nextCall clear (by decide))
      intro k hit
      obtain ⟨z,mem,span⟩ := List.mem_flatMap.mp hit
      exact outside k (List.mem_flatMap.mpr ⟨z,List.mem_cons_of_mem _ mem,span⟩)
    exact fun {_ _} w ok => rest (nextCall w ok) ok

def notHead (b : BootConfig) (c : Cursors) (a : PAddr) : Prop :=
  ∀ k, (⟨a,k⟩ : Block) ∉ blocks b c (schedule b c)

theorem unchanged (p : Plan b) (supply : Captured.Supply b c r)
    (h : Complete b img c root s t) (state : Mark.Classified b c s.mem)
    (frame : Slot.Frame b a) (outside : notHead b c a) : Lists.Copy b s.mem t.mem a := by
  apply h.descriptor p frame (state.side frame 7 (by decide) (by decide) (by decide))
  rw [schedule_eq p supply]
  exact outside

theorem reserved (p : Plan b) (supply : Captured.Supply b c r)
    (cov : Descriptor.covered b) (frame : Slot.Frame b a) (used : ¬Mark.Unclaimed b c a) :
    notHead b c a := by
  intro k hit
  have own := (⟨a,k⟩ : Block).lt
  exact used ((coverage p supply cov frame).mpr ⟨_,hit,Nat.le_refl _,own⟩)

theorem preserved (p : Plan b) (supply : Captured.Supply b c r)
    (cov : Descriptor.covered b) (h : Complete b img c root s t)
    (state : Mark.Classified b c s.mem) (frame : Slot.Frame b a) {kind : Metadata.SegmentKind}
    (used : Mark.role b c a = some kind) :
    Metadata.Fill.OwnedAt b t.mem a kind.vtable := by
  have claimed : ¬Mark.Unclaimed b c a := by
    intro free
    have none := (state.usable frame).mpr free
    rw [used] at none
    contradiction
  exact Lists.Copy.owned (unchanged p supply h state frame (reserved p supply cov frame claimed))
    ((state.owned frame _).mpr used)

end M0.Runtime.FrameAllocator.Drain
