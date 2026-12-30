import M0.Runtime.Kspace.Table.DirectMap.Enter.Spec
import M0.Runtime.Metadata.Spills

/-! The mapping callee saves twelve registers and leaves the lower
64 bytes for its temporaries. The caller retains the entire cursor. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Enter
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open PadIntegral (Read)
open Cursor.Dfs.Start (Depth)
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

variable {s t u : State} {d : Nat} {a limit : PAddr} {l : Depth} {m n : Memory}

open private byte from M0.Runtime.Kspace.Pool.Transfer.Global.Layout

def pushed (s : State) (d : Nat) : State :=
  let r := s.regs.set 2 (sp d)
  ⟨r,install s.mem (assignments r slots)⟩

theorem Fields.keep {pa q : PAddr} {live : Page} {guard : Depth} {k : Nat}
    (fields : Fields m d limit pa live guard) (room : Cursor.Room d)
    (edit : Writes m n q k) (low : q.toNat + k ≤ initStackPA.toNat + (d + 48)) :
    Fields n d limit pa live guard := by
  have send (off : Nat) {w : Nat} {x : BitVec (8*w)}
      (before : Read imageBank m (Stack.addr d + 48 + BitVec.ofNat 64 off) w x)
      (small : off ≤ 105 := by decide) :
      Read imageBank n (Stack.addr d + 48 + BitVec.ofNat 64 off) w x := by
    have := room.upper
    have pos := (byte (d + 48 + off) (by omega)).2.2
    rw [← Stack.plus,← Stack.plus] at pos
    exact ⟨before.1,edit.keep before.2 (.inl (by erw [pos]; omega))⟩
  exact ⟨send 80 fields.start,send 96 fields.stop,send 104 fields.level,send 105 fields.current⟩

variable {pa : PAddr} {page live : Page} {guard : Depth}

section
variable (h : ReadyFor s d limit pa page live guard)
include h

theorem ReadyFor.area : Slots.Area (d-160) 64 96 slots := by
  have := h.depth
  have := h.room.upper
  have := h.room.aligned
  exact Slots.area _ _ _ _ (by omega) (by omega) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

theorem ReadyFor.origin : Slots.valid (sp d) ∧
    (physical (sp d)).toNat + 160 = initStackPA.toNat + d := by
  have := h.depth
  have := h.room.upper
  have := h.room.aligned
  obtain ⟨ok,offset⟩ := Slots.slot (d-160) (by omega) (by omega)
  exact ⟨ok,by rw [sp,offset]; omega⟩

theorem ReadyFor.requestAfter (edits : Writes s.mem m (physical (sp d)) 160) :
    Request m d limit pa page := by
  have keep (off : Nat) {n : Nat} {x : BitVec (8*n)}
      (w : Read imageBank s.mem (Stack.addr d + BitVec.ofNat 64 off) n x)
      (small : off ≤ 216 := by decide) :
      Read imageBank m (Stack.addr d + BitVec.ofNat 64 off) n x := by
    have := h.room.upper
    have pos := (byte (d+off) (by omega)).2.2
    rw [← Stack.plus] at pos
    exact ⟨w.1,edits.keep w.2 (.inl (by rw [pos,h.origin.2]; omega))⟩
  exact ⟨keep 208 h.request.present,keep 209 h.request.level,keep 210 h.request.flags,
    keep 212 h.request.kind,keep 216 h.request.address⟩

theorem ReadyFor.fieldsAfter (edits : Writes s.mem m (physical (sp d)) 160) :
    Fields m d limit pa live guard :=
  h.fields.keep h.room edits (by rw [h.origin.2]; omega)

theorem ReadyFor.pushEdits : Writes s.mem (pushed s d).mem (physical (sp d + 64)) 96 :=
  StackStores.footprint _ (assignments (s.regs.set 2 (sp d)) slots) _ _ h.area.bounds

theorem ReadyFor.pushFrameEdits : Writes s.mem (pushed s d).mem (physical (sp d)) 160 := by
  have pos : (physical (sp d + 64)).toNat = initStackPA.toNat + (d-160+64) := h.area.start
  have := h.origin.2
  have := h.depth
  exact h.pushEdits.widen (by omega) (by omega)

theorem ReadyFor.saved (edits : Writes (pushed s d).mem m (physical (sp d)) 8) :
    Saved d s.regs m := by
  have all := StackStores.spill s.regs (sp d) slots h.space h.area.ready h.area.apart
    (by decide +kernel)
  intro c hit
  have w := all c hit
  have lower : (physical (sp d + 64)).toNat ≤ (physical (sp d + c.2.signExtend 64)).toNat :=
    (of_decide_eq_true (List.all_eq_true.mp h.area.bounds _ (List.mem_map_of_mem hit))).1
  have pos : (physical (sp d + 64)).toNat = initStackPA.toNat + (d-160+64) := h.area.start
  have := h.origin.2
  exact ⟨w.1,edits.keep w.2 (.inl (by omega))⟩

theorem pushRunFor :
    Early.run entry s (pushFrame ++ save) imageBank = some (rangePC,pushed s d) := by
  have adj : s.regs.get 2 + (-BitVec.ofNat 12 160).signExtend 64 = sp d := by
    rw [h.stack,show (-BitVec.ofNat 12 160).signExtend 64 = -BitVec.ofNat 64 160 by decide +kernel]
    exact Stack.minus h.depth
  have cells := StackStores.ready (assignments (s.regs.set 2 (sp d)) slots) h.space h.area.ready
  apply Instruction.link (ops :=
    ⟨entry,savePC,.core (.simple (.addi 2 2 (-160)))⟩ :: (storeOps savePC slots ++ [])) (by kernel_rfl)
  erw [PadIntegral.adjust (sp d) adj,Borrow.push cells]
  rfl

end

variable (h : Ready s a d limit pa page)
include h

theorem Ready.area : Slots.Area (d-160) 64 96 slots :=
  h.toReadyFor.area

theorem Ready.origin : Slots.valid (sp d) ∧
    (physical (sp d)).toNat + 160 = initStackPA.toNat + d :=
  h.toReadyFor.origin

theorem Ready.requestAfter (edits : Writes s.mem m (physical (sp d)) 160) :
    Request m d limit pa page :=
  h.toReadyFor.requestAfter edits

theorem Ready.objectAfter (edits : Writes s.mem m (physical (sp d)) 160) :
    Cursor.New.Return.Object m a limit d (Stack.addr d + 48) (direct pa) := by
  apply objectKeep h.room h.object edits
  have pos : (physical (Stack.addr d + 48)).toNat = initStackPA.toNat + (d+48) :=
    (h.room.slot 48).2
  exact .inl (by rw [pos,h.origin.2]; omega)

theorem Ready.pushEdits : Writes s.mem (pushed s d).mem (physical (sp d + 64)) 96 :=
  h.toReadyFor.pushEdits

theorem Ready.pushFrameEdits : Writes s.mem (pushed s d).mem (physical (sp d)) 160 :=
  h.toReadyFor.pushFrameEdits

theorem Ready.saved (edits : Writes (pushed s d).mem m (physical (sp d)) 8) :
    Saved d s.regs m :=
  h.toReadyFor.saved edits

theorem pushRun :
    Early.run entry s (pushFrame ++ save) imageBank = some (rangePC,pushed s d) :=
  pushRunFor h.toReadyFor

end M0.Runtime.Kspace.Table.DirectMap.Enter
