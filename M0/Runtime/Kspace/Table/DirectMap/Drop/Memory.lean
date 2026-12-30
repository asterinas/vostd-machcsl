import M0.Runtime.Kspace.Table.DirectMap.Drop.Spec

/-! The inactive guards initially have zero tags. Their stores still
execute but rewriting the same bytes preserves the visible memory.
The spill and the active tag occupy disjoint slots in the boot stack. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Drop
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Cursor.New
open PadIntegral (Read)
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {s t u : State} {a limit ra : PAddr} {d i : Nat} {m n : Memory}

open Pool.Transfer

theorem putBack {q k} {x : BitVec (8*k)} (h : Report.Word m q k x) :
    put q k x m = m := by
  induction m with
  | nil => rfl
  | cons f m ih =>
    rw [put]
    split
    · rename_i hit
      rw [←(head_word hit).mp h,Span.set,Span.read,Early.write_same]
    · rename_i miss
      rw [ih ((cons_word miss).mp h)]

theorem selectedBound (limit : PAddr) : 0 < Pack.selected limit ∧ Pack.selected limit < 4 := by
  unfold Pack.selected
  split <;> decide

theorem spillSlot (room : Cursor.Room d) (depth : 16 ≤ d) :
    Slots.valid (saved d) ∧ (physical (saved d)).toNat = initStackPA.toNat + (d-8) := by
  have := room.aligned
  have := room.upper
  rw [saved,show Stack.addr d + (-8) = Stack.addr (d-8) from Stack.minus (n := 8) (by omega)]
  exact Slots.slot _ (by omega) (by omega)

theorem tagPosition (room : Cursor.Room d) (hi : i < 4) :
    (physical (tag d i)).toNat = initStackPA.toNat + (d + (48 + 16 * i)) := by
  have addr : tag d i = Stack.addr d + BitVec.ofNat 64 (48 + 16 * i) := by
    rw [tag,base,BitVec.ofNat_add,BitVec.add_assoc]
    rfl
  rw [addr]
  exact (room.slot _ (by omega) (by omega)).2

def spilled (s : State) (d : Nat) : State :=
  ⟨s.regs.set 2 (Stack.addr d + (-16)),put (physical (saved d)) 8 (s.regs.get 1) s.mem⟩

def tagAddr (d : Nat) (limit : PAddr) := tag d (Pack.selected limit)
def taken (m : Memory) (d : Nat) (limit : PAddr) :=
  put (physical (tagAddr d limit)) 8 0 m

theorem spillWrites (s : State) (d : Nat) :
    Writes s.mem (spilled s d).mem (physical (saved d)) 8 :=
  Writes.store s.mem _ 8 (s.regs.get 1)

theorem tagWrites (m : Memory) (d : Nat) (limit : PAddr) :
    Writes m (taken m d limit) (physical (tagAddr d limit)) 8 :=
  Writes.store m _ 8 0

variable {va : PAddr}

theorem afterSpill (room : Cursor.Room d) (depth : 16 ≤ d)
    (obj : Cursor.New.Return.Object s.mem a limit d (base d) va) :
    Cursor.New.Return.Object (spilled s d).mem a limit d (base d) va := by
  apply objectKeep room obj (spillWrites s d)
  have hi : (physical (Stack.addr d + 48)).toNat = initStackPA.toNat + (d+48) := (room.slot 48).2
  exact .inl (by rw [hi,(spillSlot room depth).2]; omega)

theorem activeTag (obj : Cursor.New.Return.Object m a limit d (base d) va) :
    Read imageBank m (tagAddr d limit) 8 1 := by
  have old := obj.tag _ (selectedBound limit).2
  rw [Pack.active,ite_eq_left rfl] at old
  exact old

theorem emptyTags (room : Cursor.Room d)
    (obj : Cursor.New.Return.Object m a limit d (base d) va) :
    ∀ i < 4, Read imageBank (taken m d limit) (tag d i) 8 0 := by
  intro i hi
  by_cases active : i = Pack.selected limit
  · subst i
    have old := activeTag obj
    exact ⟨old.1,same ⟨_,old.2⟩ 0⟩
  have old := obj.tag i hi
  rw [Pack.active,ite_eq_right active] at old
  refine ⟨old.1,(tagWrites m d limit).keep old.2 ?_⟩
  unfold apart tagAddr
  rw [tagPosition room hi,tagPosition room (selectedBound limit).2]
  omega

theorem savedLink (h : Ready s d a limit) :
    Read imageBank (taken (spilled s d).mem d limit) (saved d) 8 (s.regs.get 1) := by
  obtain ⟨slot,pos⟩ := spillSlot h.room h.depth
  have link := same (h.space slot.2) (s.regs.get 1)
  refine ⟨slot.1,(tagWrites (spilled s d).mem d limit).keep link (.inr ?_)⟩
  rw [pos,tagAddr,tagPosition h.room (selectedBound limit).2]
  omega

theorem stackEdits (room : Cursor.Room d) (depth : 16 ≤ d) (s : State) (limit : PAddr) :
    Writes s.mem (taken (spilled s d).mem d limit) initStackPA initStackSize := by
  have lo := (spillSlot room depth).2
  have hi := tagPosition room (selectedBound limit).2
  have := room.upper
  have := (selectedBound limit).2
  exact ((spillWrites s d).widen (by omega) (by omega)).trans
    ((tagWrites _ _ limit).widen (by unfold tagAddr; omega) (by unfold tagAddr; omega))

end M0.Runtime.Kspace.Table.DirectMap.Drop
