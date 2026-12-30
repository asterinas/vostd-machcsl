import M0.Runtime.Kspace.Table.AllocEntry.Success.Spec

/-! Close the call boundary independently of how the frame allocator
satisfied the request. Every saved register and parent entry is recovered
from the actual spill writes followed by the allocator's frame rule. -/
namespace M0.Runtime.Kspace.Table.AllocEntry.Success
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

variable {b : BootConfig} {s t u : State} {root a value : PAddr} {d i : Nat}
    {l : BitVec 8} {n : BitVec 16} {m z : Memory} {q : PAddr} {width : Nat}

theorem stackBound (room : Room d) :
    (physical (top d)).toNat + 32 ≤ initStackPA.toNat + initStackSize := by
  have first := room.base
  have pos := room.pastSpills
  have cap := room.upper
  omega

theorem spillBounds (room : Room d) {x} (hit : x ∈ slots) :
    (spill d).toNat ≤ (physical (Stack.addr d + x.2.signExtend 64)).toNat ∧
    (physical (Stack.addr d + x.2.signExtend 64)).toNat + 8 ≤ (physical (top d)).toNat := by
  rw [← room.pastSpills]
  obtain ⟨lo,hi⟩ := of_decide_eq_true
    (List.all_eq_true.mp room.area.bounds _ (List.mem_map_of_mem hit))
  unfold spill
  rw [← Stack.plus]
  exact ⟨lo,hi⟩

theorem Preserved.saved (h : Preserved b root d m z) (r : Room d)
    (old : Saved s.regs d m) : Saved s.regs d z := by
  intro x hx
  have bound := stackBound r
  obtain ⟨lo,hi⟩ := spillBounds r hx
  exact ⟨(old x hx).1,h.keep (old x hx).2 (.inl ⟨lo,by omega⟩)⟩

theorem heldOfProtected (room : Room d) (ok : Protected b root d q width) :
    Held b root d q width := by
  have pos := room.pastSpills
  unfold Protected at ok
  unfold Held
  rcases ok with stack|desc|cpu
  · exact .inl ⟨by omega,stack.2⟩
  · exact .inr (.inl ⟨by omega,desc.2⟩)
  exact .inr (.inr cpu)

theorem apartSpill (p : Plan b) (room : Room d) (rootFrame : Slot.Frame b root)
    (ok : Protected b root d q width) : apart (spill d) 72 q width := by
  have pos := room.pastSpills
  have bound := room.endBound
  have high := rootFrame.afterDataAt p 0 (by decide)
  have between : initStackPA.toNat + initStackSize ≤ (physical KA.preemptInfo).toNat ∧
      (physical KA.preemptInfo).toNat + 4 ≤ M0.Runtime.Input.Tail.apPA.toNat := by decide +kernel
  apply Or.inl
  rcases ok with stack|desc|⟨rfl,rfl⟩ <;> omega

theorem resume (p : Plan b) (ready : Ready b s root d i value l) (called : Called s u d l)
    (input : Claimed.Input b t a d l) (cnt : Word s.mem (Slot.pa b root 0) 2 n)
    (restore : Restored u.regs t.regs) (preserved : Preserved b root d u.mem t.mem)
    (rootRegion : Memset.Region b.ram root 4096) (childRegion : Memset.Region b.ram a 4096)
    (diff : a ≠ root) (lower : 16 ≤ d) : Input b s t root a d i l n := by
  have r := ready.room
  have high := ready.frame.afterDataAt p 0 (by decide)
  have outside : initStackPA.toNat + initStackSize ≤ M0.Runtime.Input.Tail.apPA.toNat := by decide +kernel
  have endp := r.endBound
  have pos := r.pastSpills
  have cap := stackBound r
  have last := r.frame.third
  have before := words ready called.writes
  have levelAt : (Slot.pa b root 0 + 3).toNat = (Slot.pa b root 0).toNat + 3 :=
    Slot.fieldNat (i := 3) (ready.frame.paAligned p 0 (by decide)) (by decide)
  refine ⟨input,ready.frame,rootRegion,childRegion,diff,lower,ready.input.bound,ready.input.stack,
    (restore 8 (by decide)).trans called.arg,(restore 20 (by decide)).trans called.parent,?_,
    preserved.saved r called.saved,
    ⟨before.1.1,preserved.keep before.1.2 (.inl ⟨by omega,by omega⟩)⟩,
    ⟨before.2.2.2.1,preserved.keep before.2.2.2.2 (.inl ⟨by omega,by omega⟩)⟩,
    preserved.keep (called.writes.keep cnt (.inl (by omega)))
      (.inr (.inl ⟨Nat.le_refl _,by omega⟩)),
    preserved.keep (called.writes.keep ready.level (.inl (by omega)))
      (.inr (.inl ⟨by omega,by omega⟩)),
    called.writes.toShape.trans preserved.toShape,?_⟩
  · intro k hk
    have inRegs : ∀ j ∈ ([3,24,25,26,27] : List (BitVec 5)),
        j ∈ [1,2,3,8,9,18,19,20,21,22,23,24,25,26,27] := by decide +kernel
    exact (restore k (inRegs k hk)).trans (called.upper k hk)
  intro q len x word safe
  exact preserved.keep (called.writes.keep word (apartSpill p r ready.frame safe))
    (heldOfProtected r safe)

end M0.Runtime.Kspace.Table.AllocEntry.Success
