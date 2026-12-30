import M0.Runtime.FrameAllocator.Insertion.Stack
import M0.Runtime.FrameAllocator.Enlist.Spec
import M0.Runtime.Metadata.Fill.Write

/-! A descriptor released by the other pool need not have zero
payload. The compare-exchange only checks the reference sentinel,
and the stores overwrite the links, order and vtable before publish. -/
namespace M0.Runtime.FrameAllocator.Insertion.Activate
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow
open Enlist (table Post)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

structure Ready (b : BootConfig) (s : State) (lo : PAddr) (k : Nat) : Prop where
  frame : Slot.Frame b lo
  cell : Released b s.mem lo
  cursor : s.regs.get 9 = Unused.cursor lo
  addr : s.regs.get 11 = Slot.va lo 5
  unused : s.regs.get 12 = -1
  order : s.regs.get 18 = BitVec.ofNat 64 k

def write (b : BootConfig) (lo : PAddr) (j : Nat) (x : PAddr) (s : State) : State :=
  ⟨s.regs,put (Slot.pa b lo j) 8 x s.mem⟩

def claimed (b : BootConfig) (s : State) (lo : PAddr) : State :=
  write b lo 5 0 ((s.set 10 (-1)).set 13 0)

def prepared (upper : PAddr) (s : State) := ((s.set 24 0).set 10 upper).set 10 table

def linked (upper : PAddr) (b : BootConfig) (s : State) (lo : PAddr) (k : Nat) : State :=
  let t := prepared upper (claimed b s lo)
  let t := write b lo 1 0 (write b lo 0 0 t)
  write b lo 6 table (write b lo 2 (BitVec.ofNat 64 k) t)

def done (upper : PAddr) (b : BootConfig) (s : State) (lo : PAddr) (k : Nat) : State :=
  let t := (linked upper b s lo k).set 10 (-2)
  (write b lo 5 (-2) t).set 8 (s.regs.get 27)


variable {b : BootConfig} {s t : State} {lo : PAddr} {k : Nat}

theorem Ready.address (h : Ready b s lo k) (j : Nat) (off : BitVec 12)
    (eq : off.signExtend 64 = BitVec.ofNat 64 (8*j) := by decide +kernel) :
    s.regs.get 9 + off.signExtend 64 = Slot.va lo j := by
  rw [h.cursor,eq]
  rfl

/-- All six writes are within the descriptor's first 56 bytes. The
    list ID in word 7 is still the one established at boot. -/
theorem footprint (upper : PAddr) (p : Plan b) (h : Ready b s lo k) :
    Writes s.mem (done upper b s lo k).mem (Slot.pa b lo 0) 56 := by
  have step (m : Memory) (j : Nat) (x : PAddr) (hj : j < 7) :
      Writes m (put (Slot.pa b lo j) 8 x m) (Slot.pa b lo 0) 56 := by
    have left := h.frame.pa_eq p 0 (by decide)
    have right := h.frame.pa_eq p j (by omega)
    exact (Writes.store _ _ _ _).widen (by omega) (by omega)
  exact (((((step s.mem 5 0 (by decide)).trans (step _ 0 0 (by decide))).trans
    (step _ 1 0 (by decide))).trans (step _ 2 (BitVec.ofNat 64 k) (by decide))).trans
    (step _ 6 table (by decide))).trans (step _ 5 (-2) (by decide))

theorem apartSlots (p : Plan b) (frame : Slot.Frame b lo) (i j : Nat)
    (hi : i < 8 := by decide) (hj : j < 8 := by decide) (ne : i ≠ j := by decide) :
    apart (Slot.pa b lo i) 8 (Slot.pa b lo j) 8 := by
  rw [apart,frame.pa_eq p i hi,frame.pa_eq p j hj]
  omega

theorem post (upper : PAddr) (p : Plan b) (h : Ready b s lo k) : Post b s (done upper b s lo k) lo k := by
  have writes := footprint upper p h
  have skip : apart (Slot.pa b lo 0) 56 (Slot.pa b lo 7) 8 :=
    .inl (by rw [h.frame.pa_eq p 0 (by decide),h.frame.pa_eq p 7 (by decide)])
  have base := (h.cell.has 0).put (Slot.pa b lo 5) 8 0
  have prior := ((h.cell.has 1).put (Slot.pa b lo 5) 8 0).put (Slot.pa b lo 0) 8 0
  have orderSlot := (((h.cell.has 2).put (Slot.pa b lo 5) 8 0).put
    (Slot.pa b lo 0) 8 0).put (Slot.pa b lo 1) 8 0
  have refSlot : Has s.mem (Slot.pa b lo 5) 8 := ⟨_,h.cell.unused⟩
  refine ⟨rfl,rfl,?_,⟨?_,?_,?_,writes.keep (h.cell.unlinked) skip,?_,?_⟩,writes⟩
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hi
    simp only [done,linked,prepared,claimed,write,Early.State.set,RegMap.get,RegMap.set,
      ite_eq_right hi.1,ite_eq_right hi.2.1,ite_eq_right hi.2.2.1,ite_eq_right hi.2.2.2]
  · exact other (other (other (other (same base 0) (apartSlots p h.frame 1 0) 0)
      (apartSlots p h.frame 2 0) (BitVec.ofNat 64 k)) (apartSlots p h.frame 6 0) table)
      (apartSlots p h.frame 5 0) (-2)
  · exact other (other (other (same prior 0) (apartSlots p h.frame 2 1) (BitVec.ofNat 64 k))
      (apartSlots p h.frame 6 1) table) (apartSlots p h.frame 5 1) (-2)
  · exact other (other (same orderSlot (BitVec.ofNat 64 k)) (apartSlots p h.frame 6 2) table)
      (apartSlots p h.frame 5 2) (-2)
  · refine same ?_ (-2)
    repeat' apply Has.put
    exact refSlot
  · refine other (same ?_ table) (apartSlots p h.frame 5 6) (-2)
    repeat' apply Has.put
    exact h.cell.has 6


end M0.Runtime.FrameAllocator.Insertion.Activate
