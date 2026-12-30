import M0.Runtime.Kspace.Table.Claim.Spec
import M0.Runtime.Metadata.Borrow.Segment.Subword
import M0.Runtime.Allocation.Space

/-! Byte-accurate effects of the descriptor claim. In particular, the
two high bytes of the first doubleword are padding. No initial value
is required there and no store in this function clears them. -/
namespace M0.Runtime.Kspace.Table.Claim
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

variable {s t u v : State} {a dst ra : PAddr} {b : BootConfig} {m n : Memory}

def casMem (b : BootConfig) (s : State) (a : PAddr) :=
  put (Slot.pa b a 5) 8 0 s.mem
def dataMem (b : BootConfig) (s : State) (a : PAddr) :=
  put (Slot.pa b a 0) 4 (first s) (casMem b s a)
def flagMem (b : BootConfig) (s : State) (a : PAddr) :=
  put (flag b a) 2 (last s) (dataMem b s a)
def tableMem (b : BootConfig) (s : State) (a : PAddr) :=
  put (Slot.pa b a 6) 8 method (flagMem b s a)
def written (b : BootConfig) (s : State) (a : PAddr) :=
  put (Slot.pa b a 5) 8 1 (tableMem b s a)

theorem flagPos (p : Plan b) (f : Slot.Frame b a) :
    (flag b a).toNat = (Slot.pa b a 0).toNat + 4 :=
  Slot.fieldNat (i := 4) (f.paAligned p _ (by decide)) (by decide)

theorem flagSpace (p : Plan b) (f : Slot.Frame b a) (old : Has m (Slot.pa b a 0) 8) :
    Has m (flag b a) 4 := by
  obtain ⟨_,word⟩ := old
  refine hasInside (View.required word) ?_
  have start := flagPos p f
  simp only [View.Interval.inside]
  omega

theorem position (p : Plan b) (f : Slot.Frame b a) (j : Nat) (hj : j < 8 := by decide) :
    (Slot.pa b a j).toNat = (Slot.pa b a 0).toNat + 8*j := by
  rw [f.pa_eq p j hj,f.pa_eq p 0 (by decide),Nat.mul_zero,Nat.add_zero]

theorem edits (p : Plan b) (f : Slot.Frame b a) (s : State) :
    Writes s.mem (written b s a) (Slot.pa b a 0) 56 := by
  have flagAt := flagPos p f
  have fifth := position p f 5
  have sixth := position p f 6
  have e := Writes.store s.mem (Slot.pa b a 5) 8 0
  have d := Writes.store (casMem b s a) (Slot.pa b a 0) 4 (first s)
  have l := Writes.store (dataMem b s a) (flag b a) 2 (last s)
  have t := Writes.store (flagMem b s a) (Slot.pa b a 6) 8 method
  have c := Writes.store (tableMem b s a) (Slot.pa b a 5) 8 1
  exact ((((e.widen (by omega) (by omega)).trans (d.widen (by omega) (by omega))).trans
    (l.widen (by omega) (by omega))).trans (t.widen (by omega) (by omega))).trans
    (c.widen (by omega) (by omega))

theorem cells (p : Plan b) (h : Ready b s a dst) : Published b (written b s a) a s := by
  have flagAt := flagPos p h.frame
  have fifth := position p h.frame 5
  have sixth := position p h.frame 6
  have seventh := position p h.frame 7
  have edit := edits p h.frame s
  have data : Has (casMem b s a) (Slot.pa b a 0) 4 :=
    Segment.narrow ((h.free.has 0).put _ _ _) (by decide)
  have lock : Has (dataMem b s a) (flag b a) 4 :=
    flagSpace p h.frame (((h.free.has 0).put _ _ _).put _ _ _)
  have vtable : Has (flagMem b s a) (Slot.pa b a 6) 8 :=
    ((((h.free.has 6).put _ _ _).put _ _ _).put _ _ _)
  have ref : Has (tableMem b s a) (Slot.pa b a 5) 8 :=
    (((((show Has s.mem (Slot.pa b a 5) 8 from ⟨_,h.free.unused⟩).put _ _ _).put _ _ _).put _ _ _).put _ _ _)
  have putFlags := Writes.store (dataMem b s a) (flag b a) 2 (last s)
  have putMethod := Writes.store (flagMem b s a) (Slot.pa b a 6) 8 method
  have putCount := Writes.store (tableMem b s a) (Slot.pa b a 5) 8 1
  have valid : Has (dataMem b s a) (flag b a) 2 := Segment.narrow lock (by decide)
  refine ⟨putCount.keep (putMethod.keep (putFlags.keep (same data _) ?_) ?_) ?_,
    putCount.keep (putMethod.keep (same valid _) ?_) ?_,
    edit.has (flagSpace p h.frame (h.free.has 0)),putCount.keep (same vtable _) ?_,
    same ref _,edit.keep h.free.unlinked ?_⟩ <;> unfold apart <;> omega

theorem Published.keep (h : Published b m a s) (p : Plan b) (frame : Slot.Frame b a)
    {k : Nat} (store : Writes m n dst k) (low : dst.toNat + k ≤ Input.Tail.apPA.toNat) :
    Published b n a s := by
  have high (j) (hj : j < 8 := by decide) := Nat.le_trans low (frame.afterDataAt p j hj)
  refine ⟨store.keep h.data (.inl (high 0)),store.keep h.flags (.inl ?_),store.has h.lock,
    store.keep h.table (.inl (high 6)),store.keep h.count (.inl (high 5)),
    store.keep h.unlinked (.inl (high 7))⟩
  rw [flagPos p frame]
  exact Nat.le_trans (high 0) (Nat.le_add_right _ _)

end M0.Runtime.Kspace.Table.Claim
