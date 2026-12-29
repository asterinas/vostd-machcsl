import M0.Runtime.Metadata.Fill.Spec

/-! The LR/SC loop writes zero in the reference word. Publishing the
vtable data first and the reference word last touches exactly the two
adjacent descriptor slots at offsets 40 and 48. -/
namespace M0.Runtime.Metadata.Fill
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Borrow
open Claim (Kind)

set_option maxRecDepth 65536
set_option maxHeartbeats 1700000

variable {q : SegmentKind} {s : State} {k : Kind} {b : BootConfig} {a : PAddr}

def reserved (k : Kind) (b : BootConfig) (s : State) (a : PAddr) : State :=
  ⟨claimed k s.regs,put (Slot.pa b a 5) 8 0 s.mem⟩

def loaded (q : SegmentKind) (k : Kind) (b : BootConfig) (s : State) (a : PAddr) : State :=
  ⟨resultAt q k s.regs,(reserved k b s a).mem⟩

def written (q : SegmentKind) (k : Kind) (b : BootConfig) (s : State) (a : PAddr) : State :=
  ⟨resultAt q k s.regs,put (Slot.pa b a 6) 8 q.vtable (loaded q k b s a).mem⟩

def done (q : SegmentKind) (k : Kind) (b : BootConfig) (s : State) (a : PAddr) : State :=
  ⟨resultAt q k s.regs,put (Slot.pa b a 5) 8 1 (written q k b s a).mem⟩

theorem prepareRun (q : SegmentKind) (k : Kind) (s : State) :
    Early.run (Claim.exitPCAt q k) s (prepareAt q k) imageBank =
      some (dataPCAt q k,⟨prepared q s.regs k,s.mem⟩) := by
  cases k
  · let r := s.regs.set 17 (PcRel.upper (Claim.exitPCAt q .first) q.vtable)
    have step : Early.run (Claim.exitPCAt q .first) s (prepareAt q .first) imageBank =
        some (dataPCAt q .first,⟨((r.set 16 1).set 17 q.vtable).set 29 increment,s.mem⟩) :=
      by unfold r; cases q <;> kernel_rfl
    unfold r at step
    rw [RegMap.set_comm _ 17 16 _ _ (by decide),RegMap.set_set_same] at step
    exact step
  rfl

theorem releaseRun (q : SegmentKind) (k : Kind) (s : State) :
    Early.run (dataPCAt q k+4) s (fenceAt q k) imageBank = some (dataPCAt q k+8,s) := by
  cases k <;> cases q <;> kernel_rfl

theorem ReadyAt.claim (h : ReadyAt q k b s a) :
    Claim.Ready k s (Slot.va a 5) (Slot.pa b a 5) :=
  ⟨h.addr,h.sentinel,h.cell.unused⟩

theorem ReadyAt.ptr (h : ReadyAt q k b s a) :
    (resultAt q k s.regs).get (baseReg k) = Unused.cursor a := by
  cases k <;> exact h.descriptor

theorem ReadyAt.address (h : ReadyAt q k b s a) (j : Nat) (off : BitVec 12)
    (eq : off.signExtend 64 = BitVec.ofNat 64 (8*j) := by decide +kernel) :
    (resultAt q k s.regs).get (baseReg k) + off.signExtend 64 = Slot.va a j := by
  rw [h.ptr,eq]
  rfl

theorem ReadyAt.value (h : ReadyAt q k b s a) : (resultAt q k s.regs).get 17 = q.vtable := by
  cases k
  · rfl
  exact h.table rfl

theorem ReadyAt.one (h : ReadyAt q k b s a) : (resultAt q k s.regs).get 16 = 1 := by
  cases k
  · rfl
  exact h.count rfl

theorem ReadyAt.vslot (h : ReadyAt q k b s a) :
    Has (loaded q k b s a).mem (Slot.pa b a 6) 8 :=
  h.cell.vtable.put _ _ _

theorem ReadyAt.refslot (h : ReadyAt q k b s a) :
    Has (written q k b s a).mem (Slot.pa b a 5) 8 :=
  ((show Has s.mem (Slot.pa b a 5) 8 from ⟨_,h.cell.unused⟩).put _ _ _).put _ _ _

theorem postOf (p : Plan b) (h : ReadyAt q k b s a) : PostAt q k b s (done q k b s a) a := by
  have f := h.frame.pa_eq p 5 (by decide)
  have g := h.frame.pa_eq p 6 (by decide)
  have start := Writes.store s.mem (Slot.pa b a 5) 8 0
  have data := Writes.store (loaded q k b s a).mem (Slot.pa b a 6) 8 q.vtable
  have last := Writes.store (written q k b s a).mem (Slot.pa b a 5) 8 1
  have sep : apart (Slot.pa b a 5) 8 (Slot.pa b a 6) 8 := Or.inl (by omega)
  have edit : Writes s.mem (done q k b s a).mem (Slot.pa b a 5) 16 :=
    ((start.widen (Nat.le_refl _) (by omega)).trans
      (data.widen (by omega) (by omega))).trans (last.widen (Nat.le_refl _) (by omega))
  exact ⟨rfl,edit,⟨other (same h.vslot q.vtable) sep 1,same h.refslot 1,
    h.cell.side.claim p h.frame edit⟩,h.value,h.one⟩

end M0.Runtime.Metadata.Fill
