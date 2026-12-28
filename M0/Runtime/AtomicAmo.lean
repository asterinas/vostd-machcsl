import M0.Runtime.AtomicAccess
import M0.Code.Blocks.Extra
import M0.Memory.FrameMeta.Lock

/-! The allocator and serial locks share the same atomic-OR instruction.
The allocator touches the low byte of its word. The serial lock is one
byte higher and shares the word with the port state. -/

namespace M0.Runtime.Atomic
open MachCSL LeanRV64D Iris Iris.BI M0.Bare M0.Mapped

set_option maxHeartbeats 3800000
set_option maxRecDepth 16384

private def allocatorLock (pc : Addr) (row : Row) (d a v : Reg)
    (hop : row.op.ast = .AMO (.AMOOR, true, false, .Regidx v, .Regidx a, 4, .Regidx d) := by rfl)
    (loc : CodeRange pc 4 := by decide +kernel) (hd : d ≠ 0 := by decide) : Replay.Piece :=
  Update.piece {
    pc, rows := [(pc, row)]
    target := row.npc pc
    pa := KA.highPA KA.allocator
    width := 4
    old := 0
    new := 1
    accept := fun r => r.get a == KA.allocator && r.get v == 1
    updated := fun r => r.set d 0
  } (by
    intro platform win hlc GF gs ctx cpu c hc r h
    change (r.get a == KA.allocator && r.get v == 1) = true at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have amo := execSpecF_amoor_w_aqMapped cpu c false KA.rootPPN hc.hok (T cpu) (token cpu)
      pc (row.npc pc) d a v hd r (KA.highPA KA.allocator) 0
      (by rw [h.1]; decide +kernel) (BootWindow.ram (by decide +kernel)) (by decide +kernel)
      (by rw [h.1]; exact translate cpu hc _ _ _ (.inr (.inr (.inr (.inl rfl)))))
    rw [h.2, ← hop] at amo
    exact step (i := row) hc amo (done cpu _ _ _) (loc.start (by decide)))

def allocator : Replay.Piece :=
  allocatorLock (KA.allocatorInit + 0x16) (rv_row% KA.initSnapshot [KA.allocatorInit + 0x16]) 11 8 10

def earlyAlloc : Replay.Piece :=
  allocatorLock (KA.earlyAlloc + 0xe) (rv_row% Blocks.extraSnapshot [KA.earlyAlloc + 0xe]) 14 12 13

open M0.FrameMeta

private def serialWord : Update where
  pc := shiftPC
  rows := atomicRows
  target := formatPC
  pa := Rust.serialPA
  width := 4
  old := 2
  new := 0x102
  accept r := r.get 11 == KA.serialPort && r.get 10 == 8 && r.get 12 == 1
  updated := locked

private theorem serialValid [platform : Board] [BootWindow] {hlc : HasLC}
    {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx] (cpu : CPU) {c : MConf}
    (hc : Config (GF := GF) c) : serialWord.valid (GF := GF) cpu c := by
  intro r h
  change (r.get 11 == KA.serialPort && r.get 10 == 8 && r.get 12 == 1) = true at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨ha,hs⟩,hv⟩ := h
  change path (GF := GF) cpu c shiftPC iprop(gprFile cpu r ∗ Rust.port 2)
      atomicRows formatPC iprop(gprFile cpu (locked r) ∗ Rust.port 0x102)
  let r1 := r.set 12 0x100
  let r2 := r1.set 13 2
  let r3 := r2.set 13 0
  have ha' : r1.get 11 = KA.serialPort := ha
  have amo := execSpecF_amoor_w_aqMapped cpu c false KA.rootPPN hc.hok (T cpu) (token cpu)
    atomicPC (atomicPC + 4) 13 11 12 (by decide) r1 Rust.serialPA 2#32
    (by rw [ha']; decide +kernel) (BootWindow.ram (by decide +kernel)) (by decide +kernel)
    (by rw [ha']; exact translate cpu hc _ _ _ (.inr (.inr (.inr (.inl rfl)))))
  rw [show r1.get 12 = 0x100 by rfl, show BitVec.signExtend 64 2#32 = 2 by decide,
    show BitVec.setWidth 32 (0x100 : Addr) ||| 2#32 = 0x102 by decide] at amo
  unfold atomicRows
  refine step (pc' := atomicPC) hc (Rust.regWrite
    (execSpecF_sllw cpu _ c _ _ 12 12 10 (by decide) r) 0x100
    (by rw [hs,hv]; decide +kernel)) ?_
  refine step hc amo ?_
  refine step (pc' := atomicPC + 8) hc (Rust.regWrite
    (execSpecF_srlw_raw cpu _ c _ _ 13 13 10 (by decide) r2) 0
    (by rw [show r2.get 10 = 8 from hs, show r2.get 13 = 2 by rfl]; decide +kernel)) ?_
  refine step (pc' := atomicPC + 12) hc (Rust.regWrite
    (execSpecF_andi cpu _ c _ _ 0xff 13 13 (by decide) r3) 0
    (by rw [show r3.get 13 = 0 by rfl]; decide +kernel)) ?_
  exact step (pc' := formatPC) hc
    (((execSpecF_btype cpu _ c (atomicPC + 12) (atomicPC + 14) 0x14 13 0 (by decide)
      .BEQ (locked r) (by decide +kernel)).frame _).frameL _) (done cpu _ _ _)

def serial : Replay.Piece := serialWord.piece serialValid

end M0.Runtime.Atomic
