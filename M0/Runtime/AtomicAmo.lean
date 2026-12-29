import M0.Code.Advance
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

def lockUpdate (lock : Addr) (pc : Addr) (row : Row) (d a v : Reg) : Update where
  pc := pc
  rows := [(pc, row)]
  target := row.npc pc
  pa := KA.highPA lock
  width := 4
  old := 0
  new := 1
  accept := fun r => r.get a == lock && r.get v == 1
  updated := fun r => r.set d 0

/-- The address translation can use the original boot tables or an
updated path with the same kernel access guarantees. -/
theorem lockValidWith [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {c : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) c) (access : Mapped.Access cpu c K)
    (lock pc : Addr) (row : Row) (d a v : Reg)
    (hop : row.op.ast = .AMO (.AMOOR, true, false, .Regidx v, .Regidx a, 4, .Regidx d) := by rfl)
    (loc : CodeRange pc 4 := by decide +kernel) (hd : d ≠ 0 := by decide)
    (ok : lock.toNat % 4 = 0 ∧ kernelWindow.contains (KA.highPA lock) 4 ∧
      (KA.highPA lock).toNat % 4 = 0 ∧ 0xffffffff80200000 ≤ lock.toNat ∧
      lock.toNat < 0xffffffff80400000 ∧ phys lock = KA.highPA lock := by decide +kernel) :
    (lockUpdate lock pc row d a v).validWith K cpu c := by
  intro r h
  change (r.get a == lock && r.get v == 1) = true at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have amo := execSpecF_amoor_w_aqMapped cpu c false KA.rootPPN hc.hok K access.token
    pc (row.npc pc) d a v hd r (KA.highPA lock) 0
    (by rw [h.1]; exact ok.1) (BootWindow.ram ok.2.1) ok.2.2.1
    (by rw [h.1]; exact access.high _ _ _ (.inr (.inr (.inr (.inl rfl)))) ok.2.2.2)
  rw [h.2, ← hop] at amo
  exact access.step (i := row) hc amo (Binary.done cpu _ _ _) (loc.start (by decide))

def allocatorUpdate (pc : Addr) (row : Row) (d a v : Reg) : Update :=
  lockUpdate KA.allocator pc row d a v

theorem allocatorValidWith [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {c : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) c) (access : Mapped.Access cpu c K)
    (pc : Addr) (row : Row) (d a v : Reg)
    (hop : row.op.ast = .AMO (.AMOOR, true, false, .Regidx v, .Regidx a, 4, .Regidx d) := by rfl)
    (loc : CodeRange pc 4 := by decide +kernel) (hd : d ≠ 0 := by decide) :
    (allocatorUpdate pc row d a v).validWith K cpu c :=
  lockValidWith cpu hc access KA.allocator pc row d a v hop loc hd

private def allocatorLock (pc : Addr) (row : Row) (d a v : Reg)
    (hop : row.op.ast = .AMO (.AMOOR, true, false, .Regidx v, .Regidx a, 4, .Regidx d) := by rfl)
    (loc : CodeRange pc 4 := by decide +kernel) (hd : d ≠ 0 := by decide) : Replay.Piece :=
  (allocatorUpdate pc row d a v).piece (by
    intro platform win hlc GF gs ctx cpu c hc
    exact allocatorValidWith cpu hc (Access.boot cpu hc) pc row d a v hop loc hd)

def allocator : Replay.Piece :=
  allocatorLock (rv_pc% KA.allocatorInit [9]) (rv_row% KA.initSnapshot [(rv_pc% KA.allocatorInit [9])]) 11 8 10

def earlyAlloc : Replay.Piece :=
  allocatorLock (rv_pc% KA.earlyAlloc [5]) (rv_row% Blocks.extraSnapshot [(rv_pc% KA.earlyAlloc [5])]) 14 12 13

open M0.FrameMeta

def serialWord : Update where
  pc := shiftPC
  rows := atomicRows
  target := formatPC
  pa := Rust.serialPA
  width := 4
  old := 2
  new := 0x102
  accept r := r.get 11 == KA.serialPort && r.get 10 == 8 && r.get 12 == 1
  updated := locked

theorem serialValidWith [platform : Board] [BootWindow] {hlc : HasLC}
    {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx] (cpu : CPU) {c : MConf}
    (hc : Config (GF := GF) c) {K : IProp GF} (access : Access cpu c K) :
    serialWord.validWith K cpu c := by
  intro r h
  change (r.get 11 == KA.serialPort && r.get 10 == 8 && r.get 12 == 1) = true at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨ha,hs⟩,hv⟩ := h
  change Binary.path phys K cpu c shiftPC iprop(gprFile cpu r ∗ Rust.port 2)
      atomicRows formatPC iprop(gprFile cpu (locked r) ∗ Rust.port 0x102)
  let r1 := r.set 12 0x100
  let r2 := r1.set 13 2
  let r3 := r2.set 13 0
  have ha' : r1.get 11 = KA.serialPort := ha
  have amo := execSpecF_amoor_w_aqMapped cpu c false KA.rootPPN hc.hok K access.token
    atomicPC (rv_next% atomicPC [1]) 13 11 12 (by decide) r1 Rust.serialPA 2#32
    (by rw [ha']; decide +kernel) (BootWindow.ram (by decide +kernel)) (by decide +kernel)
    (by rw [ha']; exact access.high _ _ _ (.inr (.inr (.inr (.inl rfl)))) (by decide +kernel))
  rw [show r1.get 12 = 0x100 by rfl, show BitVec.signExtend 64 2#32 = 2 by decide,
    show BitVec.setWidth 32 (0x100 : Addr) ||| 2#32 = 0x102 by decide] at amo
  have fetch {p : Addr} (win : CodeRange p 4 := by decide +kernel) : fetchOK p :=
    win.start (by decide)
  unfold atomicRows
  refine access.step (pc' := atomicPC) (P' := iprop(gprFile cpu r1 ∗ Rust.port 2))
    hc ?_ ?_ fetch
  · have shift := execSpecF_sllw (GF := GF) cpu (DFrac.own 1) c shiftPC atomicPC 12 12 10 (by decide) r
    rw [hs,hv] at shift
    exact (shift.frame _).frameL _
  refine access.step hc amo ?_ fetch
  refine access.step (pc' := (rv_next% atomicPC [2])) (P' := iprop(gprFile cpu r3 ∗ Rust.port 0x102))
    hc ?_ ?_ fetch
  · have shift := execSpecF_srlw_raw (GF := GF) cpu (DFrac.own 1) c
      (rv_next% atomicPC [1]) (rv_next% atomicPC [2]) 13 13 10 (by decide) r2
    rw [show r2.get 10 = 8 from hs,show r2.get 13 = 2 by rfl] at shift
    exact (shift.frame _).frameL _
  refine access.step (pc' := (rv_next% atomicPC [3])) (P' := iprop(gprFile cpu (locked r) ∗ Rust.port 0x102))
    hc ?_ ?_ fetch
  · have mask := execSpecF_andi (GF := GF) cpu (DFrac.own 1) c
      (rv_next% atomicPC [2]) (rv_next% atomicPC [3]) 0xff 13 13 (by decide) r3
    rw [show r3.get 13 = 0 by rfl] at mask
    exact (mask.frame _).frameL _
  exact access.step (pc' := formatPC) hc
    (((execSpecF_btype cpu _ c (rv_next% atomicPC [3]) (rv_next% atomicPC [4]) 0x14 13 0 (by decide)
      .BEQ (locked r) (by decide +kernel)).frame _).frameL _) (Binary.done cpu _ _ _) fetch

def serial : Replay.Piece := serialWord.piece (by
  intro platform win hlc GF gs ctx cpu c hc
  exact serialValidWith cpu hc (Access.boot cpu hc))

end M0.Runtime.Atomic
