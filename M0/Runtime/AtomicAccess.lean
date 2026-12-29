import M0.Runtime.Replay
import M0.Runtime.Early.EarlyStart

/-! Lift an atomic instruction or an LR/SC loop to the memory used by
the boot checker. The word may lie in the middle of any owned span.
Opening and closing it preserves all other bytes and register resources. -/

namespace M0.Runtime.Atomic
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early

set_option maxHeartbeats 2400000

structure Update where
  pc : Addr
  rows : Switch.Code
  target : Addr
  pa : PAddr
  width : Nat
  old : BitVec (8 * width)
  new : BitVec (8 * width)
  accept : RegMap → Bool
  updated : RegMap → RegMap

namespace Update

def run (u : Update) (s : State) : Option (Addr × State) :=
  if u.accept s.regs then
    (access u.pa u.width (some u.new) s.mem).bind fun (w,m) =>
      if w == u.old then some (u.target, ⟨u.updated s.regs, m⟩) else none
  else none

variable [platform : Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def validWith (u : Update) (K : IProp GF) (cpu : CPU) (c : MConf) : Prop :=
  ∀ r : RegMap, u.accept r = true →
    Binary.path phys K cpu c u.pc
      iprop(gprFile cpu r ∗ bytesPointsTo u.pa u.width (DFrac.own 1) u.old) u.rows u.target
      iprop(gprFile cpu (u.updated r) ∗ bytesPointsTo u.pa u.width (DFrac.own 1) u.new)

def valid (u : Update) (cpu : CPU) (c : MConf) : Prop :=
  u.validWith (T (GF := GF) cpu) cpu c

/-- Open the target word for a machine path, then restore the full
state with the new value and every disjoint byte unchanged. -/
theorem liftWord {K : IProp GF} {cpu : CPU} {c : MConf} {pc pf pa : Addr}
    {s : State} {r : RegMap} {m : Memory} {rows : Switch.Code} {width : Nat}
    {old new : BitVec (8*width)}
    (he : access pa width (some new) s.mem = some (old,m))
    (h : Binary.path phys K cpu c pc
      iprop(gprFile cpu s.regs ∗ bytesPointsTo pa width (DFrac.own 1) old) rows pf
      iprop(gprFile cpu r ∗ bytesPointsTo pa width (DFrac.own 1) new)) :
    Binary.path phys K cpu c pc (s.own cpu) rows pf ((State.mk r m).own cpu) := by
  have openWord := access_own (GF := GF) he
  simp only [Option.getD_some] at openWord
  have hp := h.frame iprop(bytesPointsTo pa width (DFrac.own 1) new -∗ owns m)
  refine hp.consequence ?_ ?_
  · unfold State.own
    iintro ⟨Hr,Hm⟩
    icases openWord $$ Hm with ⟨Hw,Hclose⟩
    iframe Hr Hw
    iexact Hclose
  · unfold State.own
    iintro ⟨⟨Hr,Hw⟩,Hclose⟩
    iframe Hr
    iapply Hclose $$ Hw

theorem liftWith {u : Update} {K : IProp GF} {cpu : CPU} {c : MConf} (h : u.validWith K cpu c)
    {s : State} {pf : Addr} {t : State} (hr : u.run s = some (pf, t)) :
    Binary.path phys K cpu c u.pc (s.own cpu) u.rows pf (t.own cpu) := by
  unfold run at hr
  split at hr
  case isFalse => contradiction
  rename_i hok
  cases he : access u.pa u.width (some u.new) s.mem with
  | none => simp [he] at hr
  | some p =>
    obtain ⟨w,m⟩ := p
    simp [he] at hr
    obtain ⟨hw, rfl, rfl⟩ := hr
    subst w
    exact liftWord he (h s.regs hok)

theorem lift {u : Update} {cpu : CPU} {c : MConf} (h : u.valid (GF := GF) cpu c)
    {s : State} {pf : Addr} {t : State} (hr : u.run s = some (pf, t)) :
    path (GF := GF) cpu c u.pc (s.own cpu) u.rows pf (t.own cpu) :=
  liftWith h hr

def piece (u : Update)
    (sound : ∀ [_platform : Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
      [MachGS hlc GF] [CurCtx] (cpu : CPU) {c : MConf}, Config (GF := GF) c →
      u.valid (GF := GF) cpu c) : Replay.Piece where
  pc := u.pc
  rows := u.rows
  run _ := u.run
  sound := by
    intro platform win hlc GF gs ctx cpu c hc bank within s pf t h
    exact lift (sound cpu hc) h

end Update
end M0.Runtime.Atomic
