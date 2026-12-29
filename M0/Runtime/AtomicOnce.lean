import M0.Runtime.AtomicAccess
import M0.Code.Blocks.Extra
import M0.Code.Blocks.Bindings
import M0.Runtime.Init.KernelInit.Acquire
import M0.Runtime.Init.Logger.Exchange
import M0.Runtime.Init.Logger.Command.Exchange

/-! The ISA, command-line, logger and AP-copy Once initializers are guarded by
retrying LR/SC loops. The checker predicts the state at successful exit.
The underlying execution proof admits every failed store-conditional. -/

namespace M0.Runtime.Atomic
open MachCSL LeanRV64D Iris Iris.BI M0.Bare M0.Mapped M0.Rust.PostFdt

set_option maxHeartbeats 3400000
set_option maxRecDepth 16384

private def exchange (e : Exchange) (check : RegMap → Bool)
    (input : ∀ r, check r = true → e.midOK r ∧ e.supplied r) : Replay.Piece :=
  Update.piece {
    pc := e.start
    rows := e.code
    target := e.back.npc (e.sc.npc e.store)
    pa := e.pa
    width := e.width
    old := 0
    new := 1
    accept := fun r => r.get e.src == e.va && check r
    updated := fun r => e.regs r 0 0
  } (by
    intro platform win hlc GF gs ctx cpu c hc r h
    change (r.get e.src == e.va && check r) = true at h
    obtain ⟨hs,hv⟩ := (Bool.and_eq_true _ _).mp h
    obtain ⟨hm,hp⟩ := input r hv
    exact e.acquire r cpu c hc (beq_iff_eq.mp hs) hm hp)

def logger : Replay.Piece :=
  exchange Logger.ex (fun r => r.get 14 == 1)
    (fun r h => ⟨Logger.test r, .inr ⟨by decide +kernel, beq_iff_eq.mp h⟩⟩)

/-- The second use of the ISA acquisition sequence has different code
and data addresses. Its operands and zero-to-one transition agree. -/
private def apRows : Switch.Code :=
  rv_code% Blocks.extraSnapshot [Blocks.apOnceStart + 0xe, Blocks.apOnceStart + 0x2e]

def apFlag := Blocks.cpuLocalStorages + 16

private def ap : Exchange where
  start := Blocks.apOnceStart + 0xe
  lr := apRows[0].2
  middle := (apRows.drop 1).take 5
  store := Blocks.apOnceStart + 0x26
  sc := apRows[6].2
  back := apRows[7].2
  src := 13
  old := 16
  tmp := 17
  off := 8164
  va := apFlag
  pa := KA.highPA apFlag

private theorem apMask (r : RegMap) : ap.midOK ((r.set 14 255).set 15 1) :=
  ap.masked _ (by intros; rfl)

private def masked (e : Exchange) (a b : Reg) (payload : e.payload = e.tmp)
    (mask : ∀ r : RegMap, e.midOK ((r.set a 255).set b 1))
    (ha : a ≠ 0 := by decide) (hb : b ≠ 0 := by decide) : Replay.Piece :=
  exchange e (fun r => r.get a == 255 && r.get b == 1) (by
    intro r h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have hm := mask r
    rw [Early.set_known r _ _ h.1 ha, Early.set_known r _ _ h.2 hb] at hm
    exact ⟨hm, .inl payload⟩)

def isa : Replay.Piece := masked KernelInit.Isa.ex 14 15 rfl KernelInit.Isa.mask
def apOnce : Replay.Piece := masked ap 14 15 rfl apMask
def commandOnce : Replay.Piece := masked Logger.Command.ex 13 14 rfl Logger.Command.mask

end M0.Runtime.Atomic
