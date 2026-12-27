import M0.Runtime.AtomicAccess
import M0.Code.Blocks.Extra
import M0.Code.Blocks.Bindings
import M0.Runtime.Init.KernelInit.Acquire
import M0.Runtime.Init.Logger.Exchange

/-! The ISA, logger and AP-copy Once initializers are guarded by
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

private theorem apMask (r : RegMap) : ap.midOK ((r.set 14 255).set 15 1) := by
  intro x y
  let q := (r.set 14 255).set 15 1
  let a := ((q.set 16 x).set 17 y).set 16 0
  have h : Mapped.run (ap.lr.npc ap.start) ⟨a, []⟩ ap.middle =
      some (ap.store, ⟨(((a.set 17 0).set 17 1).set 17 1).set 17 1, []⟩) := by
    rfl
  simp only [RegMap.set_set_same] at h
  have hq : a.set 17 1 = (q.set 16 0).set 17 1 := by
    unfold a
    rw [RegMap.set_comm _ 17 16 _ _ (by decide), RegMap.set_set_same, RegMap.set_set_same]
  rw [hq] at h
  exact h

private def masked (e : Exchange) (payload : e.payload = e.tmp)
    (mask : ∀ r : RegMap, e.midOK ((r.set 14 255).set 15 1)) : Replay.Piece :=
  exchange e (fun r => r.get 14 == 255 && r.get 15 == 1) (by
    intro r h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have hm := mask r
    rw [Early.set_known r _ _ h.1, Early.set_known r _ _ h.2] at hm
    exact ⟨hm, .inl payload⟩)

def isa : Replay.Piece := masked KernelInit.Isa.ex rfl KernelInit.Isa.mask
def apOnce : Replay.Piece := masked ap rfl apMask

end M0.Runtime.Atomic
