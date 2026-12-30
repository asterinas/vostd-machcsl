import M0.Runtime.WordCopy.Loop
import M0.Runtime.WordCopy.Spec

/-! Link memcpy's physical copy facts to virtual arguments and the
actual register state at the two ends of the loop. -/
namespace M0.Runtime.WordCopy
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped Allocation Iris
open Geometry.Move (Call)
open Report (Word)

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

variable {b : BootConfig} {s t u : State} {dst src : PAddr} {n i : Nat} {c : Call}

theorem registers (h : Frame.Window s t dst src n) (dest : t.regs.get 14 = dst)
    (source : t.regs.get 16 = src) : (Frame.call s dst src n).Regs t.regs 0 := by
  refine ⟨h.link,h.stack,h.start,h.size,h.stop,?_,h.bytes,?_⟩
  · change _ = wordAt dst 0; exact dest.trans (by simp [wordAt])
  change _ = wordAt src 0; exact source.trans (by simp [wordAt])

theorem post (p : Plan b) (h : Ready s dst src n)
    (back : Frame.Restored s t)
    (copy : (Frame.call s dst src n).Moved s.mem t.mem n) : Post s t dst src n := by
  have lo : 0xffffffff80200000 ≤ dst.toNat := h.valid.2.1.1
  refine ⟨back,?_,?_⟩
  · rw [physical,ite_eq_left lo]
    exact copy.toWrites
  intro i hi
  obtain ⟨v,old,new⟩ := copy.copy i hi
  have ok : 8 * i + 8 ≤ (Frame.call s dst src n).bytes := by
    change _ ≤ 8*n; omega
  have source : Geometry.Move.Window src (Frame.call s dst src n).bytes := h.valid.1
  have dest : Geometry.Move.Window dst (Frame.call s dst src n).bytes := h.valid.2.1
  rw [(source.cell p ok (.inr rfl)).1,(dest.cell p ok (.inr rfl)).1]
  exact ⟨v,old,new⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (access : Mapped.Access cpu cfg K) (p : Plan b) (ram : b.ram.Within machine.ram)
include hc access p ram

theorem bodyPath (h : Ready s dst src n)
    (w : Frame.Window s t dst src n) (dest : t.regs.get 14 = dst)
    (source : t.regs.get 16 = src) (mem : t.mem = s.mem) :
    ∃ u, Binary.path phys K cpu cfg loopPC (t.own cpu) (code body) afterPC (u.own cpu) ∧
      Frame.Window s u dst src n ∧ (Frame.call s dst src n).Moved s.mem u.mem n := by
  let c := Frame.call s dst src n
  have space : c.Cells t.mem := by rw [mem]; exact h.cells
  obtain ⟨v,path,kept,moved,_⟩ := loop cpu hc access p ram h.valid space
    (registers w dest source) (Nat.le_refl _)
  rw [nextPC,ite_eq_right (Nat.lt_irrefl _)] at path
  rw [mem] at moved
  exact ⟨v,path,w.hold kept,moved⟩

end M0.Runtime.WordCopy
