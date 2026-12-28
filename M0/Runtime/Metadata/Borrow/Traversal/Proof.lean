import M0.Runtime.Metadata.Borrow.Traversal.Spec
import M0.Runtime.Metadata.Borrow.Finish.Link
import M0.Runtime.Metadata.Borrow.Update.Link
import M0.Runtime.Program

/-! Local composition at the level-two exit. The page scan has not
touched the prologue's nine saved words. The parent will use a disjoint
scratch area for the arguments of from_repr. -/
namespace M0.Runtime.Metadata.Borrow.Traversal
open MachCSL LeanRV64D M0.Early M0.Mapped
open Allocation (imageBank)
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 3400000

variable {s v y w out : State}

private theorem advanceMem (v : State) : (Skip.advance v 0).mem = v.mem := rfl

theorem returned (second : Dive.Second v y) (walk : Walk.Post y w)
    (saved : Walk.StackSpace y.mem) (done : Finish.Post y.regs (Skip.advance (Walk.atLast w) 0) out) :
    Walk.StackSpace out.mem := by
  rw [done.mem,advanceMem,(Walk.lastCursor second walk).2.2.2]
  exact fun h => walk.shape.has (saved h)

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf}

theorem lastAndReturn (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) (second : Dive.Second v y)
    (saved : Walk.StackSpace y.mem) (ready : Walk.Ready y) (walk : Walk.Post y w) :
    let pte := bytesPointsTo (KA.bootL2+0xff8) 8 (DFrac.own 1) 0
    path (GF := GF) cpu cfg Walk.loadPC iprop((Walk.atLast w).own cpu ∗ pte)
      (Skip.rows ++ Finish.rows) Dive.returnPC
      iprop((∃ z : State, ⌜Finish.Post y.regs (Skip.advance (Walk.atLast w) 0) z⌝ ∗ z.own cpu) ∗ pte) := by
  obtain ⟨check,addr⟩ := Finish.last second walk
  have sp : (Skip.advance (Walk.atLast w) 0).regs.get 2 = y.regs.get 2 + (-96) := by
    rw [Skip.advanceKeeps,Walk.keepLast]
    exact (walk.stack saved rfl).1
  have mem : (Skip.advance (Walk.atLast w) 0).mem = w.mem := by
    rw [advanceMem,(Walk.lastCursor second walk).2.2.2]
  have ok := Finish.ready ready walk sp mem
  have pc : jumpPc (y.regs.get 1) = Dive.returnPC := by rw [second.ret]; decide +kernel
  exact Finish.fromLast cpu hc bank check addr ok pc

theorem prologue (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) (h : Walk.Ready s) :
    path (GF := GF) cpu cfg Root.dfsPC (s.own cpu) rows Walk.loadPC
      iprop(∃ t : State, ⌜Walk.Post s t⌝ ∗ t.own cpu) := by
  have run : path (GF := GF) cpu cfg Root.dfsPC (s.own cpu) Walk.rows Walk.loadPC
      iprop(∃ t : State, ⌜Walk.Post s t⌝ ∗ t.own cpu) := Walk.valid cpu hc bank h
  exact Replay.Program.embed run (fun _ ha => List.mem_append_left _ ha)

end M0.Runtime.Metadata.Borrow.Traversal
