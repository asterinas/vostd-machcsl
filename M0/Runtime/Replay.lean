import M0.Runtime.Early.EarlySchedule

/-! A block of decoded instructions and its MachCSL execution proof.
A block can implement a plain basic block or a retrying atomic loop.
The latter summarizes the state on success without a progress claim. -/

namespace M0.Runtime.Replay
open MachCSL LeanRV64D Iris Iris.BI M0.Mapped

structure Piece where
  pc : PAddr
  rows : Switch.Code
  run : RamBank → Early.State → Option (PAddr × Early.State)
  sound : ∀ [_platform : Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] (cpu : CPU) {c : MConf}, Config (GF := GF) c →
    ∀ {bank : RamBank}, bank.Within machine.ram →
    ∀ {s pf t}, run bank s = some (pf, t) →
      path (GF := GF) cpu c pc (s.own cpu) rows pf (t.own cpu)
  /-- Optional decoded operands for execution with cached memory. -/
  sites : Option (List Early.Site) := none
  agrees : (match sites with
    | none => True
    | some xs => ∀ bank s, run bank s = Early.run pc s xs bank) := by trivial

def basic (pc : PAddr) (xs : List Early.Site) : Piece where
  pc := pc
  rows := Early.code xs
  run bank s := Early.run pc s xs bank
  sites := some xs
  agrees := fun _ _ => rfl
  sound := by
    intro platform win hlc GF gs ctx cpu c hc bank within s pf t h
    exact Early.run_pathIn within cpu c hc pc s xs pf t h

end M0.Runtime.Replay
