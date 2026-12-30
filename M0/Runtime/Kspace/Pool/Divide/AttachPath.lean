import M0.Runtime.Kspace.Pool.Divide.Attach

namespace M0.Runtime.Kspace.Pool.Divide.Attach
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 1700000

variable {base : PAddr} {cap : Nat} {b : BootConfig} {s : State} {x : PAddr} {req i : Nat}

theorem run (src : Detach.Target) [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K)
    (dyn : ∀ j, j < 8 → Claim.Dynamic cpu cfg K (Slot.va x j) (Slot.pa b x j))
    (h : Ready b s x req i base cap) :
    Binary.path phys K cpu cfg (headPC src) (s.own cpu) (linkRows src) (target src req i)
      ((result base b s x i).own cpu) := by
  have pub := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (headRun src h)
  have read := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (readRun src h)
  let u := counted base s x i
  let v := Enlist.write b x 0 0 u
  have left := Fill.store cpu hc access (s := u) (dyn 0 (by decide)) (leftPC src) (leftRow src)
    10 11 0 0 (by exact congrArg (· + 0) h.cursor) h.nil ((h.first.put _ _ _).put _ _ _)
    (by cases src <;> rfl) (by cases src <;> decide +kernel)
  have right := Fill.store cpu hc access (s := v) (dyn 1 (by decide)) (rightPC src) (rightRow src)
    10 12 8 0 (congrArg (· + 8) h.cursor) rfl (((h.second.put _ _ _).put _ _ _).put _ _ _)
    (by cases src <;> rfl) (by cases src <;> decide +kernel)
  have count := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (saveRun src h)
  cases src <;> exact ((pub.append read).append (left.append right)).append count

end M0.Runtime.Kspace.Pool.Divide.Attach
