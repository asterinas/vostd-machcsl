import M0.Runtime.Allocation.LogPublish

/-! The whole logger subpath consists of eight replay pieces. No
assumption on the contents of the command-line buffer, logger object
or maximum-level cell is needed. -/

namespace M0.Runtime.Allocation.Log
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Runtime.Report M0.Rust.PostFdt

set_option maxHeartbeats 2100000
set_option maxRecDepth 16384

structure Input (m : Memory) : Prop where
  early : Word m earlyPA 4 2
  sample : Word m lookup 1 5
  state : Word m Logger.statePA 8 0
  max : Has m Logger.maxPA 8

structure Output (m : Memory) : Prop where
  level : Word m Logger.logPA 1 8
  max : Word m Logger.maxPA 8 5
  state : Word m Logger.statePA 8 2
  object : Word m Logger.objectPA 8 Logger.object
  vtable : Word m (Logger.objectPA + 8) 8 Logger.vtable

def Away (a : PAddr) (n : Nat) :=
  apart Logger.logPA 1 a n ∧ apart Logger.maxPA 8 a n ∧ apart Logger.statePA 8 a n ∧
  apart Logger.objectPA 8 a n ∧ apart (Logger.objectPA+8) 8 a n

instance (a : PAddr) (n : Nat) : Decidable (Away a n) := by unfold Away; infer_instance

variable {b : BootConfig} {m : Memory} {r : RegMap}

theorem keep {a : PAddr} {n : Nat} {v : BitVec (8*n)} (h : Word m a n v) (sep : Away a n) :
    Word (initialized m) a n v := by
  obtain ⟨l,ma,st,obj,vt⟩ := sep
  exact other (other (other (other (other (other h l _) ma _) st _) obj _) vt _) st _

theorem output (h : Input m) (mem : Space b m) : Output (initialized m) := by
  have l : Has m Logger.logPA 1 := hasInside mem.bss (by unfold View.Interval.inside; decide +kernel)
  have q : Has m Logger.statePA 8 := ⟨_,h.state⟩
  have obj : Has m Logger.objectPA 8 := hasInside mem.data (by unfold View.Interval.inside; decide +kernel)
  have vt : Has m (Logger.objectPA+8) 8 := hasInside mem.data (by unfold View.Interval.inside; decide +kernel)
  refine ⟨other (other (other (other (other (same l _) ?_ _) ?_ _) ?_ _) ?_ _) ?_ _,
    other (other (other (other (same (h.max.put _ _ _) _) ?_ _) ?_ _) ?_ _) ?_ _,
    same (((((q.put _ _ _).put _ _ _).put _ _ _).put _ _ _).put _ _ _) _,
    other (other (same (((obj.put _ _ _).put _ _ _).put _ _ _) _) ?_ _) ?_ _,
    other (same ((((vt.put _ _ _).put _ _ _).put _ _ _).put _ _ _) _) ?_ _⟩
  all_goals decide +kernel

theorem execute {allowHigh : Bool} (p : Plan b allowHigh) (mem : Space b m) (h : Input m) (r : RegMap) :
    ∃ q, program.run b.ram Logger.start ⟨r,m⟩ 8 = some (Logger.retPC,⟨q,initialized m⟩) ∧
      q.get 2 = r.get 2 ∧ q.get 3 = r.get 3 ∧ q.get 18 = KA.earlyInfo ∧ q.get 10 = 0 ∧
      Space b (initialized m) ∧ Output (initialized m) := by
  obtain ⟨a,n,parsed⟩ := parse p mem h.early r
  have l : Has m Logger.logPA 1 := hasInside mem.bss (by unfold View.Interval.inside; decide +kernel)
  have obj : Has m Logger.objectPA 8 := hasInside mem.data (by unfold View.Interval.inside; decide +kernel)
  have vt : Has m (Logger.objectPA+8) 8 := hasInside mem.data (by unfold View.Interval.inside; decide +kernel)
  have eq : Word (levels m) Logger.statePA 8 0 :=
    other (other h.state (by decide +kernel) _) (by decide +kernel) _
  let s := ((((checked r).set 10 a).set 11 n).set 1 (Logger.callPC + 0x17000)).set 1 Logger.afterCall
  have trace := transfer parsed (transfer (setup p l h.max h.sample s)
    (publish p eq ((obj.put _ _ _).put _ _ _) ((vt.put _ _ _).put _ _ _) (Logger.parsed s)))
  exact ⟨_,trace,rfl,rfl,rfl,rfl,mem.transport (runShape trace),output h mem⟩

end M0.Runtime.Allocation.Log
