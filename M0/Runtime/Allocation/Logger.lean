import M0.Runtime.Allocation.LogPublish

/-! The command-line cache, level setup and logger publication compose. No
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
  cmd : Word m Logger.Command.pa 4 0

structure Output (m : Memory) : Prop where
  level : Word m Logger.logPA 1 8
  max : Word m Logger.maxPA 8 5
  state : Word m Logger.statePA 8 2
  object : Word m Logger.objectPA 8 Logger.object
  vtable : Word m (Logger.objectPA + 8) 8 Logger.vtable

def initialized (r : RegMap) (m : Memory) := installed (completed r m)

def Away (a : PAddr) (n : Nat) :=
  apart (Logger.Command.stackPA+8) 24 a n ∧ apart Logger.Command.pa 4 a n ∧
  apart Logger.logPA 1 a n ∧ apart Logger.maxPA 8 a n ∧ apart Logger.statePA 8 a n ∧
  apart Logger.objectPA 8 a n ∧ apart (Logger.objectPA+8) 8 a n

instance (a : PAddr) (n : Nat) : Decidable (Away a n) := by unfold Away; infer_instance

variable {b : BootConfig} {m : Memory} {r : RegMap}

theorem keep (r : RegMap) {a : PAddr} {n : Nat} {v : BitVec (8*n)} (h : Word m a n v) (sep : Away a n) :
    Word (initialized r m) a n v := by
  obtain ⟨s,c,l,ma,st,obj,vt⟩ := sep
  have h := (cacheWrites r m).keep ((stackWrites r m).keep h s) c
  exact other (other (other (other (other (other h l _) ma _) st _) obj _) vt _) st _

theorem output (state : Word m Logger.statePA 8 0) (max : Has m Logger.maxPA 8)
    (mem : Space b m) : Output (installed m) := by
  have l : Has m Logger.logPA 1 := hasInside mem.bss (by unfold View.Interval.inside; decide +kernel)
  have q : Has m Logger.statePA 8 := ⟨_,state⟩
  have obj : Has m Logger.objectPA 8 := hasInside mem.data (by unfold View.Interval.inside; decide +kernel)
  have vt : Has m (Logger.objectPA+8) 8 := hasInside mem.data (by unfold View.Interval.inside; decide +kernel)
  refine ⟨other (other (other (other (other (same l _) ?_ _) ?_ _) ?_ _) ?_ _) ?_ _,
    other (other (other (other (same (max.put _ _ _) _) ?_ _) ?_ _) ?_ _) ?_ _,
    same (((((q.put _ _ _).put _ _ _).put _ _ _).put _ _ _).put _ _ _) _,
    other (other (same (((obj.put _ _ _).put _ _ _).put _ _ _) _) ?_ _) ?_ _,
    other (same ((((vt.put _ _ _).put _ _ _).put _ _ _).put _ _ _) _) ?_ _⟩
  all_goals decide +kernel

theorem execute {allowHigh : Bool} (p : Plan b allowHigh) (mem : Space b m) (h : Input m)
    (r : RegMap) (hs : r.get 2 = KernelInit.linked.second) :
    ∃ q, program.run b.ram Logger.start ⟨r,m⟩ Geometry.Selection.loggerBlocks = some (Logger.retPC,⟨q,initialized r m⟩) ∧
      q.get 2 = r.get 2 ∧ q.get 3 = r.get 3 ∧ q.get 10 = 0 ∧
      Space b (initialized r m) ∧ Output (initialized r m) := by
  obtain ⟨q,cmd,ptr,sp,gp⟩ := cache p mem h.early h.cmd hs
  have ws := stackWrites r m
  have wc := cacheWrites r m
  have space : Space b (completed r m) := mem.transport (runShape cmd)
  have state := wc.keep (ws.keep h.state (by decide +kernel)) (by decide +kernel)
  have sample := wc.keep (ws.keep h.sample (by decide +kernel)) (by decide +kernel)
  have max := wc.has (ws.has h.max)
  have l : Has (completed r m) Logger.logPA 1 :=
    hasInside space.bss (by unfold View.Interval.inside; decide +kernel)
  have obj : Has (completed r m) Logger.objectPA 8 :=
    hasInside space.data (by unfold View.Interval.inside; decide +kernel)
  have vt : Has (completed r m) (Logger.objectPA+8) 8 :=
    hasInside space.data (by unfold View.Interval.inside; decide +kernel)
  have eq : Word (levels (completed r m)) Logger.statePA 8 0 :=
    other (other state (by decide +kernel) _) (by decide +kernel) _
  have trace := transfer (transfer cmd (setup p l max sample (cachedLevel mem r) ptr))
    (publish p eq ((obj.put _ _ _).put _ _ _) ((vt.put _ _ _).put _ _ _) (q.set 10 8))
  exact ⟨_,trace,sp,gp,rfl,mem.transport (runShape trace),output state max space⟩

end M0.Runtime.Allocation.Log
