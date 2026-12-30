import M0.Runtime.Kspace.Table.Replenish.LockedRelease

/-! A transfer retains the global lock and leaves both callers
suspended. Without a transfer, ownership of the four-byte lock
justifies the one-byte unlock and the cache can resume immediately. -/
namespace M0.Runtime.Kspace.Table.Replenish.Locked
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)
open Pool Pool.Transfer
open Pool.Transfer.Pools (View)
open Cache.Refill (poolSP)
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

variable {img : Image} {b : BootConfig} {s t u v w : State} {root old : PAddr}
    {d : Nat} {y : View} {r q : RegMap}

open Iris.BI Iris.ProofMode

def Outcome (s w v : State) (r : RegMap) (d : Nat) (old : PAddr) (y : View) (cpus : Nat) : Prop :=
  (globalBalance y d cpus).move.elim
    (∃ u, Balanced w u y d cpus ∧ Released u v y ∧ Resume s v r d old y)
    (fun _ => Balanced w v y d cpus)

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (p : Plan b) (h : Prior img b s t root d old y r q)
    (f : Fallback b t w d y q)
include hc image access p h f

theorem finish (step : Balanced w u y d b.harts) :
    Binary.path phys K cpu cfg ((globalBalance y d b.harts).exitPC w) (u.own cpu)
      Release.rows (target y d b.harts)
      iprop(∃ v : State, ⌜Outcome s w v r d old y b.harts⌝ ∗ v.own cpu) := by
  intro img ok
  unfold Binary.resumeAt State.own
  iintro ⟨Hw,Hc,Hclk,Hp,HT,⟨Hr,Hm⟩,HΦ⟩
  cases move : (globalBalance y d b.harts).move with
  | some dir =>
    rw [Balance.Inputs.exitPC,move,target,move]
    dsimp only [Option.elim]
    iapply HΦ $$ Hc Hclk Hp HT
    iexists u
    iframe Hr Hm
    ipureintro
    rw [Outcome,move]
    exact step
  | none =>
    have lock : Word u.mem buddyLockPA 4 1 := (step.release p h f).locked
    ihave %full := Segment.whole lock (by decide) $$ Hm
    obtain ⟨v,route,drop,resume⟩ := releasePath cpu hc image access p h f step full
    have go := route img ok
    unfold Binary.resumeAt State.own at go
    rw [returnPC h f move,target,move]
    dsimp only [Option.elim]
    iapply go
    iframe Hw Hc Hclk Hp HT Hr Hm
    iintro Hc Hclk Hp HT Hv
    iapply HΦ $$ Hc Hclk Hp HT
    iexists v
    iframe Hv
    ipureintro
    rw [Outcome,move]
    exact ⟨u,step,drop,resume⟩

theorem path :
    Binary.path phys K cpu cfg Balance.entry (w.own cpu) rows (target y d b.harts)
      iprop(∃ v : State, ⌜Outcome s w v r d old y b.harts⌝ ∗ v.own cpu) := by
  obtain ⟨_,start,step⟩ := run cpu hc image access p h f
  exact start.append (finish cpu hc image access p h f step)

end M0.Runtime.Kspace.Table.Replenish.Locked
