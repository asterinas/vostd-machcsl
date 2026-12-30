import M0.Runtime.Kspace.Table.Replenish.LocalHit.Resume

/-! The return direction is determined by the two byte counts. Only
the transfer path writes a guard and takes the lock. -/
namespace M0.Runtime.Kspace.Table.Replenish.LocalHit
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {img : Image} {b : BootConfig} {s t u v w : State} {r : FreeRAM} {xs : List PAddr}
    {a z old : PAddr} {x : BitVec 32} {m n : Memory} {d : Nat}
open Iris.BI Iris.ProofMode
variable {root : PAddr} {real : BootImage} {l : BitVec 8} {used : List PAddr} {i : Nat}
open Pool.Transfer.Pools (View)
variable {y : View} {f : Bytes} {regs : RegMap} {cnt : BitVec 16}
open Pool
variable {r₀ q : RegMap}
open Cache.Refill (poolSP stamp)


def rows := Balance.Unlocked.returnRows ++ (Balance.Unlocked.towardRows ++ Balance.Reacquire.extra)

def target (y : View) (d cpus : Nat) :=
  (localBalance y d cpus).move.elim Pool.Return.entry Balance.transferPC

structure Result (b : BootConfig) (s v w : State) (d : Nat) (old : PAddr)
    (y : View) (r : RegMap) : Prop where
  stay : (localBalance y d b.harts).move = none →
    Balance.Post v w (localBalance y d b.harts) ∧
      Cache.Refill.Resume.Ready s w r d old (localBlock y) true
  send : ∀ dir, (localBalance y d b.harts).move = some dir →
    Balance.Reacquire.Post v w (localBalance y d b.harts) dir

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K) (p : Plan b)
include hc image access p

theorem run (h : Prior img b s t root d old y r₀ q) (f : Taken b t v d y q) :
    ∃ w, Binary.path phys K cpu cfg KA.poolBalance (v.own cpu) rows
      (target y d b.harts) (w.own cpu) ∧ Result b s v w d old y r₀ := by
  obtain ⟨a,xs,u,ready,done,call⟩ := f
  have args := caller h ready done call p
  unfold target
  cases route : (localBalance y d b.harts).move with
  | none =>
    obtain ⟨w,path,step⟩ := Balance.Unlocked.through cpu hc image access args route
    exact ⟨w,Replay.Program.embedTransition path (List.subset_append_left ..),
      fun _ => ⟨step,resume h ready done call step⟩,
      fun _ other => by rw [route] at other; contradiction⟩
  | some dir =>
    obtain ⟨w,path,step⟩ := Balance.Reacquire.dispatch cpu hc image access args.toReady
      (area h ready done call) route
    have subset : Balance.Reacquire.dispatchRows dir ⊆ rows := by
      intro i hi
      cases dir <;> simp only [Balance.Reacquire.dispatchRows,rows,Balance.Reacquire.extra,
        List.mem_append] at hi ⊢ <;> grind only
    refine ⟨w,Replay.Program.embedTransition path subset,(fun other => ?_),?_⟩
    · rw [route] at other; contradiction
    intro k other
    rw [← Option.some.inj (route.symm.trans other)]
    exact step

end M0.Runtime.Kspace.Table.Replenish.LocalHit
