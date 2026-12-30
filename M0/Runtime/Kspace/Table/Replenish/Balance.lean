import M0.Runtime.Kspace.Table.Replenish.LocalHit.Link
import M0.Runtime.Kspace.Table.Replenish.Locked

/-! Join the locked and unlocked balance paths. A transfer carries
the direction and the live hardware guard. If neither pool needs
a transfer, both branch results can restore the same caller. -/
namespace M0.Runtime.Kspace.Table.Replenish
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
variable {z₀ : State}

def balanceRows := LocalHit.rows ++ Locked.rows
def target (y : View) (d cpus : Nat) :=
  (balance y d cpus).move.elim Pool.Return.entry Balance.transferPC

def Balanced (img : Image) (b : BootConfig) (s w : State) (root : PAddr) (d : Nat)
    (old : PAddr) (y : View) :=
  ∃ t v r q, Prior img b s t root d old y r q ∧
    if order y < 18 then Taken b t v d y q ∧ LocalHit.Result b s v w d old y r
    else Fallback b t v d y q ∧ Locked.Outcome s v w r d old y b.harts

theorem Balanced.resume (post : Balanced img b s w root d old y)
    (stay : (balance y d b.harts).move = none) :
    ∃ r, Cache.Refill.Resume.Ready s w r d old (selected y) (decide (available y)) := by
  obtain ⟨t,v,r,q,h,result⟩ := post
  refine ⟨r,?_⟩
  by_cases hit : order y < 18
  · simp only [balance,ite_eq_left hit] at stay
    rw [ite_eq_left hit] at result
    rw [selected,ite_eq_left hit,decide_eq_true (show available y from .inl hit)]
    exact (result.2.stay stay).2
  simp only [balance,ite_eq_right hit] at stay
  rw [ite_eq_right hit] at result
  have out := result.2
  rw [Locked.Outcome,stay] at out
  obtain ⟨_,_,_,ready⟩ := out
  simp only [selected,available,hit,ite_false,false_or]
  exact ready

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K) (p : Plan b)
include hc image access p

theorem turn (prior : Outcome img b s v root d old y) :
    Binary.path phys K cpu cfg KA.poolBalance (v.own cpu) balanceRows (target y d b.harts)
      iprop(∃ w : State, ⌜Balanced img b s w root d old y⌝ ∗ w.own cpu) := by
  obtain ⟨t,r,q,h,out⟩ := prior
  unfold target balance
  by_cases hit : order y < 18
  · rw [ite_eq_left hit] at out ⊢
    obtain ⟨w,path,post⟩ := LocalHit.run cpu hc image access p h out
    refine Replay.Program.embedTransition (path.consequence .rfl ?_) (List.subset_append_left ..)
    iintro H
    iexists w
    iframe H
    ipureintro
    exact ⟨t,v,r,q,h,by rw [ite_eq_left hit]; exact ⟨out,post⟩⟩
  rw [ite_eq_right hit] at out ⊢
  have path := Locked.path cpu hc image access p h out
  refine Replay.Program.embedTransition (path.consequence .rfl ?_) (List.subset_append_right ..)
  iintro ⟨%w,%post,H⟩
  iexists w
  iframe H
  ipureintro
  exact ⟨t,v,r,q,h,by rw [ite_eq_right hit]; exact ⟨out,post⟩⟩

end M0.Runtime.Kspace.Table.Replenish
