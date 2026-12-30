import M0.Runtime.Kspace.Table.Replenish.Balance

/-! End at the caller's own return PC when the pools are balanced,
or at the selected transfer function with its guard still live. The
postcondition records the actual option, including global exhaustion. -/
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

def responseRows := (takeRows ++ balanceRows) ++ Cache.Refill.Resume.rows
def responsePC (y : View) (d cpus : Nat) (ret : PAddr) :=
  (balance y d cpus).move.elim ret Balance.transferPC

def Response (img : Image) (b : BootConfig) (s u : State) (root : PAddr)
    (d : Nat) (old : PAddr) (y : View) :=
  ∃ w, Balanced img b s w root d old y ∧
    (balance y d b.harts).move.elim
      (Cache.Refill.Resume.Post s w u old (selected y) (decide (available y)))
      (fun _ => u = w)

theorem Response.stay (h : Response img b s u root d old y)
    (stay : (balance y d b.harts).move = none) :
    ∃ w, Balanced img b s w root d old y ∧
      Cache.Refill.Resume.Post s w u old (selected y) (decide (available y)) := by
  simpa only [Response,stay,Option.elim] using h

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem respond (h : Input img b s root d old y) (deep : 432 ≤ d)
    (cap : y.g.source.toNat + 32 ≤ 2^63 - 1) (elf : Finish.ImageOK img) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Next.allocator (s.own cpu)
      responseRows (responsePC y d b.harts (jumpPc (s.regs.get 1)))
      iprop(∃ u : State, ⌜Response img b s u root d old y⌝ ∗ u.own cpu) := by
  have access := Tree.access cpu hc b rsw
  obtain ⟨v,first,post⟩ := take (rsw := rsw) cpu hc image p cov ram h deep cap elf
  have nextStep := first.append (turn cpu hc image access p post)
  unfold responsePC
  cases dir : (balance y d b.harts).move with
  | none =>
    apply nextStep.bind (own := fun w : State => w.own cpu)
    intro w out
    obtain ⟨_,ready⟩ := out.resume dir
    obtain ⟨u,last,done⟩ := Cache.Refill.Resume.run cpu hc image access ready
    rw [target,dir]
    apply last.consequence .rfl
    iintro H
    iexists u
    iframe H
    ipureintro
    exact ⟨w,out,by rw [dir]; exact done⟩
  | some k =>
    rw [target,dir] at nextStep
    refine Replay.Program.embedTransition (nextStep.consequence .rfl ?_) (List.subset_append_left ..)
    iintro ⟨%w,%out,H⟩
    iexists w
    iframe H
    ipureintro
    exact ⟨w,out,by rw [dir]; rfl⟩

end M0.Runtime.Kspace.Table.Replenish
