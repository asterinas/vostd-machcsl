import M0.Runtime.Kspace.Table.Replenish.Response
import M0.Runtime.Kspace.Table.AllocEntry.Failure.Link

/-! When a complete series cannot be established, still follow the
first replenishment to the actual caller, a pool transfer, or Rust's
allocation failure handler. No extra success precondition is needed. -/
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

def failed (y : View) (d cpus : Nat) :=
  (balance y d cpus).move = none ∧ ¬ available y

instance (y : View) (d cpus : Nat) : Decidable (failed y d cpus) := by
  unfold failed
  infer_instance

def boundary (y : View) (d cpus : Nat) :=
  if failed y d cpus then KA.allocFailure else responsePC y d cpus AllocEntry.allocReturn

def boundaryRows := responseRows ++ AllocEntry.Failure.rows

def Boundary (img : Image) (b : BootConfig) (s t : State) (root : PAddr)
    (d : Nat) (old : PAddr) (y : View) :=
  ∃ u, Response img b s u root d old y ∧
    if failed y d b.harts then AllocEntry.Failure.Post u t else t = u

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem partialCall (h : Input img b s root d old y) (deep : 432 ≤ d)
    (cap : y.g.source.toNat + 32 ≤ 2^63 - 1) (elf : Finish.ImageOK img)
    (ret : s.regs.get 1 = AllocEntry.allocReturn) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Next.allocator (s.own cpu)
      boundaryRows (boundary y d b.harts)
      iprop(∃ t : State, ⌜Boundary img b s t root d old y⌝ ∗ t.own cpu) := by
  have first := respond (rsw := rsw) cpu hc image p cov ram h deep cap elf
  rw [ret,show jumpPc AllocEntry.allocReturn = AllocEntry.allocReturn by decide +kernel] at first
  unfold boundary
  by_cases no : failed y d b.harts
  · rw [ite_eq_left no]
    rw [responsePC,no.1] at first
    apply first.bind (own := fun u : State => u.own cpu)
    intro u post
    obtain ⟨_,_,returned⟩ := post.stay no.1
    have missing : u.regs.get 10 ≠ 1 := by rw [returned.tag,decide_eq_false no.2]; decide
    obtain ⟨t,last,done⟩ := AllocEntry.Failure.run cpu hc image (Tree.access cpu hc b rsw) missing
    apply last.consequence .rfl
    iintro H
    iexists t
    iframe H
    ipureintro
    exact ⟨u,post,by rw [ite_eq_left no]; exact done⟩
  rw [ite_eq_right no]
  refine Replay.Program.embedTransition (first.consequence .rfl ?_) (List.subset_append_left ..)
  iintro ⟨%u,%post,H⟩
  iexists u
  iframe H
  ipureintro
  exact ⟨u,post,by rw [ite_eq_right no]⟩

end M0.Runtime.Kspace.Table.Replenish
