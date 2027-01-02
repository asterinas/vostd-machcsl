import M0.Runtime.Late.Rcu.Installed
import M0.Runtime.Kspace.Table.Boot.Fetch

/-! Connect the RCU claim to the return from page-table activation.
The BSS word and instruction windows are both derived from the caller.
Partial constructors stay at their previous checkpoints. -/
namespace M0.Runtime.Late.Rcu
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode
open Kspace.Table.Boot KernelStart

set_option maxRecDepth 65536
set_option maxHeartbeats 3200000

theorem reserved : claimRows ⊆ Format.Console.program.rows := by
  have eq : claimRows = rcuReserve := by rfl
  rw [eq]
  intro row hit
  apply descriptorSites
  simp only [descriptorRows,List.mem_append,hit,or_true,true_or]

variable {b : BootConfig} {s z : State} {r : FreeRAM} {img : Image}
    {x : BitVec 32} {a word parent : PAddr}

def cpuCount (b : BootConfig) := BitVec.ofNat 32 b.harts

theorem cpuCount_nat (p : Plan b) : (cpuCount b).toNat = b.harts :=
  Nat.mod_eq_of_lt p.count

/-- Publication, guard release, the link spill and the AMO on the
root reference preserve both globals and the availability of the stack. -/
structure Live (b : BootConfig) (m : Memory) : Prop where
  flag : Report.Word m (phys Probe.rcu.flag) 4 0
  cpus : Report.Word m (phys KA.numCpus) 4 (cpuCount b)
  space : Walk.StackSpace m

theorem live (p : Plan b) (h : Returned img b s z r a x word parent)
    (yes : prepared b = true) : Live b z.mem := by
  obtain ⟨_,done,eq⟩ := h.trace
  obtain ⟨_,prior,out⟩ := done.active yes
  obtain ⟨_,unlocked,resumed⟩ := (prior.done yes).1
  obtain ⟨_,released,post⟩ := resumed.trace
  obtain ⟨_,_,_,pub,_,guard⟩ := released.trace
  have edit := guard.writes
  rw [Guard.counter,pub.gp] at edit
  have high := (prior.rootFrame yes).afterData p
  rw [eq,ite_eq_left yes]
  refine ⟨?_,?_,fun hit => out.writes.has (post.writes.has (edit.has (pub.space hit)))⟩
  · have once := pub.keep (by constructor <;> decide +kernel) unlocked.rcu
      (by decide +kernel) (by decide +kernel)
    exact out.writes.keep (post.writes.keep (edit.keep once (by decide +kernel)) (by decide +kernel))
      (.inr (Nat.le_trans (by decide +kernel) high))
  have cpus := pub.keep (by constructor <;> decide +kernel) unlocked.cpus
    (by decide +kernel) (by decide +kernel)
  exact out.writes.keep (post.writes.keep (edit.keep cpus (by decide +kernel)) (by decide +kernel))
    (.inr (Nat.le_trans (by decide +kernel) high))

def checkpoint (b : BootConfig) : PAddr :=
  if prepared b then Claim.exitPC else resumePC b

def finalState (b : BootConfig) (z : State) : State :=
  if prepared b then afterClaim z 0 else z

theorem acquired (p : Plan b) (h : Returned img b s z r a x word parent)
    (yes : prepared b = true) :
    Report.Word (finalState b z).mem (phys Probe.rcu.flag) 4 1 ∧
    Writes (atLR z).mem (finalState b z).mem (phys Probe.rcu.flag) 4 := by
  rw [finalState,ite_eq_left yes]
  exact claimedWord h yes (live p h yes).flag rfl

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {real : BootImage} {rsw : Nat → BitVec 2} {cfg : MConf}

def finalToken (b : BootConfig) (real : BootImage) (r : FreeRAM)
    (a word parent : PAddr) (cpu : CPU) (rsw : Nat → BitVec 2) : IProp GF :=
  if prepared b then writable b real r a word parent cpu rsw
  else KernelStart.resources b real r a word parent cpu rsw

theorem advance [BootWindow] (cpu : CPU) (hc : Config (GF := GF) cfg)
    (p : Plan b) (ram : b.ram.Within machine.ram) (h : Returned img b s z r a x word parent)
    (small : Kspace.Table.Cursor.wide b.limit = false) :
    Binary.transition phys (KernelStart.resources (GF := GF) b real r a word parent cpu rsw)
      (finalToken b real r a word parent cpu rsw) cpu (finalConfig b a cfg) (resumePC b)
      (z.own cpu) claimRows (checkpoint b) ((finalState b z).own cpu) := by
  unfold finalToken checkpoint finalState
  by_cases yes : prepared b = true
  · simp only [ite_eq_left yes]
    exact afterActivation cpu hc ram h yes small (live p h yes).flag rfl
  simp only [ite_eq_right yes]
  intro elf _
  unfold Binary.resumeAt
  iintro ⟨_,Hc,Hclk,Hp,HT,Hz,HΦ⟩
  iapply HΦ $$ Hc Hclk Hp HT Hz

end M0.Runtime.Late.Rcu
