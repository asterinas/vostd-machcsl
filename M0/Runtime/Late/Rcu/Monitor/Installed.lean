import M0.Runtime.Late.Rcu.Reserve
import M0.Runtime.Late.Rcu.Monitor.Call

/-! Recover all five stack slots and the CPU count from the caller.
The launch continuation uses the same checked code on both branches. -/
namespace M0.Runtime.Late.Rcu.Monitor
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode
open Kspace.Table.Boot

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

open KernelStart

variable {b : BootConfig} {img : Image} {s z : State} {r : FreeRAM}
    {x : BitVec 32} {a word parent : PAddr}

def stackTop := frame KernelExit.callerSP

theorem reserved (n : BitVec 32) : rows n ⊆ Format.Console.program.rows := by
  have eq : monitorReserve = callRows ++ (commonRows ++ growRows) := by rfl
  intro row hit
  apply descriptorSites
  apply List.mem_append_left
  apply List.mem_append_right
  rw [eq]
  unfold rows tailRows at hit
  split at hit
  · simp only [List.append_nil,List.mem_append] at hit
    exact hit.elim (List.mem_append_left _) (fun h => List.mem_append_right _ (List.mem_append_left _ h))
  exact hit

def checkpoint (b : BootConfig) : PAddr :=
  if prepared b then stop (cpuCount b) else KernelStart.resumePC b

def finalState (b : BootConfig) (z : State) : State :=
  if prepared b then finish (afterClaim z 0) stackTop (cpuCount b) else z

theorem destinationOf (p : Plan b) (yes : prepared b = true) :
    checkpoint b = if b.harts ≤ 128 then inlineStartPC else KA.monitorGrow := by
  simp only [checkpoint,ite_eq_left yes,stop,cpuCount_nat p]

theorem capacityOf (p : Plan b) (yes : prepared b = true) (z : State) :
    ((finalState b z).regs.get 9).toNat = (b.harts + 63) / 64 := by
  rw [finalState,ite_eq_left yes,(capacityAtExit _ _ _).1,cpuCount_nat p]

theorem claimSpace (p : Plan b) (h : Returned img b s z r a x word parent)
    (yes : prepared b = true) : Walk.StackSpace (afterClaim z 0).mem := by
  have l := live p h yes
  obtain ⟨_,ra,fp⟩ := (callerReady h yes).post.writes
  have claim := (claimedWord h yes l.flag rfl).2
  intro addr hit
  exact claim.has (fp.has (ra.has (l.space hit)))

theorem ready (p : Plan b) (h : Returned img b s z r a x word parent) (yes : prepared b = true)
    : Ready (afterClaim z 0) stackTop (cpuCount b) := by
  have l := live p h yes
  obtain ⟨_,ra,fp⟩ := (callerReady h yes).post.writes
  have claim := (claimedWord h yes l.flag rfl).2
  have space : Walk.StackSpace (afterClaim z 0).mem := claimSpace p h yes
  refine ⟨rfl,?_,claim.keep (fp.keep (ra.keep l.cpus (by decide +kernel)) (by decide +kernel))
    (by decide +kernel),?_⟩
  · intro off hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
        space (by decide +kernel)⟩
  intro off hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl | rfl <;> decide +kernel

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {real : BootImage} {rsw : Nat → BitVec 2} {cfg : MConf}

theorem advance (cpu : CPU) (hc : Config (GF := GF) cfg) (p : Plan b)
    (ram : b.ram.Within machine.ram) (h : Returned img b s z r a x word parent)
    (small : Kspace.Table.Cursor.wide b.limit = false) :
    Binary.path phys (finalToken (GF := GF) b real r a word parent cpu rsw)
      cpu (finalConfig b a cfg) (Rcu.checkpoint b) ((Rcu.finalState b z).own cpu)
      (rows (cpuCount b)) (checkpoint b) ((finalState b z).own cpu) := by
  unfold checkpoint finalState Rcu.checkpoint Rcu.finalState
  by_cases yes : prepared b = true
  · simp only [ite_eq_left yes,finalToken]
    have installed := (Probe.installed (real := real) (rsw := rsw) cpu hc ram h yes small).1
    exact construct installed (access cpu hc ram h yes small) rfl (ready p h yes)
  simp only [ite_eq_right yes]
  intro elf _
  unfold Binary.resumeAt
  iintro ⟨_,Hc,Hclk,Hp,HT,Hz,HΦ⟩
  iapply HΦ $$ Hc Hclk Hp HT Hz

end M0.Runtime.Late.Rcu.Monitor
