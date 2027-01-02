import M0.Runtime.Late.Rcu.Caller
import M0.Runtime.Late.Rcu.Claim.Result

/-! The first writes after activation use the permanent page table.
The old read invariant implies the write invariant. Subsequent page walks
can update both the accessed and dirty bits. -/
namespace M0.Runtime.Late.Rcu
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode
open Kspace.Table.Boot

set_option maxHeartbeats 1200000
set_option maxRecDepth 65536

open KernelStart

def claimRows := coldRows ++ Claim.code
def afterClaim (z : State) (w : BitVec 32) := Claim.claimed (atLR z) Probe.rcu.flag w

variable {b : BootConfig} {s z : State} {r : FreeRAM} {img : Image}
    {x w : BitVec 32} {a word parent : PAddr}

theorem claimReady (h : Returned img b s z r a x word parent) (yes : prepared b = true)
    (flagWord : Report.Word z.mem (phys Probe.rcu.flag) 4 w) :
    Claim.Ready (atLR z) Probe.rcu.flag w := by
  obtain ⟨post,flag,unchanged⟩ := beforeLR h yes flagWord
  exact ⟨flag,post.mask,post.one,Probe.rcuLinked.data,by decide +kernel,
    by decide +kernel,by decide +kernel,unchanged⟩

theorem claimedWord (h : Returned img b s z r a x word parent) (yes : prepared b = true)
    (flagWord : Report.Word z.mem (phys Probe.rcu.flag) 4 w)
    (cold : nthByte (n := 4) w 0 = 0) :
    Report.Word (afterClaim z w).mem (phys Probe.rcu.flag) 4 (1 ^^^ w) ∧
      Writes (atLR z).mem (afterClaim z w).mem (phys Probe.rcu.flag) 4 := by
  have post := Claim.changedOnly (claimReady h yes flagWord)
  rw [Claim.writtenEq cold] at post
  exact post

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {real : BootImage} {rsw : Nat → BitVec 2}
    {cfg : MConf} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (ram : b.ram.Within machine.ram) (h : Returned img b s z r a x word parent)
    (yes : prepared b = true) (small : Kspace.Table.Cursor.wide b.limit = false)
include hc ram h yes small

theorem access :
    Access cpu (finalConfig b a cfg) (writable (GF := GF) b real r a word parent cpu rsw) := by
  obtain ⟨_,done,_⟩ := h.trace
  exact ⟨⟨writeCtx cpu,writeFetch cpu hc ram done yes small,writeLoad cpu hc ram done yes small⟩,
    imageStore cpu hc ram done yes small⟩

theorem afterActivation (flagWord : Report.Word z.mem (phys Probe.rcu.flag) 4 w)
    (cold : nthByte (n := 4) w 0 = 0) :
    Binary.transition phys (KernelStart.resources (GF := GF) b real r a word parent cpu rsw)
      (writable b real r a word parent cpu rsw) cpu (finalConfig b a cfg) (resumePC b)
      (z.own cpu) claimRows Claim.exitPC ((afterClaim z w).own cpu) := by
  have installed := (Probe.installed (real := real) (rsw := rsw) cpu hc ram h yes small).1
  have a := access (real := real) (rsw := rsw) cpu hc ram h yes small
  intro elf ok
  have claim := Claim.claimValid installed a (claimReady h yes flagWord) (Claim.lowZero cold)
  simp only [Binary.Contract.Valid,Claim.claim] at claim
  have path := (toLR installed a h yes flagWord cold).append claim elf ok
  rw [claimRows,afterClaim,resumePC,KernelStart.resources,resumePages,ite_eq_left yes,ite_eq_left yes]
  iintro ⟨Hw,Hc,Hclk,Hp,HK,Hz,HΦ⟩
  ihave HT := writableOf $$ HK
  iapply path
  iframe Hw Hc Hclk Hp HT Hz HΦ

end M0.Runtime.Late.Rcu
