import M0.Runtime.Kspace.Table.DirectMap.PTE.Setup.Proof

/-! Transfer the two one-byte flag facts from memory ownership.
The descriptor access uses the active translation tree and the
same load rule as the allocator. No extra disjointness premise is
needed for the flags. -/
namespace M0.Runtime.Kspace.Table.DirectMap.PTE.Setup
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open Iris
open PadIntegral (Read)

set_option maxRecDepth 65536
set_option maxHeartbeats 1950000

variable {s t u v : State} {b : BootConfig} {d n : Nat} {l : Page} {a guard pte idx : PAddr} {m : Memory} {exec : Bool}

variable {old pa va : PAddr} {i : Nat}

theorem Flags.pushedBytes (bytes : Flags s.mem d exec) (h : Ready b s a d l old pa i va exec) :
    Flags (current s d l pa).mem d exec := by
  have r := h.layout
  have keep (i : Nat) {x : BitVec 8}
      (w : Read imageBank s.mem (Stack.addr d + BitVec.ofNat 64 i) 1 x)
      (small : i ≤ 216 := by decide) :
      Read imageBank (current s d l pa).mem (Stack.addr d + BitVec.ofNat 64 i) 1 x := by
    have pos := (Invoke.single h.room h.space i small).offset
    exact ⟨w.1,(r.pushEdit s).keep w.2 (.inl (Nat.le_trans r.before (by rw [pos]; omega)))⟩
  exact ⟨keep 210 bytes.low,keep 211 bytes.high⟩

open Iris.BI Iris.ProofMode

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2}
    (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram)
include hc image

theorem beginPath {K : IProp GF} (access : Mapped.Access cpu cfg K)
    (h : Ready b s a d l old pa i va exec) :
    Binary.path phys K cpu cfg entry (s.own cpu) (code prepare) levelPC
      ((located (staged s d l pa exec) a).own cpu) := by
  have facts := parts (GF := GF) h.room h.space h.request
  intro code valid
  unfold Binary.resumeAt State.own
  iintro ⟨Hw,Hc,Hclk,Hp,HT,⟨Hr,Hm⟩,HΦ⟩
  ihave %bytes := facts $$ Hm
  have head := Early.run_pathWith image cpu cfg hc access _ _ _ _ _
    (prepareRun h (bytes.pushedBytes h))
  have step := head code valid
  unfold Binary.resumeAt State.own at step
  iapply step
  iframe Hw Hc Hclk Hp HT Hr Hm HΦ

variable (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
include p cov ram

theorem run (h : Ready b s a d l old pa i va exec) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg entry (s.own cpu)
      rows exitPC (t.own cpu) ∧ Post s t a d l old i := by
  have access := Tree.access cpu hc b rsw
  have head := beginPath cpu hc image access h
  have field := AllocEntry.loadLevel (s := located (staged s d l pa exec) a) (rsw := rsw)
    cpu hc p cov ram h.frame levelPC level 15 17 rfl (descriptorLevel h p)
  have tail := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (confirmRun h)
  exact ⟨_,(head.append field).append tail,post h⟩

theorem valid (h : Ready b s a d l old pa i va exec) :
    (contract (GF := GF) cpu s a d l old i).Valid phys (Tree.token cpu b rsw) cpu cfg := by
  obtain ⟨t,path,out⟩ := run (rsw := rsw) cpu hc image p cov ram h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact out

end M0.Runtime.Kspace.Table.DirectMap.PTE.Setup
