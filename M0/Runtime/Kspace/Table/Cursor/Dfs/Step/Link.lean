import M0.Runtime.Kspace.Table.Cursor.Dfs.Step.Proof

/-! Both recursive and empty walks can feed the loop back-edge.
Only the six iteration registers are needed on entry. -/
namespace M0.Runtime.Kspace.Table.Cursor.Dfs.Step
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow Iris

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

open Start (Slice)

variable {b : BootConfig} {s t : State} {a : PAddr} {i d : Nat} {r : Slice}

open Iris.BI Iris.ProofMode

theorem Point.retained (h : Point s a r i)
    (keep : ∀ k ∈ [20,22,23,24,25,26], t.regs.get k = s.regs.get k) : Point t a r i :=
  ⟨(keep 23 (by decide)).trans h.ptr,(keep 25 (by decide)).trans h.left,
    (keep 26 (by decide)).trans h.count,(keep 22 (by decide)).trans h.stride,
    (keep 20 (by decide)).trans h.current,(keep 24 (by decide)).trans h.following⟩

theorem Ready.start (h : Start.Ready b s a d r) (out : Start.Post b s t a d r) :
    Ready t a r r.first := by
  obtain ⟨more,limit⟩ := Start.Slice.indices h.valid
  refine ⟨⟨out.ptr,out.left,out.count,out.stride,out.current,?_⟩,more,limit⟩
  rw [out.following,lower,BitVec.ofNat_add,BitVec.mul_comm]
  rfl

theorem Ready.read {bank : RamBank} (h : Ready s a r i) (region : Memset.Region bank a 4096) :
    Read.Ready bank s a i :=
  ⟨region,Nat.lt_of_lt_of_le h.more h.limit,h.ptr,h.left⟩

theorem Ready.afterRead {value : PAddr} (h : Ready s a r i) (read : Read.Post s t value) :
    Ready t a r i := by
  have safe : ∀ k ∈ ([20,22,23,24,25,26] : List (BitVec 5)), k ∉ [10,11] := by decide +kernel
  exact ⟨h.toPoint.retained fun k member => read.keeps k (safe k member),h.more,h.limit⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {K : IProp GF} {cfg : MConf} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
include hc image access

theorem run (h : Ready s a r i) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows (exitPC r i) (t.own cpu) ∧
      Post s t a r i :=
  ⟨_,Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (stepRun h),post h⟩

theorem valid (h : Ready s a r i) : (contract (GF := GF) cpu s a r i).Valid phys K cpu cfg := by
  obtain ⟨t,path,out⟩ := run cpu hc image access h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact out

end M0.Runtime.Kspace.Table.Cursor.Dfs.Step
