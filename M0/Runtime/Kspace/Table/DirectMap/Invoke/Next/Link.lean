import M0.Runtime.Kspace.Table.DirectMap.Invoke.Next.Proof

/-! A call to the mapping routine consumes one full page increment.
The remaining physical byte count and the next virtual target are
computed without truncation, including the higher-level case. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Invoke.Next
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open PadIntegral (Read)
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

variable {s t u : State} {d : Nat} {pa target remaining : PAddr} {l : Page}

theorem PostAt.exactSizeAt {c : Mapper} (out : PostAt c s t d pa target remaining l)
    (available : l.width ≤ remaining.toNat)
    (physicalBound : pa.toNat + l.width < 2^64)
    (virtualBound : target.toNat + l.width < 2^64) :
    (t.regs.get (Mapper.len c)).toNat + l.width = remaining.toNat ∧
    (t.regs.get (Mapper.virt c)).toNat = target.toNat + l.width ∧
    (t.regs.get (Mapper.ahead c)).toNat = pa.toNat + l.width := by
  have bounded : l.word ≤ remaining := BitVec.le_def.mpr (Nat.le_trans (Nat.le_of_eq l.bytes) available)
  rw [out.size,out.target,out.following,BitVec.toNat_sub_of_le bounded,
    BitVec.toNat_add,BitVec.toNat_add,l.bytes,Nat.mod_eq_of_lt virtualBound,
    Nat.mod_eq_of_lt physicalBound]
  exact ⟨Nat.sub_add_cancel available,rfl,rfl⟩

theorem Post.exactSize (out : Post s t d pa target remaining l)
    (available : l.width ≤ remaining.toNat)
    (physicalBound : pa.toNat + l.width < 2^64)
    (virtualBound : target.toNat + l.width < 2^64) :
    (t.regs.get 19).toNat + l.width = remaining.toNat ∧
    (t.regs.get 20).toNat = target.toNat + l.width ∧
    (t.regs.get 25).toNat = pa.toNat + l.width :=
  out.exactSizeAt available physicalBound virtualBound

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
include hc bank access

theorem runAt {c : Mapper} (h : ReadyAt c s d pa target remaining l) :
    ∃ t, Binary.path phys K cpu cfg (Mapper.advancePC c) (s.own cpu) (code (Mapper.invoke c))
      exitPC (t.own cpu) ∧ PostAt c s t d pa target remaining l :=
  ⟨_,Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (execute h),post h⟩

theorem run (h : Ready s d pa target remaining l) :
    ∃ t, Binary.path phys K cpu cfg advancePC (s.own cpu) (code invoke) exitPC (t.own cpu) ∧
      Post s t d pa target remaining l :=
  runAt cpu hc bank access h

theorem validAt {c : Mapper} (h : ReadyAt c s d pa target remaining l) :
    (contractAt (GF := GF) cpu c s d pa target remaining l).Valid phys K cpu cfg :=
  Route.valid cpu hc bank access ⟨_,.exactRun (execute h),post h⟩

theorem valid (h : Ready s d pa target remaining l) :
    (contract (GF := GF) cpu s d pa target remaining l).Valid phys K cpu cfg :=
  validAt cpu hc bank access h

end M0.Runtime.Kspace.Table.DirectMap.Invoke.Next
