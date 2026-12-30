import M0.Runtime.Kspace.Table.DirectMap.Invoke.Proof

/-! A call to the mapping routine consumes one full page increment.
The remaining physical byte count and the next virtual target are
computed without truncation, including the higher-level case. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Invoke
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open PadIntegral (Read)
open Cursor.Dfs.Start (Depth)
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

variable {s t u : State} {d : Nat} {limit : PAddr} {l : Depth} {m n : Memory}

theorem Post.exactSize (out : Post s t d limit l) (h : Ready s d limit l) :
    (t.regs.get 19).toNat + l.width = limit.toNat ∧
    (t.regs.get 20).toNat = (direct 0).toNat + l.width ∧
    (t.regs.get 25).toNat = l.width := by
  have inside : l.width ≤ limit.toNat := by rw [h.chosen]; exact fits h.range
  have word : l.word.toNat = l.width := by cases l <;> decide +kernel
  have bounded : l.word ≤ limit := BitVec.le_def.mpr (Nat.le_trans (Nat.le_of_eq word) inside)
  have := h.range.high
  rw [out.size,out.target,out.following,BitVec.toNat_sub_of_le bounded,BitVec.toNat_add,word,
    show (direct 0).toNat = 0xffff800000000000 from rfl,Nat.mod_eq_of_lt (by omega)]
  exact ⟨Nat.sub_add_cancel inside,rfl,rfl⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
include hc bank access

theorem run (h : Ready s d limit l) :
    ∃ t, Binary.path phys K cpu cfg advancePC (s.own cpu) (code invoke) exitPC (t.own cpu) ∧
      Post s t d limit l :=
  ⟨_,Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (execute h),post h⟩

theorem valid (h : Ready s d limit l) :
    (contract (GF := GF) cpu s d limit l).Valid phys K cpu cfg :=
  Route.valid cpu hc bank access ⟨_,.exactRun (execute h),post h⟩

end M0.Runtime.Kspace.Table.DirectMap.Invoke
