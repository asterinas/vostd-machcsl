import M0.Code.Advance
import M0.Runtime.Metadata.Borrow.Root.Spec

/-! Compute the page-aligned root address from SATP. The M0 image
constructs and passes four levels to the initial traversal. -/
namespace M0.Runtime.Metadata.Borrow.Root
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Iris
open Acquire (initPC)

set_option maxHeartbeats 900000
set_option maxRecDepth 32768

theorem readback [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    {cfg : MConf} (hc : Config (GF := GF) cfg) : cfg.satp = satp := by
  obtain ⟨_,mode,asid,root,_⟩ := hc.hok
  unfold satp PagingMode.satp
  rw [← mode,← asid,← root,
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
  simp

theorem run (s : State) :
    Early.run (rv_next% initPC [1]) (s.set 10 satp) body imageBank =
      some (dfsPC,⟨result s.regs,s.mem⟩) := by kernel_rfl

theorem postOf (s : State) : Post s ⟨result s.regs,s.mem⟩ := ⟨rfl,rfl,rfl,rfl,rfl⟩

end M0.Runtime.Metadata.Borrow.Root
