import M0.Runtime.Kspace.Table.Boot.KernelResume.Return.Proof

/-! The epilogue uses only the eight-byte fetch interval beginning at
the load. Its destination can be any saved return PC. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelResume.Return
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode
open Activate (finishPC)

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

theorem included : rows ⊆ Activate.reserve := by
  have tail : rows = code Activate.finish := by kernel_rfl
  rw [tail]
  exact List.Subset.trans (List.subset_append_right ..) (List.subset_append_right ..)

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {cpu : CPU} {K : IProp GF} {sp link : PAddr} {s : State}
    {root : BitVec 44}

omit [BootWindow] in
private theorem fetch (access : Access cpu cfg K sp) (va pa : PAddr)
    (bounds : finishPC.toNat ≤ va.toNat ∧ va.toNat < finishPC.toNat + 8 ∧ phys va = pa :=
      by decide +kernel) : transSpecX cpu cfg K va pa := by
  rw [← bounds.2.2]
  exact access.fetch va bounds.1 bounds.2.1

theorem valid (hc : Switch.Configured (GF := GF) cfg root) (image : imageBank.Within machine.ram)
    (access : Access cpu cfg K sp) (h : Ready s sp link) :
    (contract (GF := GF) cpu s sp link).Valid phys K cpu cfg := by
  unfold Binary.Contract.Valid
  dsimp only [contract,rows]
  refine Binary.step hc.hok.1 hc.hmie hc.he (BootWindow.ram (by decide +kernel))
    (by decide +kernel) (by decide +kernel)
    (fetch access finishPC (phys finishPC))
    (fetch access (finishPC+2) (phys finishPC+2))
    (read hc image access h) ?_
  refine Binary.step hc.hok.1 hc.hmie hc.he (BootWindow.ram (by decide +kernel))
    (by decide +kernel) (by decide +kernel)
    (fetch access adjustPC (phys adjustPC))
    (fetch access (adjustPC+2) (phys adjustPC+2))
    (adjust h) ?_
  exact Binary.step hc.hok.1 hc.hmie hc.he (BootWindow.ram (by decide +kernel))
    (by decide +kernel) (by decide +kernel)
    (fetch access retPC (phys retPC))
    (fetch access (retPC+2) (phys retPC+2))
    (jump hc s sp link) (Binary.done cpu cfg _ _)

end M0.Runtime.Kspace.Table.Boot.KernelResume.Return
