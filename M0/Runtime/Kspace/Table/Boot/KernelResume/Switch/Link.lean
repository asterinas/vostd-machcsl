import M0.Runtime.Kspace.Table.Boot.KernelResume.Switch.Proof

/-! Reuse a caller's state predicate after SATP is written. The change
does not touch the register file, descriptor count or saved link slot. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelResume.Switch
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode
open Activate (satpPC)

set_option maxRecDepth 65536
set_option maxHeartbeats 2500000

theorem included : Activate.rows ++ rows ⊆ Activate.reserve := by
  unfold Activate.reserve
  apply List.append_subset.mpr
  refine ⟨List.subset_append_left ..,?_⟩
  intro x hit
  rw [rows,List.mem_singleton] at hit
  subst x
  exact List.mem_append_right _ (.head _)

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {b : BootConfig} {t u : State} {a n : PAddr}
    {rsw : Nat → BitVec 2}

theorem fromPrepared (cpu : CPU) (hc : Config (GF := GF) cfg)
    (h : Activate.Prepared b t u a n) (small : n < Activate.maximum) :
    contract cpu (Tree.token (GF := GF) cpu b rsw) cfg u (Tree.ppn a) :=
  valid cpu hc (Tree.access cpu hc b rsw) (h.normal small).1

/-- Append the CSR instruction to any producer of the root value. -/
theorem after {K P : IProp GF} {pc : PAddr} {xs : Binary.Code} {root : BitVec 44}
    {Post : State → Prop} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (access : Access cpu cfg K)
    (path : Binary.path phys K cpu cfg pc P xs satpPC
      iprop(∃ s : State, ⌜Post s⌝ ∗ s.own cpu))
    (ready : ∀ {s}, Post s → s.regs.get 10 = PagingMode.sv48.satp root) :
    changes cpu K cfg (installed cfg root) pc P (xs ++ rows) fencePC
      iprop(∃ s : State, ⌜Post s⌝ ∗ s.own cpu) := by
  intro img ok
  rw [Binary.codeOK_append,Bool.and_eq_true] at ok
  iintro ⟨Hw,Hc,Hclk,Hp,HT,HP,HΦ⟩
  icases Binary.windows_append phys img xs rows $$ Hw with ⟨Hx,Hy⟩
  iapply (path img ok.1)
  iframe Hx Hc Hclk Hp HT HP
  unfold Binary.resumeAt
  iintro Hc Hclk Hp HT ⟨%s,%post,Hs⟩
  have step := valid cpu hc access (ready post) img ok.2
  unfold Binary.resumeAt at step
  iapply step
  iframe Hy Hc Hclk Hp HT Hs
  iintro Hc Hclk Hp HT Hs
  iapply HΦ $$ Hc Hclk Hp HT
  iexists s
  iframe Hs
  ipureintro
  exact post

end M0.Runtime.Kspace.Table.Boot.KernelResume.Switch
