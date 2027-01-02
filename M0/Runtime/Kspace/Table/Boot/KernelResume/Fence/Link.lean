import M0.Runtime.Kspace.Table.Boot.KernelResume.Fence.Proof

/-! Fetch and execute both fences through the new Sv48 root, accounting
for the old bootstrap translation until a fence actually removes it. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelResume.Fence
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode
open Activate (fencePC flushPC finishPC)

set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

theorem included : rows ⊆ Activate.reserve := by
  intro x hit
  apply List.mem_append_right
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl
  · exact .tail _ (.head _)
  exact .tail _ (.tail _ (.head _))

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf} {s : State} {path : OwnedPath} {a d : BitVec 1}

theorem fetch (cpu : CPU) (hc : Switch.Configured (GF := GF) cfg (path.base 3))
    (ok : path.valid vpn 3) (va pa : PAddr)
    (addr : PagingMode.sv48.canonical va ∧ PagingMode.sv48.vpnOf va = vpn ∧ paOf ppn va = pa
      := by decide +kernel) :
    transSpecX cpu cfg (token (GF := GF) cpu path a d) va pa := by
  obtain ⟨can,eq,rfl⟩ := addr
  have valid : path.valid (PagingMode.sv48.vpnOf va) PagingMode.sv48.rootLevel := by
    rw [eq]
    exact ok
  have rule := BootFetch.translate cpu cfg .sv48 path hc.hok va can valid ppn a d
  rw [eq] at rule
  exact rule

theorem valid (cpu : CPU) (hc : Switch.Configured (GF := GF) cfg (path.base 3))
    (ok : path.valid vpn 3) (zero : s.regs.get 11 = 0) :
    contract (GF := GF) cpu cfg s path a d := by
  have sel : Binary.path phys (token (GF := GF) cpu path a d) cpu cfg fencePC
      (s.own cpu) [(fencePC,select)] flushPC (s.own cpu) :=
    Binary.step (i := select) hc.hok.1 hc.hmie hc.he (BootWindow.ram (by decide +kernel))
      (by decide +kernel) (by decide +kernel)
      (fetch cpu hc ok fencePC (phys fencePC))
      (fetch cpu hc ok (fencePC+2) (phys fencePC+2))
      (first cpu hc.hok.1 zero) (Binary.done cpu cfg _ _)
  have all : Binary.transition phys (token (GF := GF) cpu path a d) (cleared cpu path a d) cpu cfg
      flushPC (s.own cpu) [(flushPC,full)] finishPC (s.own cpu) :=
    Binary.stepChange (i := full) hc.hok.1 hc.hmie hc.he (BootWindow.ram (by decide +kernel))
      (by decide +kernel) (by decide +kernel)
      (fetch cpu hc ok flushPC (phys flushPC))
      (fetch cpu hc ok (flushPC+2) (phys flushPC+2))
      (second cpu hc.hok.1 s) (Binary.done cpu cfg _ _)
  intro img good
  change Binary.codeOK phys img ([(fencePC,select)] ++ [(flushPC,full)]) = true at good
  rw [Binary.codeOK_append,Bool.and_eq_true] at good
  change Binary.windows phys img ([(fencePC,select)] ++ [(flushPC,full)]) ∗ _ ⊢ _
  iintro ⟨Hw,Hc,Hclk,Hp,HT,HP,HΦ⟩
  icases Binary.windows_append phys img [(fencePC,select)] [(flushPC,full)] $$ Hw with ⟨Hx,Hy⟩
  iapply sel img good.1
  iframe Hx Hc Hclk Hp HT HP
  unfold Binary.resumeAt
  iintro Hc Hclk Hp HT HP
  specialize all img good.2
  unfold Binary.resumeAt at all
  iapply all
  iframe Hy Hc Hclk Hp HT HP HΦ

end M0.Runtime.Kspace.Table.Boot.KernelResume.Fence
