import M0.Runtime.Kspace.Table.Boot.KernelResume.Fence.Spec

/-! Machine effects of the ASID-specific and the full supervisor fence.
Both preserve the state, including the acquired reference count. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelResume.Fence
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode
open Activate (fencePC flushPC finishPC)

set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

theorem clean (tlb : Tlb) : Clean (tlbSFlush tlb 64) := by
  intro i e slot stage
  rw [tlbSFlush_get,ite_eq_left i.isLt] at slot
  cases eq : tlb[i.val] with
  | none => simp [eq,retainOtherStage] at slot
  | some old =>
    rw [eq,retainOtherStage] at slot
    split at slot
    · contradiction
    next retained =>
      obtain rfl := Option.some.inj slot
      rw [stage] at retained
      exact retained (by rfl)

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf} {s : State} {path : OwnedPath} {a d : BitVec 1}

theorem first (cpu : CPU) (ok : SConfPhys (GF := GF) cfg false) (zero : s.regs.get 11 = 0) :
    execSpecPP (GF := GF) cpu (.own 1) .Supervisor cfg .Supervisor cfg
      select.op.ast fencePC (select.npc fencePC) flushPC
      iprop(token cpu path a d ∗ s.own cpu) iprop(token cpu path a d ∗ s.own cpu) := by
  rw [show select.op.ast = .SFENCE_VMA (.Regidx 0#5,.Regidx 11) by rfl,
    show select.npc fencePC = flushPC by rfl]
  intro Φ
  unfold token BootFetch.token State.own
  iintro ⟨Hc,Hp,Hn,⟨⟨Htok,Hptr,%a',%tlb,Hleaf,Htlb,%⟨old,mixed⟩⟩,Hr,Hm⟩,HΦ⟩
  have step := BootFetch.fenceAsid cpu cfg false ok fencePC flushPC s.regs 11 (by decide) tlb
  rw [zero,show BitVec.extractLsb' 0 16 (0 : PAddr) = 0 by rfl] at step
  iapply step Φ
  iframe Hc Hp Hn Hr Htlb
  inext
  iintro Hc Hp Hn ⟨Hr,Htlb⟩
  iapply HΦ $$ Hc Hp Hn
  iframe Hr Hm Htok Hptr
  iexists a',BootFetch.clear 0 tlb 64
  iframe Hleaf Htlb
  ipureintro
  exact ⟨old,mixed.invalidate (BootFetch.clear_sub 0 tlb 64)⟩

theorem second (cpu : CPU) (ok : SConfPhys (GF := GF) cfg false) (s : State) :
    execSpecPP (GF := GF) cpu (.own 1) .Supervisor cfg .Supervisor cfg
      full.op.ast flushPC (full.npc flushPC) finishPC
      iprop(token cpu path a d ∗ s.own cpu) iprop(cleared cpu path a d ∗ s.own cpu) := by
  rw [show full.op.ast = .SFENCE_VMA (.Regidx 0#5,.Regidx 0#5) by rfl,
    show full.npc flushPC = finishPC by rfl]
  intro Φ
  unfold token BootFetch.token cleared State.own
  rw [show PagingMode.sv48.rootLevel = 3 from rfl]
  iintro ⟨Hc,Hp,Hn,⟨⟨Htok,Hptr,%a',%tlb,Hleaf,Htlb,%⟨old,_⟩⟩,Hr,Hm⟩,HΦ⟩
  iapply execSpecF_sfence_vma cpu cfg false ok flushPC finishPC s.regs tlb Φ
  iframe Hc Hp Hn Hr Htlb
  inext
  iintro Hc Hp Hn ⟨Hr,Htlb⟩
  iapply HΦ $$ Hc Hp Hn
  iframe Hr Hm Htok Hptr
  iexists a',tlbSFlush tlb 64
  iframe Hleaf Htlb
  ipureintro
  exact ⟨old,clean tlb⟩

end M0.Runtime.Kspace.Table.Boot.KernelResume.Fence
