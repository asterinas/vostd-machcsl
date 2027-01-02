import MachCSL.Supervisor.BootFetch.Leaf

/-! A new walk caches the global executable PTE with A set.
The dirty bit is unchanged by instruction fetches and loads. -/
namespace MachCSL.BootFetch
open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Std
open Sail LeanRV64D LeanRV64D.Functions

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def entry {n : Nat} (vpn : BitVec n) (ppn : BitVec 44) (d : BitVec 1) (addr : BitVec 64) :
    TLB_Entry :=
  { tlbEntryOf 0#16 vpn ppn (word ppn 1 d) addr with global := true }

def fill {n : Nat} (tlb : Tlb) (vpn : BitVec n) (ppn : BitVec 44) (d : BitVec 1) (addr : BitVec 64) :=
  vectorUpdate tlb (tlbHash vpn) (some (entry vpn ppn d addr))

variable [Board] [TorRam] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

private theorem inserted {n : Nat} (vpn : BitVec n) (ppn : BitVec 44) (d : BitVec 1)
    (addr : BitVec 64) :
    ({ asid := 0#16, global := true, vmid := 0#14, stage := .S_Stage, pbmt := .PBMT_PMA,
       vpn := BitVec.signExtend 47 (vpn &&& ~~~BitVec.setWidth n (ones (n := 0))),
       levelMask := BitVec.setWidth 47 (ones (n := 0)),
       ppn := ppn &&& ~~~BitVec.setWidth 44 (ones (n := 0)), pte := word ppn 1 d,
       pteAddr := physaddr.Physaddr addr } : TLB_Entry) = entry vpn ppn d addr :=
  congrArg (fun ent : TLB_Entry => { ent with global := true })
    (tlbEntryOf_mk' vpn ppn (word ppn 1 d) addr)

theorem add (m : PagingMode) (cpu : CPU) (tlb : Tlb) (vpn : BitVec m.vpnBits)
    (ppn : BitVec 44) (d : BitVec 1) (addr : BitVec 64) (Φ : Unit → IProp GF) :
    Register.tlb ↦ᵣ[cpu] tlb ∗
    ▷ (Register.tlb ↦ᵣ[cpu] (fill tlb vpn ppn d addr) -∗ Φ ())
    ⊢ swp cpu (m.add_to_TLB 0#16 vpn ppn (word ppn 1 d) (.Physaddr addr) 0 true) Φ := by
  iintro ⟨Htlb,HΦ⟩
  unfold PagingMode.add_to_TLB Functions.add_to_TLB fill
  rw [m.tlbHash_eq]
  cases m
  all_goals
    swp_run 40
    reduce_closed_widths
    erw [inserted vpn]
    unfold tlb_add_callback
    iapply HΦ $$ Htlb

omit [TorRam] in
theorem hit (kind : Operation) (m : PagingMode) (cpu : CPU) (dq : DFrac) (c : MConf)
    (vpn : BitVec m.vpnBits) (mxr do_sum : Bool) (i : Nat) (addr : BitVec 64)
    (ppn : BitVec 44) (d : BitVec 1)
    (use : update_PTE_Bits (tlb_get_pte 8 (entry vpn ppn d addr)) kind.access .S_Stage = pure none)
    (Φ : Result (BitVec 44 × page_based_mem_type × Unit) (PTW_Error × Unit) → IProp GF) :
    confCells cpu dq .Supervisor c ∗
    (confCells cpu dq .Supervisor c -∗ Φ (.Ok (ppn,.PBMT_PMA,())))
    ⊢ swp cpu (m.translate_TLB_hit 0#16 vpn kind.access .Supervisor mxr do_sum () i
        (entry vpn ppn d addr)) Φ := by
  have ppnEq : tlb_get_ppn m.width (entry vpn ppn d addr) vpn = ppn :=
    m.tlb_get_ppn_tlbEntryOf 0#16 vpn ppn (word ppn 1 d) addr vpn
  have pteEq : tlb_get_pte 8 (entry vpn ppn d addr) = word ppn 1 d :=
    tlb_get_pte_tlbEntryOf 0#16 vpn ppn _ addr
  rw [pteEq] at use
  have pbmtEq : tlb_get_pbmt (entry vpn ppn d addr) = .PBMT_PMA := rfl
  iintro ⟨Hc,HΦ⟩
  unfold PagingMode.translate_TLB_hit Functions.translate_TLB_hit
  cases m
  all_goals
    simp only [PagingMode.width] at ppnEq ⊢
    reduce_closed_widths
    swp_run 20
    erw [pteEq,ext,valid,permits]
    swp_run 40
    unfold update_and_write_pte
    erw [use,ppnEq,pbmtEq]
    swp_run 20
    iapply HΦ $$ Hc

end MachCSL.BootFetch
