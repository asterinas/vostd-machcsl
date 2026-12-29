import MachCSL.Supervisor.Walk
import MachCSL.Supervisor.Update

/-! An S-stage level-zero entry carries the G bit returned by the
walk. Cached permissions depend on the access but not on this bit.
A hit that needs an A/D update is handled by the walk path. -/
namespace MachCSL.SupervisorLeaf
open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Std
open Sail LeanRV64D LeanRV64D.Functions

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def entry (l : SupervisorLeaf) {n : Nat} (vpn : BitVec n) (a d : BitVec 1) (addr : BitVec 64) :
    TLB_Entry :=
  { tlbEntryOf 0#16 vpn l.ppn (l.word a d) addr with global := l.global }

def fill (l : SupervisorLeaf) {n : Nat} (tlb : Tlb) (vpn : BitVec n) (a d : BitVec 1)
    (addr : BitVec 64) : Tlb :=
  vectorUpdate tlb (tlbHash vpn) (some (l.entry vpn a d addr))

/-- Cached A/D bits may lag behind newer hardware writes to the PTE. -/
def cached (l : SupervisorLeaf) {n : Nat} (tlb : Tlb) (vpn : BitVec n) (addr : BitVec 64) : Prop :=
  ∀ ent, tlb[tlbHash vpn]'(tlbHash_lt vpn) = some ent →
    match_TLB_Entry ent 0#16 0#14 (BitVec.signExtend 47 vpn) .S_Stage = true →
    ∃ a d, ent = l.entry vpn a d addr

theorem pte_entry (l : SupervisorLeaf) {n : Nat} (vpn : BitVec n) (a d : BitVec 1) (addr : BitVec 64) :
    tlb_get_pte 8 (l.entry vpn a d addr) = l.word a d :=
  tlb_get_pte_tlbEntryOf 0#16 vpn l.ppn _ addr

theorem ppn_entry (l : SupervisorLeaf) (m : PagingMode) (vpn : BitVec m.vpnBits)
    (a d : BitVec 1) (addr : BitVec 64) :
    tlb_get_ppn m.width (l.entry vpn a d addr) vpn = l.ppn :=
  m.tlb_get_ppn_tlbEntryOf 0#16 vpn l.ppn (l.word a d) addr vpn

theorem pbmt_entry (l : SupervisorLeaf) {n : Nat} (vpn : BitVec n) (a d : BitVec 1) (addr : BitVec 64) :
    tlb_get_pbmt (l.entry vpn a d addr) = .PBMT_PMA := rfl

private theorem entry_mk [Board] [TorRam] (l : SupervisorLeaf) {n : Nat} (vpn : BitVec n)
    (a d : BitVec 1) (addr : BitVec 64) :
    ({ asid := 0#16, global := l.global, vmid := 0#14, stage := .S_Stage, pbmt := .PBMT_PMA,
       vpn := BitVec.signExtend 47 (vpn &&& ~~~BitVec.setWidth n (ones (n := 0))),
       levelMask := BitVec.setWidth 47 (ones (n := 0)),
       ppn := l.ppn &&& ~~~BitVec.setWidth 44 (ones (n := 0)), pte := l.word a d,
       pteAddr := physaddr.Physaddr addr } : TLB_Entry) = l.entry vpn a d addr :=
  congrArg (fun ent : TLB_Entry => { ent with global := l.global })
    (tlbEntryOf_mk' vpn l.ppn (l.word a d) addr)

variable [Board] [TorRam] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

theorem add (l : SupervisorLeaf) (m : PagingMode) (cpu : CPU) (tlb : Tlb)
    (vpn : BitVec m.vpnBits) (a d : BitVec 1) (addr : BitVec 64) (Φ : Unit → IProp GF) :
    Register.tlb ↦ᵣ[cpu] tlb ∗
    ▷ (Register.tlb ↦ᵣ[cpu] (l.fill tlb vpn a d addr) -∗ Φ ())
    ⊢ swp cpu (m.add_to_TLB 0#16 vpn l.ppn (l.word a d) (.Physaddr addr) 0 l.global) Φ := by
  iintro ⟨Htlb,HΦ⟩
  unfold PagingMode.add_to_TLB Functions.add_to_TLB fill
  rw [m.tlbHash_eq]
  cases m
  all_goals
    swp_run 40
    reduce_closed_widths
    erw [l.entry_mk vpn]
    unfold tlb_add_callback
    iapply HΦ $$ Htlb

theorem hit (l : SupervisorLeaf) (m : PagingMode) (cpu : CPU) (dq : DFrac) (c : MConf)
    (vpn : BitVec m.vpnBits) (acc : MemoryAccessType mem_payload) (hacc : kernelAccess acc)
    (mxr do_sum : Bool) (i : Nat) (addr : BitVec 64) (a d : BitVec 1)
    (allow : l.perm.allows acc = true)
    (usable : update_PTE_Bits (l.word a d) acc .S_Stage = pure none) (u : Unit)
    (Φ : Result (BitVec 44 × page_based_mem_type × Unit) (PTW_Error × Unit) → IProp GF) :
    confCells cpu dq .Supervisor c ∗
    (confCells cpu dq .Supervisor c -∗ Φ (.Ok (l.ppn,.PBMT_PMA,u)))
    ⊢ swp cpu (m.translate_TLB_hit 0#16 vpn acc .Supervisor mxr do_sum u i
        (l.entry vpn a d addr)) Φ := by
  have PPN := l.ppn_entry m vpn a d addr
  iintro ⟨Hc,HΦ⟩
  unfold PagingMode.translate_TLB_hit Functions.translate_TLB_hit
  cases m
  all_goals
    simp only [PagingMode.width] at PPN ⊢
    reduce_closed_widths
    swp_run 20
    erw [l.pte_entry]
    erw [l.ext_word,l.word_valid,l.permission]
    swp_run 20
    iapply swp_bind
    iapply swp_check_PTE_permission_kLeaf cpu acc hacc mxr do_sum l.ppn l.perm a d allow
    swp_run 20
    unfold update_and_write_pte
    erw [usable,PPN,l.pbmt_entry]
    swp_run 20
    iapply HΦ $$ Hc

end MachCSL.SupervisorLeaf
