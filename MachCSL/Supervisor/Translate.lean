import MachCSL.Supervisor.Miss

/-! Supervisor translation on owned level-zero mappings. A usable
hit leaves memory and the TLB unchanged. All other paths go through
the walker, including hits that need an A/D update. -/
namespace MachCSL.SupervisorLeaf
open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Std
open Sail LeanRV64D LeanRV64D.Functions

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def Effect (l : SupervisorLeaf) {n : Nat} (vpn : BitVec n) (addr : BitVec 64)
    (acc : MemoryAccessType mem_payload) (a d : BitVec 1) (tlb : Tlb)
    (a' d' : BitVec 1) (tlb' : Tlb) : Prop :=
  (a' = a ∧ d' = d ∧ tlb' = tlb) ∨
  (a' = 1 ∧ d' = dirty d acc ∧ tlb' = l.fill tlb vpn a' d' addr)

variable [Board] [TorRam] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
variable [CurCtx]

theorem translate (l : SupervisorLeaf) (m : PagingMode) (cpu : CPU) (dq : DFrac)
    (c : MConf) (sie : Bool) (path : OwnedPath)
    (hok : m.SConfKpt (GF := GF) c (path.base m.rootLevel) sie)
    (tlb : Tlb) (va : BitVec 64) (canon : m.canonical va)
    (acc : MemoryAccessType mem_payload) (hacc : kernelAccess acc)
    (a d : BitVec 1) (allow : l.perm.allows acc = true)
    (ok : path.valid (m.vpnOf va) m.rootLevel)
    (coherent : l.cached tlb (m.vpnOf va) (path.addr (m.vpnOf va) 0))
    (Φ : Result (physaddr × page_based_mem_type × Unit) (ExceptionContext × Unit) → IProp GF) :
    confCells cpu dq .Supervisor c ∗ ctxTok cpu curCtx ∗ path.ptrs (m.vpnOf va) m.rootLevel ∗
    bytesPointsTo (path.addr (m.vpnOf va) 0) 8 (DFrac.own 1) (l.word a d) ∗
    Register.tlb ↦ᵣ[cpu] tlb ∗
    (confCells cpu dq .Supervisor c -∗ ctxTok cpu curCtx -∗ path.ptrs (m.vpnOf va) m.rootLevel -∗
        ∀ (a' d' : BitVec 1) (tlb' : Tlb),
        bytesPointsTo (path.addr (m.vpnOf va) 0) 8 (DFrac.own 1) (l.word a' d') -∗
        Register.tlb ↦ᵣ[cpu] tlb' -∗
        ⌜l.Effect (m.vpnOf va) (path.addr (m.vpnOf va) 0) acc a d tlb a' d' tlb'⌝ -∗
        Φ (.Ok (.Physaddr (paOf l.ppn va),.PBMT_PMA,())))
    ⊢ swp cpu (translateAddr (.Virtaddr va) acc .Supervisor) Φ := by
  let owned a d : IProp GF := iprop% ctxTok cpu curCtx ∗ path.ptrs (m.vpnOf va) m.rootLevel ∗
    bytesPointsTo (path.addr (m.vpnOf va) 0) 8 (DFrac.own 1) (l.word a d)
  let result : IProp GF := iprop% ∃ a' d' tlb', owned a' d' ∗ Register.tlb ↦ᵣ[cpu] tlb' ∗
      ⌜l.Effect (m.vpnOf va) (path.addr (m.vpnOf va) 0) acc a d tlb a' d' tlb'⌝
  refine Entails.trans ?_ (m.swp_translateAddr_via cpu dq c sie (path.base m.rootLevel)
    hok tlb va canon acc hacc l.ppn (owned a d) result ?_ ?_ Φ)
  · unfold result owned paOf
    iintro ⟨Hc,Htok,Hpath,Hleaf,Htlb,HΦ⟩
    iframe Hc Htok Hpath Hleaf Htlb
    iintro Hc ⟨%a',%d',%tlb',⟨Htok,Hpath,Hleaf⟩,Htlb,%effect⟩
    iapply HΦ $$ Hc Htok Hpath %a' %d' %tlb' Hleaf Htlb %effect
  · intro mxr do_sum i ent lookup use Ψ
    obtain ⟨_,slot,matched⟩ := lookup
    obtain ⟨ac,dc,rfl⟩ := coherent ent slot matched
    rw [pte_entry] at use
    unfold result owned
    iintro ⟨Hc,Htlb,⟨Htok,Hpath,Hleaf⟩,HΨ⟩
    iapply l.hit m cpu dq c _ acc hacc mxr do_sum i _ ac dc allow use ()
    iframe Hc
    iintro Hc
    iapply HΨ $$ Hc [Htok Hpath Hleaf Htlb]
    iexists a,d,tlb
    iframe Htok Hpath Hleaf Htlb
    ipureintro
    exact .inl ⟨rfl,rfl,rfl⟩
  intro mxr do_sum Ψ
  unfold result owned
  iintro ⟨Hc,Htlb,⟨Htok,Hpath,Hleaf⟩,HΨ⟩
  iapply l.miss m cpu dq c sie hok.1 hok.2.2.2.2 tlb path _ ok acc
    hacc mxr do_sum a d allow ()
  iframe Hc Htok Hpath Hleaf Htlb
  iintro Hc Htok Hpath Hleaf Htlb
  iapply HΨ $$ Hc [Htok Hpath Hleaf Htlb]
  iexists 1#1, dirty d acc, l.fill tlb (m.vpnOf va) 1 (dirty d acc) (path.addr (m.vpnOf va) 0)
  iframe Htok Hpath Hleaf Htlb
  ipureintro
  exact .inr ⟨rfl,rfl,rfl⟩

end MachCSL.SupervisorLeaf
