import MachCSL.Supervisor.BootFetch.Miss
import MachCSL.WpSmodeSatpU

/-! Immediately after a same-ASID root change, a matching translation
can come from either the previous bootstrap superpage or the new global
leaf. Both must yield the same physical page. A miss always uses the
currently installed root. -/
namespace MachCSL.BootFetch
open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Std
open Sail LeanRV64D LeanRV64D.Functions

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def Mixed (m : PagingMode) (vpn : BitVec m.vpnBits) (ppn : BitVec 44) (d : BitVec 1)
    (addr : BitVec 64) (tlb : Tlb) : Prop :=
  ∀ ent, tlb[tlbHash vpn]'(tlbHash_lt vpn) = some ent →
    match_TLB_Entry ent 0#16 0#14 (BitVec.signExtend 47 vpn) .S_Stage = true →
    ent = entry vpn ppn d addr ∨
      ∃ (level : Nat) (base : BitVec 44) (atVA : BitVec m.vpnBits) (slot : BitVec 64),
        level ≤ m.rootLevel ∧ ppn = pagePpn level base vpn ∧
        ent = pageEntry level atVA (pagePpn level base atVA) (bootLeaf base) slot

variable {m : PagingMode} {vpn : BitVec m.vpnBits} {ppn : BitVec 44} {d : BitVec 1}
    {addr : BitVec 64} {tlb tlb' : Tlb}

theorem Mixed.boot {level : Nat} {base : BitVec 44} {slot : BitVec 64}
    (cache : bootTlbOk level tlb vpn base slot) (le : level ≤ m.rootLevel)
    (same : ppn = pagePpn level base vpn) : Mixed m vpn ppn d addr tlb := by
  intro ent get hits
  obtain ⟨atVA,old⟩ := cache ent get hits
  exact .inr ⟨level,base,atVA,slot,le,same,old⟩

theorem Mixed.fill (m : PagingMode) (vpn : BitVec m.vpnBits) (ppn : BitVec 44)
    (d : BitVec 1) (addr : BitVec 64) (tlb : Tlb) :
    Mixed m vpn ppn d addr (BootFetch.fill tlb vpn ppn d addr) := by
  intro ent get _
  rw [BootFetch.fill,vectorUpdate,Vector.getElem_set! (tlbHash_lt vpn)] at get
  simp only [ite_true] at get
  exact .inl (Option.some.inj get.symm)

/-- Invalidating a subset of entries preserves correctness of all remaining hits. -/
theorem Mixed.invalidate (h : Mixed m vpn ppn d addr tlb)
    (sub : ∀ i : Fin 64, ∀ e, tlb'[i.val] = some e → tlb[i.val] = some e) :
    Mixed m vpn ppn d addr tlb' :=
  fun ent get hits => h ent (sub ⟨_,tlbHash_lt vpn⟩ ent get) hits

variable [Board] [TorRam] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

theorem Mixed.hit (kind : Operation) (h : Mixed m vpn ppn d addr tlb)
    (cpu : CPU) (cfg : MConf) (mxr do_sum : Bool) (i : Nat) (ent : TLB_Entry)
    (found : lookupHit tlb vpn (some (i,ent)))
    (use : update_PTE_Bits (tlb_get_pte 8 ent) kind.access .S_Stage = pure none)
    (Φ : Result (BitVec 44 × page_based_mem_type × Unit) (PTW_Error × Unit) → IProp GF) :
    confCells cpu (.own 1) .Supervisor cfg ∗
    (confCells cpu (.own 1) .Supervisor cfg -∗ Φ (.Ok (ppn,.PBMT_PMA,())))
    ⊢ swp cpu (m.translate_TLB_hit 0#16 vpn kind.access .Supervisor mxr do_sum () i ent) Φ := by
  rcases h ent found.2.1 found.2.2 with rfl|⟨level,base,atVA,slot,le,rfl,rfl⟩
  · exact BootFetch.hit kind m cpu (.own 1) cfg vpn mxr do_sum i addr ppn d use Φ
  exact m.swp_translate_TLB_boot_cached cpu (.own 1) cfg vpn atVA level le kind.access kind.allowed
    mxr do_sum i slot base () Φ

variable [CurCtx]

/-- Keep the pointer words and the exact dirty bit. Accessed
can only stay as it was or become one. -/
def token (cpu : CPU) (m : PagingMode) (path : OwnedPath) (vpn : BitVec m.vpnBits)
    (ppn : BitVec 44) (initial d : BitVec 1)
    (Q : Tlb → Prop := Mixed m vpn ppn d (path.addr vpn 0)) : IProp GF := iprop%
  ctxTok cpu curCtx ∗ path.ptrs vpn m.rootLevel ∗
  ∃ a tlb, bytesPointsTo (path.addr vpn 0) 8 (.own 1) (word ppn a d) ∗
    Register.tlb ↦ᵣ[cpu] tlb ∗
    ⌜(a = initial ∨ a = 1) ∧ Q tlb⌝

open SupervisorLeaf (dirty)

/-- The memory word may have its own dirty bit. A cached hit needs only
the same PPN and permissions, with no pending PTE update. -/
def flexible (cpu : CPU) (m : PagingMode) (path : OwnedPath) (vpn : BitVec m.vpnBits)
    (ppn : BitVec 44) (initial : BitVec 1) (D : BitVec 1 → Prop) (Q : Tlb → Prop) : IProp GF := iprop%
  ctxTok cpu curCtx ∗ path.ptrs vpn m.rootLevel ∗
  ∃ a d tlb, bytesPointsTo (path.addr vpn 0) 8 (.own 1) (word ppn a d) ∗
    Register.tlb ↦ᵣ[cpu] tlb ∗
    ⌜(a = initial ∨ a = 1) ∧ D d ∧ Q tlb⌝

theorem exactDirty (cpu : CPU) (m : PagingMode) (path : OwnedPath) (vpn : BitVec m.vpnBits)
    (ppn : BitVec 44) (initial d : BitVec 1) (Q : Tlb → Prop) :
    token (GF := GF) cpu m path vpn ppn initial d Q ⊣⊢
      flexible cpu m path vpn ppn initial (fun δ => δ = d) Q := by
  unfold token flexible
  constructor
  · iintro ⟨Hctx,Hptr,%a,%tlb,Hleaf,Htlb,%⟨prev,ok⟩⟩
    iframe Hctx Hptr
    iexists a,d,tlb
    iframe Hleaf Htlb
    ipureintro
    exact ⟨prev,rfl,ok⟩
  iintro ⟨Hctx,Hptr,%a,%δ,%tlb,Hleaf,Htlb,%⟨prev,rfl,ok⟩⟩
  iframe Hctx Hptr
  iexists a,tlb
  iframe Hleaf Htlb
  ipureintro
  exact ⟨prev,ok⟩

theorem access (kind : Operation) (cpu : CPU) (cfg : MConf) (m : PagingMode) (path : OwnedPath)
    (hok : m.SConfKpt (GF := GF) cfg (path.base m.rootLevel) false)
    (va : BitVec 64) (canonical : m.canonical va)
    (ok : path.valid (m.vpnOf va) m.rootLevel)
    (ppn : BitVec 44) (initial : BitVec 1) (D : BitVec 1 → Prop)
    (Q : Tlb → Prop)
    (advance : ∀ d, D d → D (dirty d kind.access))
    (good : ∀ t, Q t → ∃ dc, Mixed m (m.vpnOf va) ppn dc (path.addr (m.vpnOf va) 0) t)
    (closed : ∀ t, Q t → ∀ d, D d → Q (fill t (m.vpnOf va) ppn d (path.addr (m.vpnOf va) 0))) :
    transSpecA cpu cfg (flexible (GF := GF) cpu m path (m.vpnOf va) ppn initial D Q)
      va kind.access (paOf ppn va) := by
  intro Φ
  iintro ⟨Hc,HT,HΦ⟩
  unfold flexible
  icases HT with ⟨Htok,Hptr,%a,%d,%tlb,Hleaf,Htlb,%⟨prev,dirtyOK,cache⟩⟩
  let R : IProp GF := iprop% ctxTok cpu curCtx ∗ path.ptrs (m.vpnOf va) m.rootLevel ∗
    bytesPointsTo (path.addr (m.vpnOf va) 0) 8 (.own 1) (word ppn a d)
  have hh : ∀ (mxr do_sum : Bool) (i : Nat) (ent : TLB_Entry),
      lookupHit tlb (m.vpnOf va) (some (i,ent)) →
      update_PTE_Bits (tlb_get_pte 8 ent) kind.access .S_Stage = pure none →
      ∀ Ψ : Result (BitVec 44 × page_based_mem_type × Unit) (PTW_Error × Unit) → IProp GF,
      confCells cpu (.own 1) .Supervisor cfg ∗ Register.tlb ↦ᵣ[cpu] tlb ∗ R ∗
      (confCells cpu (.own 1) .Supervisor cfg -∗
        flexible cpu m path (m.vpnOf va) ppn initial D Q -∗ Ψ (.Ok (ppn,.PBMT_PMA,())))
      ⊢ swp cpu (m.translate_TLB_hit 0#16 (m.vpnOf va) kind.access .Supervisor mxr do_sum () i ent) Ψ := by
    intro mxr do_sum i ent found use Ψ
    unfold R flexible
    iintro ⟨Hc,Htlb,⟨Htok,Hptr,Hleaf⟩,HΨ⟩
    obtain ⟨dc,hit⟩ := good tlb cache
    iapply hit.hit kind cpu cfg mxr do_sum i ent found use
    iframe Hc
    iintro Hc
    iapply HΨ $$ Hc [Htok Hptr Hleaf Htlb]
    iframe Htok Hptr
    iexists a,d,tlb
    iframe Hleaf Htlb
    ipureintro
    exact ⟨prev,dirtyOK,cache⟩
  have hm : ∀ (mxr do_sum : Bool),
      ∀ Ψ : Result (BitVec 44 × page_based_mem_type × Unit) (PTW_Error × Unit) → IProp GF,
      confCells cpu (.own 1) .Supervisor cfg ∗ Register.tlb ↦ᵣ[cpu] tlb ∗ R ∗
      (confCells cpu (.own 1) .Supervisor cfg -∗
        flexible cpu m path (m.vpnOf va) ppn initial D Q -∗ Ψ (.Ok (ppn,.PBMT_PMA,())))
      ⊢ swp cpu (m.translate_TLB_miss 0#16 (path.base m.rootLevel) (m.vpnOf va)
        kind.access .Supervisor mxr do_sum ()) Ψ := by
    intro mxr do_sum Ψ
    unfold R flexible
    iintro ⟨Hc,Htlb,⟨Htok,Hptr,Hleaf⟩,HΨ⟩
    iapply miss kind m cpu (.own 1) cfg false hok.1 hok.2.2.2.2 tlb path _
      ok mxr do_sum ppn a d
    iframe Hc Htok Hptr Hleaf Htlb
    iintro Hc Htok Hptr Hleaf Htlb
    iapply HΨ $$ Hc [Htok Hptr Hleaf Htlb]
    iframe Htok Hptr
    iexists 1#1,dirty d kind.access,fill tlb (m.vpnOf va) ppn (dirty d kind.access) (path.addr (m.vpnOf va) 0)
    iframe Hleaf Htlb
    ipureintro
    exact ⟨.inr rfl,advance d dirtyOK,closed tlb cache _ (advance d dirtyOK)⟩
  iapply m.swp_translateAddr_via cpu (.own 1) cfg false (path.base m.rootLevel) hok tlb
    va canonical kind.access kind.allowed ppn R (flexible cpu m path (m.vpnOf va) ppn initial D Q) hh hm
  unfold R flexible paOf
  iframe Hc Htlb Htok Hptr Hleaf HΦ

theorem translate (cpu : CPU) (cfg : MConf) (m : PagingMode) (path : OwnedPath)
    (hok : m.SConfKpt (GF := GF) cfg (path.base m.rootLevel) false)
    (va : BitVec 64) (canonical : m.canonical va)
    (ok : path.valid (m.vpnOf va) m.rootLevel)
    (ppn : BitVec 44) (initial d : BitVec 1) :
    transSpecX cpu cfg (token (GF := GF) cpu m path (m.vpnOf va) ppn initial d)
      va (paOf ppn va) := by
  let Q := Mixed m (m.vpnOf va) ppn d (path.addr (m.vpnOf va) 0)
  have eq := exactDirty (GF := GF) cpu m path (m.vpnOf va) ppn initial d Q
  have rule := access .instr cpu cfg m path hok va canonical ok ppn initial (fun δ => δ = d) Q
    (fun _ h => h) (fun _ h => ⟨_,h⟩)
    (by intro tlb _ δ same; subst δ; exact Mixed.fill m _ ppn d _ tlb)
  simp only [Operation.access] at rule
  intro Φ
  iintro ⟨Hc,HT,HΦ⟩
  iapply rule Φ
  iframe Hc
  isplitl [HT]
  · iapply eq.1 $$ HT
  iintro Hc HT
  iapply HΦ $$ Hc [HT]
  iapply eq.2 $$ HT

end MachCSL.BootFetch
