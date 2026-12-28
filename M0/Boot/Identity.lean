import M0.Boot.BootPage
import MachCSL.WpSmodeSfence

/-! The 512 GiB Sv48 identity mapping used between the SATP write and
the indirect jump. Only the bootstrap code page can fill the TLB here. -/

namespace M0
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode

def identityPath : OwnedPath where
  base _ := KA.rootPPN
  frac _ := .own 1

def bootVPN : BitVec PagingMode.sv48.vpnBits := PagingMode.sv48.vpnOf KA._start

private def identityEntry : TLB_Entry :=
  pageEntry 3 bootVPN (pagePpn 3 0 bootVPN) (bootLeaf 0) KA.rootPageTable

def IdentityCache (tlb : Tlb) : Prop :=
  ∀ i (hi : i < 64) e, tlb[i]'hi = some e → e = identityEntry

theorem identity_empty : IdentityCache (Sail.vectorInit none) := by
  intro i hi e he
  simp [Sail.vectorInit] at he

theorem IdentityCache.fill {tlb : Tlb} (h : IdentityCache tlb) :
    IdentityCache (Sail.vectorUpdate tlb (tlbHash bootVPN) (some identityEntry)) := by
  intro i hi e he
  rw [Sail.vectorUpdate, Vector.getElem_set! hi] at he
  split at he
  · exact (Option.some.inj he).symm
  · exact h _ _ e he

theorem IdentityCache.sOnly {tlb : Tlb} (h : IdentityCache tlb) : tlbSOnly tlb := by
  intro i hi e he
  rw [h i hi e he]
  rfl

theorem IdentityCache.low {tlb : Tlb} (h : IdentityCache tlb) : lowTlb tlb := by
  intro i
  cases he : tlb[i.val] with
  | none => rfl
  | some e =>
    rw [h i.val i.isLt e he]
    decide +kernel

variable [platform : Board]

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def identityPage (cpu : CPU) : IProp GF :=
  PagingMode.sv48.bootPageWith cpu identityPath bootVPN 3 0 IdentityCache

theorem identity_open (cpu : CPU) :
    identityPage (GF := GF) cpu =
      iprop((ctxTok cpu curCtx ∗ emp ∗ bytesPointsTo KA.rootPageTable 8 (DFrac.own 1) (bootLeaf 0)) ∗
        ∃ tlb : Tlb, Register.tlb ↦ᵣ[cpu] tlb ∗ ⌜IdentityCache tlb⌝) := by
  rfl

/-- The translation result is the physical PC even after SATP changes. -/
theorem identity_fetch [BootWindow] (cpu : CPU) (c : MConf)
    (hok : PagingMode.sv48.SConfKpt (GF := GF) c KA.rootPPN false)
    (va : BitVec 64) (hc : PagingMode.sv48.canonical va)
    (hv : PagingMode.sv48.vpnOf va = bootVPN)
    (hpa : paOf (pagePpn 3 0 bootVPN) va = va) :
    transSpecX cpu c (identityPage (GF := GF) cpu) va va := by
  have ha : identityPath.validTo (PagingMode.sv48.vpnOf va) 3 3 := by
    intro i hi hj
    obtain rfl : i = 3 := by omega
    rw [hv]
    exact ⟨BootWindow.ram (by decide +kernel), by decide +kernel⟩
  have ht := PagingMode.sv48.swp_translateAddr_boot_with cpu (DFrac.own 1) c false
    identityPath hok va hc (.InstructionFetch ()) (Or.inl rfl) 0 3 (by decide) (by decide) ha
    IdentityCache (by
      rw [hv]
      intro tlb ht e he _
      exact ⟨bootVPN, ht _ _ e he⟩) (by
      rw [hv]
      exact fun _ h => h.fill)
  unfold paOf at hpa
  simp only [hv, hpa] at ht
  exact ht

/-- Either fence discards all S-stage entries and retains ownership of
the identity PTE. The second fence also runs through this mapping. -/
theorem identity_sfence (cpu : CPU) (c : MConf) (hc : SConfPhys (GF := GF) c false)
    (pc npc : BitVec 64) (r : RegMap) :
    execSpecPP (GF := GF) cpu (DFrac.own 1) .Supervisor c .Supervisor c
      (.SFENCE_VMA (.Regidx 0#5, .Regidx 0#5)) pc npc npc
      iprop(identityPage cpu ∗ gprFile cpu r) iprop(identityPage cpu ∗ gprFile cpu r) := by
  intro Φ
  rw [identity_open]
  iintro ⟨Hc, Hp, Hn, ⟨⟨Hword, %tlb, Htlb, %hok⟩, Hr⟩, HΦ⟩
  iapply (execSpecF_sfence_vma cpu c false hc pc npc r tlb Φ)
  iframe Hc Hp Hn Hr Htlb
  inext
  iintro Hc Hp Hn ⟨Hr, Htlb⟩
  iapply HΦ $$ Hc Hp Hn [Hword Hr Htlb]
  iframe Hr Hword
  iexists (tlbSFlush tlb 64)
  iframe Htlb
  ipureintro
  rw [tlbSFlush_full tlb hok.sOnly]
  exact identity_empty

end M0
