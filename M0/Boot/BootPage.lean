import M0.Runtime.Window
import M0.Boot.Bootstrap
import MachCSL.WpBootDual
import MachCSL.WpSmodePmp
import MachCSL.WpSmodeSatpU
import MachCSL.WpAluFile

/-! The first instruction after OSTD's jump to the Sv48 high mapping.
The resources below describe a checkpoint after the jump. Reaching
that checkpoint in Iris is separate from the concrete Sail trace. -/

namespace M0

set_option maxHeartbeats 400000

open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode

def highPA : BitVec 64 := (KA.highPA KA.bsp_boot_virt)
def highPath (dq : DFrac) : OwnedPath where
  base
    | 3 => KA.rootPPN
    | 2 => KA.l3PPN
    | 1 => KA.l2PPN
    | _ => 0
  frac _ := dq
  rsw _ := 0

theorem high_addresses [platform : Board] [BootWindow] (dq : DFrac) :
    (highPath dq).validTo (PagingMode.sv48.vpnOf highPC) 1 3 := by
  intro i hi hj
  obtain rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 := by omega
  all_goals unfold pteAddrOk; simp only [OwnedPath.addr, highPath]
  all_goals exact ⟨BootWindow.ram (by decide +kernel), by decide +kernel⟩

/-- All surviving TLB entries are confined to the low Sv48 half.
Bit 35 of the VPN corresponds to bit 47 of the virtual address. -/
def lowTlb (tlb : Tlb) : Prop :=
  ∀ i : Fin 64, (match tlb[i.val] with
    | none => true
    | some e => !(e.vpn.getLsbD 35) && !(e.levelMask.getLsbD 35)) = true

def highMapping (dq : DFrac) : BootMapping .sv48 :=
  ⟨highPath dq, PagingMode.sv48.vpnOf highPC, 1, KA.basePPN⟩

/-- The direct map starts at root index 256. A single level-3 leaf
covers the model's RAM, including the firmware-supplied DTB. -/
def linearMapping : BootMapping .sv48 :=
  ⟨highPath (.own 1), PagingMode.sv48.vpnOf 0xffff800000000000, 3, 0⟩

theorem disjointMappings (dq : DFrac) : (highMapping dq).Disjoint linearMapping := by
  refine ⟨3, show 1 ≤ 3 by decide, by decide, by decide, ?_⟩
  change vpnIdx (PagingMode.sv48.vpnOf highPC) 3 ≠
    vpnIdx (PagingMode.sv48.vpnOf 0xffff800000000000) 3
  decide +kernel

/-- Before new root entries are installed, any S-stage hit outside
the bootstrap roots must still refer to the low half of SV48. -/
def outsideBoot (vpn : BitVec PagingMode.sv48.vpnBits) (_ : TLB_Entry) : Prop :=
  (vpnIdx vpn 3).getLsbD 8 = false

theorem lowTlb.outside {tlb : Tlb} (h : lowTlb tlb)
    (vpn : BitVec PagingMode.sv48.vpnBits) (e : TLB_Entry)
    (slot : tlb[tlbHash vpn]'(tlbHash_lt vpn) = some e)
    (hit : LeanRV64D.Functions.match_TLB_Entry e 0#16 0#14 (BitVec.signExtend 47 vpn) .S_Stage = true) :
    outsideBoot vpn e := by
  have hs := h ⟨tlbHash vpn,tlbHash_lt vpn⟩
  simp only [slot,Bool.and_eq_true,Bool.not_eq_true'] at hs
  simp only [LeanRV64D.Functions.match_TLB_Entry,Bool.and_eq_true,beq_iff_eq] at hit
  have hb := congrArg (fun x : BitVec 47 => x.getLsbD 35) hit.2.1
  simp only [BitVec.getLsbD_signExtend,BitVec.getLsbD_and,BitVec.getLsbD_not,
    show 35 < 47 by decide,show 35 < PagingMode.sv48.vpnBits by decide,decide_true,
    Bool.true_and,hs.1,hs.2,Bool.not_false,Bool.and_true,ite_true] at hb
  simpa only [outsideBoot,vpnIdx,BitVec.getLsbD_extractLsb',Nat.reduceMul,Nat.reduceAdd,
    show 8 < 9 by decide,decide_true,Bool.true_and] using hb.symm

theorem lowTlb.range {tlb : Tlb} (h : lowTlb tlb) (a : BootMapping .sv48)
    (hl : a.leaf ≤ 3) (hh : (vpnIdx a.vpn 3).getLsbD 8 = true)
    (addr : BitVec 64 := a.path.addr a.vpn a.leaf) :
    bootRangeOk a.leaf 3 tlb a.vpn a.ppn addr := by
  intro other hidx e he hm
  have low := h.outside other e he hm
  rw [outsideBoot,← hidx 3 hl (by decide),hh] at low
  contradiction

theorem lowTlb.high {tlb : Tlb} (h : lowTlb tlb) (addr : BitVec 64) :
    bootRangeOk 1 3 tlb (PagingMode.sv48.vpnOf highPC) KA.basePPN addr :=
  h.range (highMapping (.own 1)) (by decide) (by decide +kernel) addr

/-- The physical state required by the high-half rule. The trace can
check these values independently of the Iris ownership assumptions. -/
def JumpReady (t : BootTrace) (f : RegFile) : Prop :=
  t.stores = bootStores.reverse ∧ f .PC = highPC ∧ (f .cur_privilege == .Supervisor) = true ∧
  ((f .tlb)[tlbHash (PagingMode.sv48.vpnOf highPC)]'(tlbHash_lt _)).isNone = true ∧
  lowTlb (f .tlb) ∧ f .satp = PagingMode.sv48.satp KA.rootPPN ∧ f .menvcfg = menvcfgS ∧
  f .mie &&& ~~~f .mideleg = 0#64 ∧ smFacts (f .mstatus) false ∧
  pmpEnt0Ok (f .pmpcfg_n) (f .pmpaddr_n)

instance (t : BootTrace) (f : RegFile) : Decidable (JumpReady t f) := by
  unfold JumpReady smFacts pmpEnt0Ok lowTlb
  infer_instance

noncomputable def Image.jumpOK (img : Image) : Bool :=
  match img.afterJump with
  | some (t, f) => decide (JumpReady t f)
  | none => false

theorem Image.jump_ready (img : Image) (h : img.jumpOK = true) :
    ∃ t f, img.afterJump = some (t, f) ∧ JumpReady t f := by
  unfold Image.jumpOK at h
  cases he : img.afterJump with
  | some pair =>
    obtain ⟨t, f⟩ := pair
    rw [he] at h
    exact ⟨t, f, rfl, of_decide_eq_true h⟩
  | none => rw [he] at h; contradiction

variable [platform : Board]
variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def highPage (cpu : CPU) (dq : DFrac) : IProp GF :=
  PagingMode.sv48.bootGuard cpu (highMapping dq) linearMapping outsideBoot

/-- The expected three post-store words suffice for the first walk.
The translation does not require a globally empty TLB. -/
theorem high_page_intro (img : Image) (cpu : CPU) (dq : DFrac) (tlb : Tlb)
    (hlow : lowTlb tlb) :
    ctxTok cpu curCtx ∗
    bytesPointsTo (KA.rootPageTable + 0xff8) 8 dq (img.pte bootStores.reverse (KA.rootPageTable + 0xff8)) ∗
    bytesPointsTo (KA.bootL3 + 0xff0) 8 dq (img.pte bootStores.reverse (KA.bootL3 + 0xff0)) ∗
    bytesPointsTo (KA.bootL2 + 8) 8 dq (img.pte bootStores.reverse (KA.bootL2 + 8)) ∗
    Register.tlb ↦ᵣ[cpu] tlb ⊢ highPage (GF := GF) cpu dq := by
  have hr : (highMapping dq).Tracked linearMapping outsideBoot tlb :=
    ⟨⟨hlow.high _,hlow.range linearMapping (by decide) (by decide +kernel)⟩,
      fun q e hs hm _ _ => hlow.outside q e hs hm⟩
  unfold highPage PagingMode.bootGuard BootMapping.words
  simp only [highMapping]
  simp only [PagingMode.rootLevel, OwnedPath.ptrsTo]
  have h3 : bootStores.reverse.lookup (KA.rootPageTable + 0xff8) = some (kPtr KA.l3PPN) := by decide +kernel
  have h2 : bootStores.reverse.lookup (KA.bootL3 + 0xff0) = some (kPtr KA.l2PPN) := by decide +kernel
  have h1 : bootStores.reverse.lookup (KA.bootL2 + 8) = some (bootLeaf KA.basePPN) := by decide +kernel
  simp only [Image.pte, h3, h2, h1]
  have a3 : (highPath dq).addr (PagingMode.sv48.vpnOf highPC) 3 = (KA.rootPageTable + 0xff8) := by
    simp only [OwnedPath.addr, highPath]; decide +kernel
  have a2 : (highPath dq).addr (PagingMode.sv48.vpnOf highPC) 2 = (KA.bootL3 + 0xff0) := by
    simp only [OwnedPath.addr, highPath]; decide +kernel
  have a1 : (highPath dq).addr (PagingMode.sv48.vpnOf highPC) 1 = (KA.bootL2 + 8) := by
    simp only [OwnedPath.addr, highPath]; decide +kernel
  simp only [Nat.reduceAdd, a3, a2, a1]
  simp only [highPath, ptrWithRSW_zero]
  iintro ⟨Ht, H3, H2, H1, Htlb⟩
  iframe Ht
  isplitl [H3 H2 H1]
  · simp only [show (1 ≤ 2) from by decide, show (1 ≤ 1) from by decide, show ¬(1 ≤ 0) from by decide,
      ↓reduceIte]
    isplitl [H3 H2]
    · isplitl [H3]
      · iexact H3
      isplitl [H2]
      · iexact H2
      iempintro
    · iexact H1
  iexists tlb
  iframe Htlb
  ipureintro
  exact hr

variable [BootWindow]

/-- Reuse the same Iris resource across all 512 subpages of the high
bootstrap mapping. The low nine VPN bits determine the translated PPN. -/
theorem high_translation (cpu : CPU) (dq : DFrac) (c : MConf)
    (hok : PagingMode.sv48.SConfKpt (GF := GF) c KA.rootPPN false)
    (va : BitVec 64) (hc : PagingMode.sv48.canonical va)
    (hi : sameLeafIndices 1 3 (PagingMode.sv48.vpnOf highPC) (PagingMode.sv48.vpnOf va)) :
    transSpecX cpu c (highPage (GF := GF) cpu dq) va
      (paOf (pagePpn 1 KA.basePPN (PagingMode.sv48.vpnOf va)) va) := by
  exact PagingMode.sv48.swp_translateAddr_bootGuard cpu (DFrac.own 1) c false
    (highMapping dq) linearMapping hok va hc (.InstructionFetch ()) (Or.inl rfl)
    (show 1 ≤ 3 by decide) (show pageAligned 1 KA.basePPN by decide) (high_addresses dq) hi (disjointMappings dq)

/-- Both halfwords of the 32-bit AUIPC at a two-byte boundary use this leaf. -/
theorem high_translations (cpu : CPU) (dq : DFrac) (c : MConf)
    (hok : PagingMode.sv48.SConfKpt (GF := GF) c KA.rootPPN false) :
    transSpecX cpu c (highPage (GF := GF) cpu dq) highPC highPA ∧
    transSpecX cpu c (highPage (GF := GF) cpu dq) (highPC + 2) (highPA + 2) := by
  have hv : PagingMode.sv48.vpnOf (highPC + 2) = PagingMode.sv48.vpnOf highPC := by decide +kernel
  have ht := high_translation cpu dq c hok highPC (by unfold PagingMode.canonical; decide +kernel)
    (fun _ _ _ => rfl)
  have ht2 := high_translation cpu dq c hok (highPC + 2) (by unfold PagingMode.canonical; decide +kernel)
    (by rw [hv]; exact fun _ _ _ => rfl)
  rw [show paOf (pagePpn 1 KA.basePPN (PagingMode.sv48.vpnOf highPC)) highPC = highPA
    by decide +kernel] at ht
  rw [show paOf (pagePpn 1 KA.basePPN (PagingMode.sv48.vpnOf (highPC + 2))) (highPC + 2) = highPA + 2
    by decide +kernel] at ht2
  exact ⟨ht, ht2⟩

def highRow : Binary.Row := rv_row% KA.snapshot [highPC]

/-- The first virtual instruction fetches from physical ELF bytes.
Execution updates t0 relative to the virtual PC and preserves the page. -/
def Image.highStep (img : Image) (cpu : CPU) (dq : DFrac) (c : MConf) (R : RegMap) : Prop :=
    imgBytes highPA 4 (img.word highPA.toNat) ∗
    confCells cpu (DFrac.own 1) .Supervisor c ∗ clockCells cpu ∗ pcIs cpu highPC ∗
    highPage cpu dq ∗ gprFile cpu R ∗
    ▷ (confCells cpu (DFrac.own 1) .Supervisor c -∗ clockCells cpu -∗ pcIs cpu (highPC + 4) -∗
       (highPage cpu dq ∗ gprFile cpu (R.set 5#5 (highPC + 0x2e000))) -∗ wpLoop cpu)
    ⊢ wpLoop (GF := GF) cpu

/-- A symbolic machine step under the post-jump configuration. -/
theorem high_step (img : Image) (hw : img.word highPA.toNat = highRow.word)
    (cpu : CPU) (dq : DFrac) (c : MConf) (R : RegMap)
    (hok : PagingMode.sv48.SConfKpt (GF := GF) c KA.rootPPN false)
    (hmie : c.mie &&& ~~~c.mideleg = 0#64) (hm : c.menvcfg = menvcfgS) :
    img.highStep (GF := GF) cpu dq c R := by
  unfold Image.highStep
  obtain ⟨ht, ht2⟩ := high_translations cpu dq c hok
  have hexec := execSpecF_auipc (GF := GF) cpu (DFrac.own 1) c highPC (highPC + 4)
    0x2e#20 5#5 (by decide) R
  rw [show BitVec.signExtend 64 (0x2e#20 ++ 0#12) = (0x2e000 : BitVec 64) from rfl] at hexec
  iintro ⟨#Himg, Hc, Hclk, Hpc, Ht, HR, HΦ⟩
  iapply (wpLoop_sT_instr cpu c c hok.1 hmie hm .Supervisor (Or.inl rfl)
    highPC highPA (highPC + 4) highRow.rvc highRow.op.ast (highPage cpu dq) (gprFile cpu R) _
    ht ht2 (hexec.frameL (highPage cpu dq)))
  iframe Hc Hclk Hpc Ht HR HΦ
  iapply (Binary.text_instr img highPC highPA highRow hw
    (BootWindow.ram (by decide +kernel)) rfl rfl)
  iexact Himg

/-- Iris ownership at the concrete 67-cycle checkpoint. The precondition
uses the observed PTE words, PC, configuration and TLB. -/
def Image.jumpStep (img : Image) (t : BootTrace) (f : RegFile)
    (cpu : CPU) (dq : DFrac) (R : RegMap) : Prop :=
  let c := MConf.ofRegs f
  imgBytes highPA 4 (img.word highPA.toNat) ∗
    confCells cpu (DFrac.own 1) .Supervisor c ∗ clockCells cpu ∗ pcIs cpu (f .PC) ∗
    ctxTok cpu curCtx ∗
    bytesPointsTo (KA.rootPageTable + 0xff8) 8 dq (img.pte t.stores (KA.rootPageTable + 0xff8)) ∗
    bytesPointsTo (KA.bootL3 + 0xff0) 8 dq (img.pte t.stores (KA.bootL3 + 0xff0)) ∗
    bytesPointsTo (KA.bootL2 + 8) 8 dq (img.pte t.stores (KA.bootL2 + 8)) ∗
    Register.tlb ↦ᵣ[cpu] (f .tlb) ∗ gprFile cpu R ∗
    ▷ (confCells cpu (DFrac.own 1) .Supervisor c -∗ clockCells cpu -∗ pcIs cpu (highPC + 4) -∗
       (highPage cpu dq ∗ gprFile cpu (R.set 5#5 (highPC + 0x2e000))) -∗ wpLoop cpu)
    ⊢ wpLoop (GF := GF) cpu

theorem high_step_from_jump (img : Image) (hw : img.word highPA.toNat = highRow.word)
    (t : BootTrace) (f : RegFile) (hr : JumpReady t f) (cpu : CPU) (dq : DFrac) (R : RegMap) :
    img.jumpStep (GF := GF) t f cpu dq R := by
  obtain ⟨hstores, hpc, _, _, hlow, hsatp, henv, hmie, hsm, hpmp⟩ := hr
  have hok : PagingMode.sv48.SConfKpt (GF := GF) (MConf.ofRegs f) KA.rootPPN false := by
    refine ⟨⟨fun i q => pmpPassesS_ent0 i q _ hpmp, hsm, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    all_goals simp only [MConf.ofRegs, hsatp, henv]; rfl
  have hstep := high_step (GF := GF) img hw cpu dq (MConf.ofRegs f) R hok hmie henv
  unfold Image.jumpStep
  rw [hstores, hpc]
  iintro ⟨Himg, Hc, Hclk, Hpc, Hctx, H3, H2, H1, Htlb, HR, HΦ⟩
  unfold Image.highStep at hstep
  iapply hstep
  iframe Himg Hc Hclk Hpc HR HΦ
  iapply (high_page_intro img cpu dq (f .tlb) hlow)
  iframe Hctx H3 H2 H1 Htlb

end M0
