import M0.Boot.Paging.MappedAddr
import MachCSL.DmaCtxSplit
import MachCSL.WpMappedMem64

/-! Read a PTE that is itself used for translation. Each byte has
one history. A fractional borrow lets the page walk and the ordinary
load share that history, then restores the original ownership. -/
namespace M0.Mapped
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode Iris.Std

set_option maxRecDepth 32768
set_option maxHeartbeats 2400000

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

private abbrev half := DFrac.own (1 : Qp).half

private theorem byteHalves (ξ : CtxId) (a : PAddr) (v : BitVec 8) :
    ctxByte (GF := GF) ξ a (.own 1) v ⊣⊢ ctxByte ξ a half v ∗ ctxByte ξ a half v := by
  unfold ctxByte
  constructor
  · iintro ⟨%e,%es,H,%eq,#K⟩
    icases histByte_split_half a (e :: es) $$ H with ⟨H1,H2⟩
    isplitl [H1]
    · iexists e,es
      iframe H1 K
      ipureintro
      exact eq
    iexists e,es
    iframe H2 K
    ipureintro
    exact eq
  iintro ⟨⟨%e,%es,H1,%eq,#K⟩,%f,%fs,H2,_,_⟩
  icases histByte_join_half a (e :: es) (f :: fs) $$ [H1 H2] with ⟨H,_⟩
  · iframe H1 H2
  iexists e,es
  iframe H K
  ipureintro
  exact eq

theorem readHalves (ξ : CtxId) (a : PAddr) (n : Nat) (x : BitVec (8*n)) :
    ctxBytes (GF := GF) ξ a n (.own 1) x ⊣⊢ ctxBytes ξ a n half x ∗ ctxBytes ξ a n half x := by
  unfold ctxBytes
  constructor
  · refine .trans (BigSepL.bigSepL_mono_of_forall
      (Ψ := fun _ (j : Nat) => iprop(ctxByte ξ (a + BitVec.ofNat 64 j) half (nthByte x j) ∗
        ctxByte ξ (a + BitVec.ofNat 64 j) half (nthByte x j))) ?_) BigSepL.bigSepL_sep_eqv.1
    intro k j
    exact (byteHalves ξ _ _).1
  refine .trans BigSepL.bigSepL_sep_eqv_symm.1 (BigSepL.bigSepL_mono_of_forall ?_)
  intro k j
  exact (byteHalves ξ _ _).2

variable [CurCtx]

private def shared : BootMapping .sv48 := { linearMapping with path := highPath half }
private abbrev tokenHalf (cpu : CPU) : IProp GF :=
  PagingMode.sv48.bootDual cpu (highMapping (.own 1)) shared outsideBoot

def linearEntry := KA.rootPageTable + 0x800

private theorem share (cpu : CPU) :
    T (GF := GF) cpu ⊣⊢ tokenHalf cpu ∗ bytesPointsTo linearEntry 8 half (bootLeaf 0) := by
  have split := readHalves (GF := GF) curCtx linearEntry 8 (bootLeaf 0)
  unfold T tokenHalf PagingMode.bootDual
  have equal (q : DFrac) :
      ({ linearMapping with path := highPath q } : BootMapping .sv48).words (GF := GF) =
        iprop(emp ∗ bytesPointsTo linearEntry 8 q (bootLeaf 0)) := by
    change iprop(emp ∗ bytesPointsTo (linearMapping.path.addr linearMapping.vpn 3) 8 q (bootLeaf 0)) = _
    rw [show linearMapping.path.addr linearMapping.vpn 3 = linearEntry by decide +kernel]
  have full := equal (.own 1)
  change linearMapping.words (GF := GF) = _ at full
  have part := equal half
  change shared.words (GF := GF) = _ at part
  rw [full,part,show (highMapping (.own 1)).Tracked shared =
    (highMapping (.own 1)).Tracked linearMapping by rfl]
  constructor
  · iintro ⟨Ht,Ha,⟨He,Hb⟩,Htlb⟩
    icases split.1 $$ Hb with ⟨Hl,Hr⟩
    iframe Ht Ha He Hl Hr
    iexact Htlb
  iintro ⟨⟨Ht,Ha,⟨He,Hl⟩,Htlb⟩,Hr⟩
  iframe Ht Ha He
  isplitl [Hl Hr]
  · iapply split.2
    iframe Hl Hr
  iexact Htlb

variable [BootWindow] {c : MConf}

private theorem translateShared (cpu : CPU) (hc : Config (GF := GF) c) :
    transSpecA cpu c (tokenHalf (GF := GF) cpu) 0xffff800080201800
      (.Load .Data) linearEntry := by
  have ha : shared.path.validTo shared.vpn 3 3 := by
    intro i h1 h3
    obtain rfl : i = 3 := by omega
    exact ⟨BootWindow.ram (by decide +kernel), by decide +kernel⟩
  obtain ⟨hcanon,hi,hpa⟩ := linearGeometry 0xffff800080201800 (by decide) (by decide)
  rw [show linearEntry = physLinear 0xffff800080201800 by decide +kernel,← hpa]
  exact PagingMode.sv48.swp_translateAddr_bootDual_right cpu (.own 1) c false
    (highMapping (.own 1)) shared hc.hok _ hcanon _ (Or.inr (Or.inl rfl)) (by decide)
    (by decide) ha hi (disjointMappings _)

/-- A load can borrow its data from the translation resources. The caller
identifies the entry and proves translation with the remaining share. -/
theorem readTranslationWord (cpu : CPU) (hc : Config (GF := GF) c)
    (pc npc : PAddr) (d rs : BitVec 5) (nz : d ≠ 0) (r : RegMap)
    (P token : IProp GF) (pa value : PAddr) (dq : DFrac)
    (split : T cpu ⊣⊢ token ∗ bytesPointsTo pa 8 dq value)
    (tok : token ⊢ ctxTok cpu curCtx ∗ (ctxTok cpu curCtx -∗ token))
    (aligned : (r.get rs).toNat % 8 = 0) (ram : inRam pa 8) (phys : pa.toNat % 8 = 0)
    (load : transSpecA cpu c token (r.get rs) (.Load .Data) pa) :
    execSpecPP cpu (.own 1) .Supervisor c .Supervisor c
      (.LOAD (0,.Regidx rs,.Regidx d,false,8)) pc npc npc
      iprop(T cpu ∗ gprFile cpu r ∗ P) iprop(T cpu ∗ gprFile cpu (r.set d value) ∗ P) := by
  have run := execSpecF_ldMapped cpu c false KA.rootPPN hc.hok token tok
    pc npc 0 d rs nz r pa dq value (by simpa using aligned) ram phys (by simpa using load)
  intro Φ
  iintro ⟨Hc,Hp,Hn,⟨HT,Hr,HP⟩,HΦ⟩
  icases split.1 $$ HT with ⟨Ht,He⟩
  iapply run Φ
  iframe Hc Hp Hn Ht Hr He
  inext
  iintro Hc Hp Hn ⟨Ht,Hr,He⟩
  iapply HΦ $$ Hc Hp Hn [Ht Hr He HP]
  iframe Hr HP
  iapply split.2
  iframe Ht He

/-- Read the mapping's own leaf by its direct-map address. No separate
memory precondition or TLB hit assumption is needed. -/
theorem readLinearEntry (cpu : CPU) (hc : Config (GF := GF) c)
    (pc npc : PAddr) (d rs : BitVec 5) (nz : d ≠ 0) (r : RegMap)
    (atEntry : r.get rs = 0xffff800080201800) (P : IProp GF) :
    execSpecPP cpu (.own 1) .Supervisor c .Supervisor c
      (.LOAD (0,.Regidx rs,.Regidx d,false,8)) pc npc npc
      iprop(T cpu ∗ gprFile cpu r ∗ P) iprop(T cpu ∗ gprFile cpu (r.set d (bootLeaf 0)) ∗ P) := by
  exact readTranslationWord cpu hc pc npc d rs nz r P (tokenHalf cpu) linearEntry (bootLeaf 0)
    half (share cpu) (PagingMode.sv48.bootDual_token cpu _ _) (by rw [atEntry]; decide +kernel)
    (BootWindow.ram (by decide +kernel)) (by decide +kernel) (by rw [atEntry]; exact translateShared cpu hc)

end M0.Mapped
