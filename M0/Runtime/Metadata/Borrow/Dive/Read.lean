import M0.Boot.Paging.SharedRead

/-! The direct-map load of the high mapping's root pointer borrows
one half of that PTE from the instruction translation path. The
linear mapping and both lower levels of the high path stay intact. -/
namespace M0.Runtime.Metadata.Borrow.Dive
open MachCSL LeanRV64D M0.Mapped Iris Iris.BI Iris.ProofMode Iris.Std

set_option maxHeartbeats 2200000
set_option maxRecDepth 65536

def slot := KA.rootPageTable + 0xff8
def slotVA : PAddr := 0xffff800080201ff8
def pointer := kPtr KA.l3PPN

private abbrev full := DFrac.own 1
private abbrev half := DFrac.own (1 : Qp).half

private def shared : BootMapping .sv48 :=
  { highMapping full with
    path := { highPath full with frac := fun i => if i = 3 then half else full } }

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

private abbrev tokenHalf (cpu : CPU) : IProp GF :=
  PagingMode.sv48.bootDual cpu shared linearMapping

private theorem splitHigh (cpu : CPU) :
    T (GF := GF) cpu ⊣⊢ tokenHalf cpu ∗ bytesPointsTo slot 8 half pointer := by
  have split := readHalves (GF := GF) curCtx slot 8 pointer
  have whole : (highMapping full).words (GF := GF) =
      iprop((bytesPointsTo slot 8 full pointer ∗
        (highPath full).ptrsTo (highMapping full).vpn 1 2) ∗
        bytesPointsTo ((highPath full).addr (highMapping full).vpn 1) 8 full (bootLeaf KA.basePPN)) := by
    rfl
  have part : shared.words (GF := GF) =
      iprop((bytesPointsTo slot 8 half pointer ∗
        (highPath full).ptrsTo (highMapping full).vpn 1 2) ∗
        bytesPointsTo ((highPath full).addr (highMapping full).vpn 1) 8 full (bootLeaf KA.basePPN)) := by
    rfl
  unfold T tokenHalf PagingMode.bootDual
  rw [whole,part,show shared.ok = (highMapping full).ok by rfl]
  constructor
  · iintro ⟨Ht,⟨⟨Hp,Hptr⟩,Hleaf⟩,Hl,Htlb⟩
    icases split.1 $$ Hp with ⟨Ha,Hb⟩
    iframe Ht Ha Hptr Hleaf Hl Htlb Hb
  iintro ⟨⟨Ht,⟨⟨Ha,Hptr⟩,Hleaf⟩,Hl,Htlb⟩,Hb⟩
  iframe Ht Hptr Hleaf Hl Htlb
  iapply split.2
  iframe Ha Hb

variable [BootWindow] {c : MConf}

private theorem translateHalf (cpu : CPU) (hc : Config (GF := GF) c) :
    transSpecA cpu c (tokenHalf (GF := GF) cpu) slotVA (.Load .Data) slot := by
  have ha : linearMapping.path.validTo linearMapping.vpn 3 3 := by
    intro i h1 h3
    obtain rfl : i = 3 := by omega
    exact ⟨BootWindow.ram (by decide +kernel), by decide +kernel⟩
  obtain ⟨hcanon,hi,hpa⟩ := linearGeometry slotVA (by decide +kernel) (by decide +kernel)
  rw [show slot = physLinear slotVA by decide +kernel,← hpa]
  exact PagingMode.sv48.swp_translateAddr_bootDual_right cpu (.own 1) c false
    shared linearMapping hc.hok _ hcanon _ (Or.inr (Or.inl rfl)) (by decide)
    (by decide) ha hi (disjointMappings full)

theorem readPointer (cpu : CPU) (hc : Config (GF := GF) c)
    (pc npc : PAddr) (d rs : BitVec 5) (nz : d ≠ 0) (r : RegMap)
    (pos : r.get rs = slotVA) (P : IProp GF) :
    execSpecPP cpu (.own 1) .Supervisor c .Supervisor c
      (.LOAD (0,.Regidx rs,.Regidx d,false,8)) pc npc npc
      iprop(T cpu ∗ gprFile cpu r ∗ P) iprop(T cpu ∗ gprFile cpu (r.set d pointer) ∗ P) := by
  exact readTranslationWord cpu hc pc npc d rs nz r P (tokenHalf cpu) slot pointer
    half (splitHigh cpu) (PagingMode.sv48.bootDual_token cpu _ _) (by rw [pos]; decide +kernel)
    (BootWindow.ram (by decide +kernel)) (by decide +kernel) (by rw [pos]; exact translateHalf cpu hc)

end M0.Runtime.Metadata.Borrow.Dive
