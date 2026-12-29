import M0.Boot.Paging.SharedRead

/-! Direct-map loads of cells in the high translation path. Only the
selected cell contributes half of its history to the ordinary load.
The translation token keeps its other half and both untouched cells. -/
namespace M0.Runtime.Metadata.Borrow.Dive
open MachCSL LeanRV64D M0.Mapped Iris Iris.BI Iris.ProofMode Iris.Std

set_option maxHeartbeats 2200000
set_option maxRecDepth 65536

inductive Cell where
  | root | child | leaf

def Cell.pa : Cell → PAddr
  | .root => KA.rootPageTable + 0xff8
  | .child => KA.bootL3 + 0xff0
  | .leaf => KA.bootL2 + 8

def Cell.va (k : Cell) := k.pa + 0xffff800000000000

def Cell.word : Cell → PAddr
  | .root => kPtr KA.l3PPN
  | .child => kPtr KA.l2PPN
  | .leaf => bootLeaf KA.basePPN

private abbrev full := DFrac.own 1
private abbrev half := DFrac.own (1 : Qp).half

private def Cell.share : Cell → Nat → DFrac
  | .root,3 | .child,2 | .leaf,1 => half
  | _,_ => full

private def shared (k : Cell) : BootMapping .sv48 :=
  { highMapping full with path := { highPath full with frac := k.share } }

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

private abbrev tokenHalf (cpu : CPU) (k : Cell) : IProp GF :=
  PagingMode.sv48.bootDual cpu (shared k) linearMapping outsideBoot

private def highWords (q : Nat → DFrac) : IProp GF :=
  iprop((bytesPointsTo Cell.root.pa 8 (q 3) Cell.root.word ∗
         bytesPointsTo Cell.child.pa 8 (q 2) Cell.child.word ∗ emp) ∗
         bytesPointsTo Cell.leaf.pa 8 (q 1) Cell.leaf.word)

private theorem splitHigh (cpu : CPU) (k : Cell) :
    T (GF := GF) cpu ⊣⊢ tokenHalf cpu k ∗ bytesPointsTo k.pa 8 half k.word := by
  have split := readHalves (GF := GF) curCtx k.pa 8 k.word
  have whole : (highMapping full).words (GF := GF) = highWords (fun _ => full) := by rfl
  have part : (shared k).words (GF := GF) = highWords k.share := by cases k <;> rfl
  unfold T tokenHalf PagingMode.bootDual
  rw [whole,part,show (shared k).Tracked linearMapping =
    (highMapping full).Tracked linearMapping by rfl]
  unfold highWords
  cases k <;> simp only [Cell.share] <;> constructor
  · iintro ⟨Ht,⟨⟨Hr,Hc,He⟩,Hl⟩,Hd,Htlb⟩
    icases split.1 $$ Hr with ⟨Ha,Hb⟩
    iframe Ht Ha Hb Hc Hl Hd Htlb
  · iintro ⟨⟨Ht,⟨⟨Ha,Hc,He⟩,Hl⟩,Hd,Htlb⟩,Hb⟩
    iframe Ht Hc Hl Hd Htlb
    iapply split.2
    iframe Ha Hb
  · iintro ⟨Ht,⟨⟨Hr,Hc,He⟩,Hl⟩,Hd,Htlb⟩
    icases split.1 $$ Hc with ⟨Ha,Hb⟩
    iframe Ht Hr Ha Hb Hl Hd Htlb
  · iintro ⟨⟨Ht,⟨⟨Hr,Ha,He⟩,Hl⟩,Hd,Htlb⟩,Hb⟩
    iframe Ht Hr Hl Hd Htlb He
    iapply split.2
    iframe Ha Hb
  · iintro ⟨Ht,⟨⟨Hr,Hc,He⟩,Hl⟩,Hd,Htlb⟩
    icases split.1 $$ Hl with ⟨Ha,Hb⟩
    iframe Ht Hr Hc Ha Hb Hd Htlb
  iintro ⟨⟨Ht,⟨⟨Hr,Hc,He⟩,Ha⟩,Hd,Htlb⟩,Hb⟩
  iframe Ht Hr Hc Hd Htlb
  iapply split.2
  iframe Ha Hb

variable [BootWindow] {c : MConf}

private theorem translateHalf (cpu : CPU) (hc : Config (GF := GF) c) (k : Cell) :
    transSpecA cpu c (tokenHalf (GF := GF) cpu k) k.va (.Load .Data) k.pa := by
  have ha : linearMapping.path.validTo linearMapping.vpn 3 3 := by
    intro i h1 h3
    obtain rfl : i = 3 := by omega
    exact ⟨BootWindow.ram (by decide +kernel), by decide +kernel⟩
  obtain ⟨hcanon,hi,hpa⟩ := linearGeometry k.va
    (by cases k <;> decide +kernel) (by cases k <;> decide +kernel)
  rw [show k.pa = physLinear k.va by cases k <;> decide +kernel,← hpa]
  exact PagingMode.sv48.swp_translateAddr_bootDual_right cpu (.own 1) c false
    (shared k) linearMapping hc.hok _ hcanon _ (Or.inr (Or.inl rfl)) (by decide)
    (by decide) ha hi (disjointMappings full)

theorem readPointer (cpu : CPU) (hc : Config (GF := GF) c) (k : Cell)
    (pc npc : PAddr) (d rs : BitVec 5) (nz : d ≠ 0) (r : RegMap)
    (pos : r.get rs = k.va) (P : IProp GF) :
    execSpecPP cpu (.own 1) .Supervisor c .Supervisor c
      (.LOAD (0,.Regidx rs,.Regidx d,false,8)) pc npc npc
      iprop(T cpu ∗ gprFile cpu r ∗ P) iprop(T cpu ∗ gprFile cpu (r.set d k.word) ∗ P) := by
  exact readTranslationWord cpu hc pc npc d rs nz r P (tokenHalf cpu k) k.pa k.word
    half (splitHigh cpu k) (PagingMode.sv48.bootDual_token cpu _ _)
    (by rw [pos]; cases k <;> decide +kernel)
    (BootWindow.ram (by cases k <;> decide +kernel)) (by cases k <;> decide +kernel)
    (by rw [pos]; exact translateHalf cpu hc k)

end M0.Runtime.Metadata.Borrow.Dive
