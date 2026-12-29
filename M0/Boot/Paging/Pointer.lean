import M0.Boot.Paging.Token
import MachCSL.WpMappedMem64

/-! Updating a high-map pointer through the separate linear mapping.
Instruction fetch uses the old path. During SD, only the linear path
needs translation words. The guard tracks both TLB ranges throughout. -/
namespace M0.Mapped.Pointer
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode

set_option maxHeartbeats 2400000
set_option maxRecDepth 65536

inductive Slot where
  | root
  | child
  deriving DecidableEq

def Slot.pa : Slot → PAddr
  | .root => pteAddr KA.rootPPN 511
  | .child => pteAddr KA.l3PPN 510

def Slot.va (k : Slot) := k.pa + 0xffff800000000000

def Slot.ppn : Slot → BitVec 44
  | .root => KA.l3PPN
  | .child => KA.l2PPN

structure Marks where
  root : BitVec 2
  child : BitVec 2

def Marks.atLevel (p : Marks) : Nat → BitVec 2
  | 3 => p.root
  | 2 => p.child
  | _ => 0

def Marks.get (p : Marks) : Slot → BitVec 2
  | .root => p.root
  | .child => p.child

def Marks.put (p : Marks) (k : Slot) (v : BitVec 2) : Marks :=
  match k with
  | .root => { p with root := v }
  | .child => { p with child := v }

def initial : Marks := ⟨0,0⟩
def childDone : Marks := initial.put .child 1
def bothDone : Marks := childDone.put .root 1

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

abbrev hold (cpu : CPU) (p : Marks) : IProp GF := withRSW cpu p.atLevel

private abbrev guard (cpu : CPU) : IProp GF :=
  PagingMode.sv48.bootGuard cpu linearMapping (highMapping (.own 1)) outsideBoot

private def entry (k : Slot) (v : BitVec 2) : IProp GF :=
  bytesPointsTo k.pa 8 (DFrac.own 1) (ptrWithRSW k.ppn v)

private def leaf : IProp GF :=
  bytesPointsTo (KA.bootL2 + 8) 8 (DFrac.own 1) (bootLeaf KA.basePPN)

/-- The TLB invariant refers only to the leaf and its address. Software
bits in an intermediate PTE do not change either one. -/
private theorem expose (cpu : CPU) (p : Marks) :
    hold (GF := GF) cpu p ⊣⊢ guard cpu ∗ entry .root p.root ∗ entry .child p.child ∗ leaf := by
  have words : (highWithRSW p.atLevel).words (GF := GF) =
      iprop((entry .root p.root ∗ entry .child p.child ∗ emp) ∗ leaf) := by
    let a (i : Nat) : PAddr := (highWithRSW p.atLevel).path.addr (highWithRSW p.atLevel).vpn i
    unfold BootMapping.words
    simp only [show (highWithRSW p.atLevel).leaf = 1 by rfl, PagingMode.rootLevel,
      OwnedPath.ptrsTo, show 1 ≤ 2 by decide, show 1 ≤ 1 by decide, show ¬(1 ≤ 0) by decide,
      ↓reduceIte]
    have addr : a 3 = Slot.root.pa ∧ a 2 = Slot.child.pa ∧ a 1 = KA.bootL2 + 8 := by
      simp only [a, highWithRSW, highMapping, OwnedPath.addr]
      decide +kernel
    dsimp only [a] at addr ⊢
    rw [addr.1,addr.2.1,addr.2.2]
    rfl
  unfold hold withRSW guard PagingMode.bootDual PagingMode.bootGuard
  rw [words]
  constructor
  · iintro ⟨Ht,⟨⟨Hr,Hc,_⟩,Hl⟩,Hd,%tlb,Htlb,%h⟩
    iframe Ht Hd Hr Hc Hl
    iexists tlb
    iframe Htlb
    ipureintro
    exact h.swap
  iintro ⟨⟨Ht,Hd,%tlb,Htlb,%h⟩,Hr,Hc,Hl⟩
  iframe Ht Hd Hr Hc Hl
  iexists tlb
  iframe Htlb
  ipureintro
  exact h.swap

/-- Repackage the unmodified bootstrap resources without assuming a
fresh or empty TLB. -/
theorem start (cpu : CPU) : T (GF := GF) cpu ⊢ hold cpu initial := by
  unfold T hold withRSW PagingMode.bootDual
  have eq : (highWithRSW initial.atLevel).words (GF := GF) =
      (highMapping (.own 1)).words := by rfl
  rw [eq, show (highWithRSW initial.atLevel).Tracked linearMapping =
    (highMapping (.own 1)).Tracked linearMapping by rfl]

variable [BootWindow] {cfg : MConf}

theorem accessWith (cpu : CPU) (hc : Config (GF := GF) cfg) (p : Marks)
    (other : BitVec PagingMode.sv48.vpnBits → TLB_Entry → Prop) :
    Access cpu cfg (withRSW (GF := GF) cpu p.atLevel other) :=
  ⟨PagingMode.sv48.bootDual_token cpu _ _,
    fun va pa acc ha hr => translateWith p.atLevel cpu hc va pa acc ha hr,
    fun va pa acc ha hr => translateLinearWith p.atLevel cpu hc va pa acc ha hr⟩

theorem access (cpu : CPU) (hc : Config (GF := GF) cfg) (p : Marks) :
    Access cpu cfg (hold (GF := GF) cpu p) :=
  accessWith cpu hc p outsideBoot

private theorem translation (cpu : CPU) (hc : Config (GF := GF) cfg) (k : Slot) :
    transSpecA cpu cfg (guard (GF := GF) cpu) k.va (.Store .Data) k.pa := by
  have valid : linearMapping.path.validTo linearMapping.vpn 3 3 := by
    intro i lo hi
    obtain rfl : i = 3 := by omega
    exact ⟨BootWindow.ram (by decide +kernel),by decide +kernel⟩
  obtain ⟨canon,idx,pa⟩ := linearGeometry k.va (by cases k <;> decide +kernel)
    (by cases k <;> decide +kernel)
  rw [show k.pa = physLinear k.va by cases k <;> decide +kernel,← pa]
  exact PagingMode.sv48.swp_translateAddr_bootGuard cpu (.own 1) cfg false
    linearMapping (highMapping (.own 1)) hc.hok k.va canon _ (Or.inr (Or.inr (Or.inl rfl)))
    (by decide) (by decide) valid idx (disjointMappings _).symm

private def rest (p : Marks) : Slot → IProp GF
  | .root => iprop(entry .child p.child ∗ leaf)
  | .child => iprop(entry .root p.root ∗ leaf)

omit [BootWindow] in
private theorem focus (cpu : CPU) (p : Marks) (k : Slot) :
    hold (GF := GF) cpu p ⊣⊢ guard cpu ∗ entry k (p.get k) ∗ rest p k := by
  cases k
  · exact expose cpu p
  constructor
  · refine (expose cpu p).1.trans ?_
    simp only [Marks.get,rest]
    iintro ⟨Hg,Ha,Hb,Hl⟩
    iframe Hg Ha Hb Hl
  refine Entails.trans ?_ (expose cpu p).2
  simp only [Marks.get,rest]
  iintro ⟨Hg,Ha,Hb,Hl⟩
  iframe Hg Ha Hb Hl

/-- A store to either pointer replaces just its two software bits. The
other pointer, the leaf and the data frame are returned unchanged. -/
theorem store (cpu : CPU) (hc : Config (GF := GF) cfg)
    (pc npc : PAddr) (r : RegMap) (P : IProp GF) (p : Marks) (k : Slot) (v : BitVec 2)
    (address : r.get 19 = k.va) (value : r.get 10 = ptrWithRSW k.ppn v) :
    execSpecPP cpu (.own 1) .Supervisor cfg .Supervisor cfg
      (.STORE (0,.Regidx 10,.Regidx 19,8)) pc npc npc
      iprop(hold cpu p ∗ gprFile cpu r ∗ P)
      iprop(hold cpu (p.put k v) ∗ gprFile cpu r ∗ P) := by
  have addr : r.get 19 + BitVec.signExtend 64 (0 : BitVec 12) = k.va := by rw [address]; simp
  have write := execSpecF_sdMapped cpu cfg false KA.rootPPN hc.hok (guard (GF := GF) cpu)
    (PagingMode.sv48.bootGuard_token cpu _ _) pc npc 0 19 10 r k.pa
    (ptrWithRSW k.ppn (p.get k))
    (by rw [addr]; cases k <;> decide +kernel) (BootWindow.ram (by cases k <;> decide +kernel))
    (by cases k <;> decide +kernel) (by rw [addr]; exact translation cpu hc k)
  rw [value] at write
  intro Φ
  iintro ⟨Hc,Hp,Hn,⟨HT,Hr,HP⟩,HΦ⟩
  icases (focus cpu p k).1 $$ HT with ⟨Hg,Ha,Hrest⟩
  iapply write Φ
  unfold entry
  iframe Hc Hp Hn Hg Hr Ha
  inext
  iintro Hc Hp Hn ⟨Hg,Hr,Ha⟩
  iapply HΦ $$ Hc Hp Hn [Hg Ha Hrest Hr HP]
  iframe Hr HP
  iapply (focus cpu (p.put k v) k).2
  rw [show (p.put k v).get k = v by cases k <;> rfl,
    show rest (GF := GF) (p.put k v) k = rest p k by cases k <;> rfl]
  unfold entry
  iframe Hg Ha Hrest

end M0.Mapped.Pointer
