import M0.Memory.Regions.Reserved.Base

/-! The search owns two scratch spans. The region array and its source
copy are framed throughout. The final discriminant is zero on this DTB. -/
namespace M0.Regions.Reserved
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def ram (dst : Bytes) : Prop :=
  read dst 0 8 = M0.bootConfig.base ∧ read dst 8 8 = M0.bootConfig.bytes ∧ dst 16 = 8

def live : List (Reg × Addr) :=
  [(2, frameSP), (8, 512), (9, KA.sp - 0x3148), (16, 0), (18, KA.deviceTree),
   (19, destination), (20, destination + 0x3000), (21, KA.deviceTree - 0x20),
   (22, frameSP + 0x3020), (23, 1), (24, 3), (25, 2), (26, 1), (27, 512)]

private theorem cons_iff (r : RegMap) (i : Reg) (v : Addr) (xs : List (Reg × Addr))
    (hi : i ≠ 0) : known r ((i,v) :: xs) = true ↔ r.get i = v ∧ known r xs = true := by
  simp only [known, List.all_cons, Bool.and_eq_true, bne_iff_ne, checkWord_eq]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨hi, h.1⟩, h.2⟩⟩

theorem live_iff (r : RegMap) : known r live = true ↔
    r.get 2 = frameSP ∧ r.get 8 = 512 ∧ r.get 9 = KA.sp - 0x3148 ∧ r.get 16 = 0 ∧
    r.get 18 = KA.deviceTree ∧ r.get 19 = destination ∧ r.get 20 = destination + 0x3000 ∧
    r.get 21 = KA.deviceTree - 0x20 ∧ r.get 22 = frameSP + 0x3020 ∧ r.get 23 = 1 ∧
    r.get 24 = 3 ∧ r.get 25 = 2 ∧ r.get 26 = 1 ∧ r.get 27 = 512 ∧ True := by
  unfold live
  simp (disch := decide) only [cons_iff, show known r [] = true by rfl]

private theorem entry_ok (r : RegMap) (lo dst gap : Bytes) (h : Dram.recorded r lo dst gap) :
    cut0.matchesAt r lo gap = true ∧ ram dst := by
  obtain ⟨a, b, c, d, e, f, g, i, j, k, l, m, n, o, hl, hg, hr⟩ := h
  have hs := (live_iff r).mpr ⟨a, b, c, d, e, f, g, i, j, k, l, m, n, o, trivial⟩
  refine ⟨?_, hr⟩
  rw [Point.matchesAt, show cut0.regs = live by decide +kernel, hs,
    show cut0.stack.matchesBytes lo = true by rfl, (checkWord_eq _ _).mpr hl,
    (checkWord_eq _ _).mpr hg, show cut0.emptySlot = false by rfl]
  rfl

private theorem exit_ok (r : RegMap) (lo dst gap : Bytes)
    (h : cut9.matchesAt r lo gap = true) (hr : ram dst) :
    Dram.recorded r lo dst gap ∧ read gap 0x40 8 = 0 := by
  rw [Point.matchesAt, show cut9.regs = live by decide +kernel, show cut9.emptySlot = true by rfl,
    Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.and_eq_true,
    Bool.and_eq_true, Bool.and_eq_true, live_iff, checkWord_eq, checkWord_eq, checkWord_eq] at h
  obtain ⟨⟨⟨⟨⟨a, b, c, d, e, f, g, i, j, k, l, m, n, o, _⟩, _⟩, hl⟩, hg⟩, hv⟩ := h
  exact ⟨⟨a, b, c, d, e, f, g, i, j, k, l, m, n, o, hl, hg, hr⟩, hv⟩

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def arrays : IProp GF := iprop%
  ∃ (dst src : Bytes), ⌜ram dst⌝ ∗ block (phys destination) 0x3000 dst ∗ block (phys source) 0x3000 src

def result (cpu : CPU) (ro dt : Bytes) : IProp GF := iprop%
  ∃ (r : RegMap) (lo dst gap src : Bytes),
    ⌜(Dram.recorded r lo dst gap ∧ read gap 0x40 8 = 0) ∧ bootGP r⌝ ∗
    State.own cpu ⟨r, Dram.mem lo dst gap src ro dt⟩

omit [MachGS hlc GF] [CurCtx] in
private theorem shuffle (R L D G S M : IProp GF) :
    R ∗ L ∗ D ∗ G ∗ S ∗ M ⊣⊢ iprop((R ∗ L ∗ G ∗ M) ∗ D ∗ S) := by
  constructor
  · iintro ⟨Hr, Hl, Hd, Hg, Hs, Hm⟩; iframe Hr Hl Hg Hm Hd Hs
  · iintro ⟨⟨Hr, Hl, Hg, Hm⟩, Hd, Hs⟩; iframe Hr Hl Hd Hg Hs Hm

theorem split (cpu : CPU) (r : RegMap) (lo dst gap src ro dt : Bytes) :
    State.own (GF := GF) cpu ⟨r, Dram.mem lo dst gap src ro dt⟩ ⊣⊢ iprop(
      State.own cpu ⟨r, work lo gap ro dt⟩ ∗
      block (phys destination) 0x3000 dst ∗ block (phys source) 0x3000 src) :=
  shuffle (GF := GF) (gprFile cpu r) (block deep 0x6d18 lo) (block (phys destination) 0x3000 dst)
    (block Search.gapPA 0xf0 gap) (block (phys source) 0x3000 src) (owns (sharedMem ro dt))

theorem enter (cpu : CPU) (ro dt : Bytes) :
    Dram.result (GF := GF) cpu ro dt ⊢ cut0.own cpu ro dt ∗ arrays := by
  unfold Dram.result Point.own arrays
  iintro ⟨%r, %lo, %dst, %gap, %src, %h, Hs⟩
  obtain ⟨hc, hr⟩ := entry_ok _ _ _ _ h.1
  icases (split cpu r lo dst gap src ro dt).1 $$ Hs with ⟨Hs, Hd, Hb⟩
  isplitl [Hs]
  · iexists r, lo, gap; iframe Hs; ipureintro; exact ⟨hc,h.2⟩
  iexists dst, src
  iframe Hd Hb
  ipureintro
  exact hr

theorem leave (cpu : CPU) (ro dt : Bytes) :
    cut9.own cpu ro dt ∗ arrays ⊢@{IProp GF} result cpu ro dt := by
  unfold Point.own arrays result
  iintro ⟨⟨%r, %lo, %gap, %h, Hs⟩, %dst, %src, %hr, Hd, Hb⟩
  iexists r, lo, dst, gap, src
  isplit
  · ipureintro; exact ⟨exit_ok _ _ _ _ h.1 hr,h.2⟩
  iapply (split cpu r lo dst gap src ro dt).2
  iframe Hs Hd Hb

end M0.Regions.Reserved
