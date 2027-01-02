import M0.Runtime.Kspace.Table.Boot.Linear.Fill.Node

/-! Borrow the installed root image and execute the descriptor lookup
through the child-level comparison. No lower PTE has been loaded yet. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear.Fill
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {b : BootConfig} {s t u v z w y j : State} {a word : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32} {real : BootImage} {i k : Nat}

def selectionRows := lookupRows ++ Cursor.Find.rows
def selectionPC (b : BootConfig) := Cursor.Find.nextPC (stopAtChild b)

structure Selected (img : Image) (b : BootConfig) (s z : State) (r : FreeRAM)
    (a : PAddr) (x : BitVec 32) (word : PAddr) : Prop where
  trace : ∃ t child, AtLookup img b s t r a x word ∧
    (result b r a).children[192]? = some child ∧ child ≠ a+4096 ∧
    Cursor.Find.Lookup b.ram a child (result b r a).page 448 ∧
    z = Cursor.Find.found t a child 448 (result b r a).page
  node : Cursor.Node b z.mem (z.regs.get 9) 3
  count : Report.Word z.mem (Slot.pa b (z.regs.get 9) 0) 2 0
  mapped : Memset.Region b.ram (z.regs.get 9) 4096

theorem Selected.mapping (h : Selected img b s z r a x word) :
    ∃ t, Final img b s t r a x word := by
  obtain ⟨_,_,out,_⟩ := h.trace
  exact out.mapping

theorem Selected.fields (h : Selected img b s z r a x word) :
    (result b r a).children[192]? = some (z.regs.get 9) ∧
    z.regs.get 9 ≠ a+4096 ∧ z.regs.get 18 = 448 ∧ z.regs.get 27 = 3 ∧
    z.regs.get 19 = descriptorStart b ∧ z.regs.get 24 = descriptorEnd b + (-1) ∧
    z.regs.get 21 = descriptorLevel b ∧ Walk.StackSpace z.mem ∧ endAt b = b.limit.toNat := by
  obtain ⟨t,child,⟨_,done,out⟩,idx,distinct,_,rfl⟩ := h.trace
  have keep := Cursor.Find.kept t a child 448 (result b r a).page
  exact ⟨idx,distinct,rfl,rfl,(keep 19 (by decide)).trans out.start,
    (keep 24 (by decide)).trans out.last,(keep 21 (by decide)).trans out.order,
    out.space,done.account⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem selectChild (small : Cursor.wide b.limit = false) (h : AtLookup img b s t r a x word) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Cursor.Find.entry
      iprop(t.own cpu ∗ owned b real r a word) Cursor.Find.rows (selectionPC b)
      iprop(∃ z : State, ⌜Selected img b s z r a x word⌝ ∗ z.own cpu ∗ owned b real r a word) := by
  obtain ⟨child,idx,diff,lookup⟩ := h.slot small
  have hit := List.mem_reverse.mp (List.mem_of_getElem? idx)
  have idle := (h.siblings p cov small child hit diff).2
  have path := Cursor.Find.shared cpu hc image (Tree.access cpu hc b rsw) ram
    (h.shared p small) lookup
  apply (path.frame iprop(block (a+4096) 4096 (finalTable b r a word) ∗ lowerTables b r a word ∗
    (block a 4096 (result b r a).page -∗ block (a+4096) 4096 (finalTable b r a word) -∗
      lowerTables b r a word -∗ owned b real r a word))).consequence
  · iintro ⟨Ht,Hp⟩
    icases views b real r a word $$ Hp with ⟨Hr,Ho,Hl,Hclose⟩
    iframe Ht Hr Ho Hl Hclose
  unfold State.own
  iintro ⟨⟨⟨Hz,Hm⟩,Hr⟩,Ho,Hl,Hclose⟩
  ihave %facts := idleNode (GF := GF)
    (m := (Cursor.Find.found t a child 448 (result b r a).page).mem) idle p $$ Hm
  iexists (Cursor.Find.found t a child 448 (result b r a).page)
  iframe Hz Hm
  isplitl []
  · ipureintro
    exact ⟨⟨t,child,h,idx,diff,lookup,rfl⟩,facts.1,facts.2,idle.mapped⟩
  iapply Hclose $$ Hr Ho Hl

theorem toChild (elf : Kspace.Next.ImageOK img) (h : FirstMapping img b s u r a x word)
    (small : Cursor.wide b.limit = false) (isa : PTE.Encode.ISA s.mem word b.harts) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg DirectMap.returnPC
      iprop(u.own cpu ∗ mappedPage b real r a word) selectionRows (selectionPC b)
      iprop(∃ z : State, ⌜Selected img b s z r a x word⌝ ∗ z.own cpu ∗ owned b real r a word) :=
  (toLookup (rsw := rsw) (real := real) cpu hc image p cov ram elf h small isa).bind
    (own := fun t : State => iprop(t.own cpu ∗ owned b real r a word))
    (fun _ out => selectChild cpu hc image p cov ram small out)


end M0.Runtime.Kspace.Table.Boot.Linear.Fill
