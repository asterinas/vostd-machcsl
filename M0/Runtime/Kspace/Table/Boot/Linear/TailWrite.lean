import M0.Runtime.Kspace.Table.Boot.Install.Link
import M0.Runtime.Kspace.Table.Boot.Linear.Leaf
import M0.Runtime.Kspace.Table.Boot.Linear.Reattach

/-! The first smaller leaf lives in slot zero of a fresh page. Both
levels use the same Entry::replace path and the same encoding, but
the parent frames kept across the write differ. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 3200000

variable {b : BootConfig} {s t u v z w : State} {a word child : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32} {real : BootImage}

variable {l : DirectMap.Page}

def tailTable (b : BootConfig) (word : PAddr) :=
  Install.page (fun _ => 0) 0 (offset (count b)) word

theorem tailSlot (b : BootConfig) (word : PAddr) (i : Nat) :
    Table.Enter.selected (tailTable b word) i =
      if i = 0 then PageEntry.value (offset (count b)) (Leaf.byte word) else 0 := by
  rw [tailTable,Install.page,PTE.Write.selected,Table.Enter.selectedZero]

theorem tailLeaf (word : PAddr) (small : Cursor.wide b.limit = false) :
    ((Table.Enter.selected (tailTable b word) 0 <<< 2) &&& Borrow.Setup.ppnMask) =
        offset (count b) ∧
    (Table.Enter.selected (tailTable b word) 0 &&& 1023) =
      if PageEntry.enabled (Leaf.byte word) then 0xe7 else 0x27 := by
  rw [tailSlot,ite_eq_left rfl]
  exact decodePage (fits small (Nat.le_refl _)) (Leaf.byte word)

abbrev TailWrite (b : BootConfig) (s t : State) (child word : PAddr) (l : DirectMap.Page) :=
  Install.Insert.Post b s t child l (offset (count b)) word 0 0

theorem insertIncluded : Install.Insert.rows ⊆ rows := by
  intro i h
  apply List.mem_append_right
  apply List.mem_append_left
  simp only [Install.rows,leafRows,Install.Insert.rows,List.mem_append] at h ⊢
  grind only

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def mediumPages (b : BootConfig) (real : BootImage) (r : FreeRAM) (a word : PAddr) : IProp GF :=
  iprop((block (a+4096) 4096 (extended b r a word) ∗ block (newPage b r a) 4096 (tailTable b word)) ∗
    otherPages b real r a)

def basePages (b : BootConfig) (real : BootImage) (r : FreeRAM) (a word : PAddr) : IProp GF :=
  iprop(block (newPage b r a) 4096 (nestedTable b r a) ∗
    block (nestedPage b r a) 4096 (tailTable b word) ∗ nestedRest b real r a word)

def tailPages (b : BootConfig) (real : BootImage) (r : FreeRAM) (a word : PAddr) : IProp GF :=
  if 2^21 ≤ b.limit.toNat % 2^30 then mediumPages b real r a word else basePages b real r a word

variable [BootWindow] {cfg : MConf} {rsw : Nat → BitVec 2}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem writeTail (small : Cursor.wide b.limit = false) (region : Memset.Region b.ram child 4096)
    (input : owns (GF := GF) s.mem ⊢ ⌜PTE.Vacant.Ready b s child cursorDepth
      l 0 0 (offset (count b)) 0 (direct (offset (count b))) ∧ PTE.Encode.ISA s.mem word⌝) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg KA.pteReplace
      iprop(s.own cpu ∗ block child 4096 (fun _ => 0)) Install.Insert.rows PTE.Write.exitPC
      iprop(∃ t : State, ⌜TailWrite b s t child word l⌝ ∗ t.own cpu ∗ block child 4096 (tailTable b word)) := by
  intro code ok
  unfold Binary.resumeAt State.own TailWrite tailTable
  iintro ⟨Hw,Hc,Hclk,Hp,HT,⟨⟨Hr,Hm⟩,Hpage⟩,HΦ⟩
  ihave %pre := input $$ Hm
  have ready : Install.Insert.Ready b s child l (offset (count b)) word 0 0 :=
    ⟨pre.1,pre.2,guard small (Nat.le_refl _),region,by decide⟩
  have path := Install.Insert.run (rsw := rsw) cpu hc image p cov ram ready (fun _ => 0) code ok
  unfold Binary.resumeAt State.own at path
  iapply path
  iframe Hw Hc Hclk Hp HT Hr Hm Hpage HΦ

end M0.Runtime.Kspace.Table.Boot.Linear
