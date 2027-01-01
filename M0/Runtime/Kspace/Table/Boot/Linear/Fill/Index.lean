import M0.Runtime.Kspace.Table.Boot.Linear.Fill.Lookup
import M0.Runtime.Kspace.Table.Cursor.Find.Page
import M0.Runtime.Kspace.Table.Cursor.Find.Link

/-! Both ends of the descriptor array use root slot 448. The child
is the one stored by the constructor at offset 192, distinct from
the first child used by the direct-map insertion loop. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear.Fill
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {b : BootConfig} {s t u v z w y j : State} {a word : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32} {real : BootImage} {i k : Nat}

open FrameMeta

def stopAtChild (b : BootConfig) := decide (2^30 ≤ bytesFor b.ram)

theorem descriptorIndices (p : Plan b) (small : Cursor.wide b.limit = false) :
    Cursor.Find.index (descriptorStart b) = 448 ∧
      Cursor.Find.index (descriptorEnd b + (-1)) = 448 := by
  obtain ⟨start,_,width,last,_⟩ := descriptorRange p small
  have bound := (FrameMeta.endpoints p.valid).2
  have base := (FrameMeta.countBounds p.valid).2.1
  have size := (Descriptor.sizes p.valid).2.2.2.1
  simp only [Cursor.wide,decide_eq_false_iff_not] at small
  have endPos : (1 : PAddr) ≤ descriptorEnd b := by
    rw [BitVec.le_def,descriptorEnd,last]
    change 1 ≤ _
    omega
  have high : (descriptorEnd b + (-1)).toNat =
      0xffffe00000000000 + trackedBase b.ram / 64 + bytesFor b.ram - 1 := by
    rw [BitVec.add_neg_eq_sub,BitVec.toNat_sub_of_le endPos,descriptorEnd,last]
    rfl
  have slot (addr : PAddr)
      (range : 0xffffe00000000000 ≤ addr.toNat ∧ addr.toNat < 0xffffe08000000000) :
      Cursor.Find.index addr = 448 := by
    rw [Cursor.Find.atDirect (n := addr.toNat - 0xffff800000000000) (by omega) (by omega),
      show (addr.toNat - 0xffff800000000000) / 2^39 = 192 by omega]
    rfl
  constructor <;> apply slot <;> constructor <;> omega

theorem AtLookup.shared (h : AtLookup img b s z r a x word)
    (p : Plan b) (small : Cursor.wide b.limit = false) :
    Cursor.Find.Shared z a 448 (stopAtChild b) := by
  obtain ⟨_,_,out⟩ := h.trace
  obtain ⟨lo,hi⟩ := descriptorIndices p small
  refine ⟨out.top,?_,?_,out.base,out.mask,out.table,out.empty,by decide,by rw [out.start]; exact lo,
    by rw [out.last]; exact hi⟩
  · rw [out.order,descriptorOrder p small]
    split
    · rfl
    split <;> rfl
  rw [out.order,descriptorOrder p small,stopAtChild]
  split
  next yes => rw [decide_eq_true yes]; rfl
  next no => rw [decide_eq_false no]; split <;> rfl

theorem AtLookup.rootPage (h : AtLookup img b s z r a x word)
    (small : Cursor.wide b.limit = false) :
    ∃ page : Replenish.Cycle.RootPage b a r (result b r a),
      page.child 0 = a + 4096 ∧ Memset.Region b.ram a 4096 := by
  obtain ⟨_,final⟩ := h.mapping
  obtain ⟨_,advanced,_⟩ := final.trace
  obtain ⟨_,reached,_⟩ := advanced.trace
  obtain ⟨_,first⟩ := reached.first
  obtain ⟨seen,_⟩ := first.install small
  obtain ⟨_,⟨_,_,_,closed,installed,page⟩,_⟩ := seen.edits small
  exact ⟨page,neighbour installed page,closed.mapped⟩

theorem AtLookup.slot (h : AtLookup img b s z r a x word)
    (small : Cursor.wide b.limit = false) :
    ∃ child, (result b r a).children[192]? = some child ∧ child ≠ a+4096 ∧
      Cursor.Find.Lookup b.ram a child (result b r a).page 448 := by
  obtain ⟨page,head,mapped⟩ := h.rootPage small
  refine ⟨page.child 192,page.lookup 192,?_,Cursor.Find.Lookup.atSlot page mapped 192⟩
  rw [← head]
  exact fun eq => (by decide : (192 : Fin 256) ≠ 0) (page.unique eq)


end M0.Runtime.Kspace.Table.Boot.Linear.Fill
