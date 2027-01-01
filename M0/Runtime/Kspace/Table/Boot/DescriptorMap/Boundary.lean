import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Loop
import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Destination
import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Level
import M0.Runtime.Kspace.Table.Boot.Install.Series.Link

/-! The descriptor run uses a single table until the index wraps or
the remaining bytes require a smaller leaf. A first run can cross
one boundary but cannot exhaust a second table at the same time. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear Linear.Fill
open Report (Word)

set_option maxHeartbeats 2600000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u v w z : State} {a word child : PAddr}
    {img : Image} {r : FreeRAM} {x y : BitVec 32} {real : BootImage} {i d : Nat}

open Cursor.New
variable {g : Pack.Guard} {inv : Cached.Inventory}

open DirectMap
open Cursor.Dfs.Start (Depth)
variable {parent : PAddr} {l : Depth} {page : Page}

open FrameMeta

def batch (b : BootConfig) (r : FreeRAM) (a word parent : PAddr) : Install.Series.Request :=
  ⟨base b,descriptorStart b,length b,width b,livePage b,destination b r a parent,word,false⟩

def mappedLeaves (b : BootConfig) :=
  Install.Series.length (width b) (descriptorStart b) (length b)

def bytesLeft (b : BootConfig) := Install.Series.left (width b) (length b) (mappedLeaves b)
def endPC (b : BootConfig) := Loop.targetPCAt .descriptors (bytesLeft b)

theorem startBounds (p : Plan b) (small : Cursor.wide b.limit = false) :
    0xffffe00000000000 ≤ (descriptorStart b).toNat ∧
    (descriptorStart b).toNat < 0xffffe00004000000 ∧
    (descriptorStart b).toNat % 4096 = 0 := by
  have image : b.ram.base < KA.linked.physBase.toNat := p.layout.before
  have bound := Nat.lt_trans image (show KA.linked.physBase.toNat < 2^32 by decide +kernel)
  have left := (descriptorRange p small).1
  rw [left,trackedBase]
  omega

theorem indexValue (l : Page) (va : PAddr) :
    (Forward.Inside.index l va).toNat = (Forward.advanceAt va l).toNat / l.width % 512 := by
  rw [Forward.Inside.index,slotIndex,Table.Enter.ord,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans (slotBound ..) (by decide))]
  rfl

theorem higherInside {va : PAddr}
    (lo : 0xffffe00000000000 ≤ va.toNat) (hi : va.toNat < 0xffffe00008000000)
    (aligned : va.toNat % 4096 = 0) (edge : Forward.Inside.index .base va = 0) :
    Check.shiftedLevel (.large .second) (Forward.advanceAt va .base) &&& 511 ≠ 0 := by
  have moved : (Forward.advanceAt va .base).toNat = va.toNat + 4096 := by
    rw [Install.advanceVA (l := .base) aligned,BitVec.toNat_add,Page.bytes]
    change (_ + 4096) % 2^64 = _
    omega
  have zero := indexValue .base va
  rw [edge,moved] at zero
  change 0 = _ / 4096 % 512 at zero
  intro wrap
  rw [slotIndex] at wrap
  have nonzero := congrArg BitVec.toNat wrap
  rw [Table.Enter.ord,BitVec.toNat_ofNat,Nat.mod_eq_of_lt
    (Nat.lt_trans (slotBound ..) (by decide)),slot,moved] at nonzero
  change _ / 2097152 % 512 = 0 at nonzero
  omega

theorem allowed (p : Plan b) (small : Cursor.wide b.limit = false) (region : Backed b)
    (ne : (width b).tag ≠ (livePage b).tag) : Forward.Boundary.Allowed (width b) (livePage b) := by
  have le := widthBound p small region
  have top : livePage b = .large .third ∨ livePage b = .large .second ∨ livePage b = .base := by
    unfold livePage
    split
    · split <;> simp
    simp
  cases w : width b with
  | base =>
    rw [w] at ne
    rcases top with h|h|h
    · exact .inr h
    · exact .inl h
    exact (ne (congrArg Page.tag h.symm)).elim
  | large j =>
    rw [w] at ne le
    cases j <;> rcases top with h|h|h <;> rw [h] at le ne ⊢ <;>
      first | rfl | exact (ne rfl).elim | exfalso; revert le; decide +kernel

theorem initialBound (p : Plan b) (small : Cursor.wide b.limit = false) (region : Backed b) :
    (base b).toNat + (length b).toNat ≤ 2^54 := by
  have size : (length b).toNat = bytesFor b.ram := (Descriptor.sizes p.valid).2.2.2.1
  have limit : b.limit.toNat = b.ram.limit := Nat.mod_eq_of_lt p.top.2
  have narrow : b.limit.toNat < 2^39 := by
    simp only [Cursor.wide,decide_eq_false_iff_not] at small
    omega
  have endAt := region.inside.2
  omega

theorem batchValid (p : Plan b) (small : Cursor.wide b.limit = false) (region : Backed b) :
    Install.Series.Valid (batch b r a word parent) := by
  have span := initialSpan p small region
  refine ⟨span,initialBound p small region,widthBound p small region,?_⟩
  intro i more cross
  change i < mappedLeaves b at more
  have stage := Nat.le_of_lt more
  have aligned := (span.rangeAt stage).target
  have va := (span.addrs stage).2.1
  have bound := (Install.Series.extent (i := i) (l := width b) (va := descriptorStart b)
    (n := length b) stage).2
  obtain ⟨ne,edge⟩ := cross
  refine ⟨allowed p small region ne,?_⟩
  change Forward.Boundary.InsideAt (width b) (livePage b)
    (Install.Series.pos (width b) (descriptorStart b) i)
  change Forward.Inside.index (width b) (Install.Series.pos (width b) (descriptorStart b) i) = 0 at edge
  cases w : width b with
  | large j => trivial
  | base =>
    rw [w] at va aligned edge
    change _ = _ + i * 4096 at va
    obtain ⟨lo,hi,_⟩ := startBounds p small
    intro _
    exact higherInside (by omega) (by omega) aligned edge

end M0.Runtime.Kspace.Table.Boot.DescriptorMap
