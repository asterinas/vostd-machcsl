import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Drop.Input
import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Boundary

/-! The first descriptor lies in the first GiB of the descriptor
region. Consequently the level-two and level-three roots share their
base. The exclusive end is computed from the actual ELF request. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap.Drop
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear Linear.Fill
open DirectMap
open Cursor.Dfs.Start (Slice Depth)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

variable {b : BootConfig} {s t u v z : State} {a word parent child : PAddr}
    {r : FreeRAM} {m : Memory} {i d : Nat} {l : Depth} {f : Bytes} {allow : PAddr → Prop}

def scan (b : BootConfig) (l : Depth) : Slice := { slice b with depth := l }

theorem offsets (p : Plan b) (small : Cursor.wide b.limit = false) (l : Depth) :
    (scan b l).beginOffset.toNat = (descriptorStart b).toNat - 0xffffe00000000000 ∧
    (scan b l).endOffset.toNat = (descriptorEnd b).toNat - 0xffffe00000000000 := by
  obtain ⟨first,ordered,_⟩ := interval p small
  have left : (0xffffe00000000000 : PAddr) ≤ descriptorStart b := first
  have right : (0xffffe00000000000 : PAddr) ≤ descriptorEnd b := Nat.le_trans first (Nat.le_of_lt ordered)
  exact ⟨BitVec.toNat_sub_of_le left,BitVec.toNat_sub_of_le right⟩

theorem first (p : Plan b) (small : Cursor.wide b.limit = false) (narrow : l ≠ .fourth) :
    (scan b l).first = slot (.large l) (descriptorStart b) := by
  obtain ⟨lo,hi,_⟩ := startBounds p small
  rw [Slice.first,(offsets p small l).1,slot]
  change _ / l.width = _ / l.width % 512
  cases l <;> first | exact (narrow rfl).elim | simp only [Depth.width,Depth.bits]; omega

theorem widthCase (tag : livePage b = .large l) :
    (lower b = true ∧ l = .second) ∨ (lower b = false ∧ l = .third) := by
  unfold livePage at tag
  cases top : lower b <;> cases inner : Allocate.deeper b <;> simp_all

theorem rootSpan (p : Plan b) (small : Cursor.wide b.limit = false)
    (tag : livePage b = .large l) :
    (scan b l).Valid ∧
      Cursor.Lock.alignedMaskAt (guard b).level &&& descriptorStart b = (scan b l).base := by
  rcases widthCase tag with ⟨go,rfl⟩ | ⟨go,rfl⟩
  · obtain ⟨first,last,_⟩ := startBounds p small
    have pos := (interval p small).2.1
    have top := withinSlot p small go
    have eq : (descriptorStart b).toNat / 2^30 * 2^30 = 0xffffe00000000000 := by omega
    refine ⟨⟨?_,?_⟩,?_⟩
    · rw [(offsets p small .second).1,(offsets p small .second).2]
      omega
    · rw [(offsets p small .second).2]
      change _ ≤ 512 * 2^21
      omega
    rw [← liveTag small,tag]
    apply BitVec.eq_of_toNat_eq
    exact (shiftedBase (descriptorStart b)).trans eq
  exact ⟨valid p small,by rw [guard,ite_eq_right (by simp [go])]; exact aligned p small⟩

theorem ready (h : Post b s t child) (p : Plan b) (small : Cursor.wide b.limit = false)
    (held : Cursor.Lock.HeldAt b s.mem child (livePage b).level)
    (tag : livePage b = .large l) :
    Release.Enter.Ready b t child cursorDepth (scan b l) := by
  have now := afterDrop h p held
  rw [tag] at now
  obtain ⟨bounds,mask⟩ := rootSpan p small tag
  exact ⟨room,h.stack,h.space,now.frame,now.level,h.descriptor,h.subtree.trans mask,
    h.beginAt,h.stop,bounds⟩

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Drop
