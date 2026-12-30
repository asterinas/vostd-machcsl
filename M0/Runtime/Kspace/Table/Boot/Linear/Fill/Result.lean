import M0.Runtime.Kspace.Table.Boot.Linear.Fill.Finish
import M0.Runtime.Kspace.Table.Boot.Linear.Address

/-! Decode the exact tables at the endpoint of the executed loop. The
exclusive end excludes the uninstalled 4 KiB suffix on a mixed path. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear.Fill
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {b : BootConfig} {s t u v z w y j : State} {a word : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32} {real : BootImage} {i k : Nat}

def endPC (b : BootConfig) :=
  if b.limit.toNat % 2^30 = 0 then KA.cursorNew else tailPC b

def endAt (b : BootConfig) := through b (slots b)

structure Final (img : Image) (b : BootConfig) (s z : State) (r : FreeRAM)
    (a : PAddr) (x : BitVec 32) (word : PAddr) : Prop where
  bounds : Cursor.Range b.limit
  trace : ∃ t, Advanced img b s t r a x word ∧
    if b.limit.toNat % 2^30 = 0 then z = t else Exit img b z r a word

theorem Final.aligned (h : Final img b s z r a x word) (zero : b.limit.toNat % 2^30 = 0) :
    endPC b = KA.cursorNew ∧ ∃ u, Reached img b s u r a x word ∧ ReadyNext b u z a word := by
  obtain ⟨t,first,eq⟩ := h.trace
  rw [ite_eq_left zero] at eq
  subst z
  exact ⟨ite_eq_left zero,(first.aligned zero).2⟩

theorem Final.complete (h : Final img b s z r a x word) (rest : b.limit.toNat % 2^30 ≠ 0)
    (done : residue b = 0) :
    endPC b = Loop.finishedPC ∧ z.regs.get 10 = b.limit ∧ Ready img b z r a word (slots b) := by
  obtain ⟨_,_,out⟩ := h.trace
  rw [ite_eq_right rest] at out
  rw [endPC,ite_eq_right rest]
  exact out.complete h.bounds done

theorem Final.mixed (h : Final img b s z r a x word) (more : residue b ≠ 0) :
    endPC b = AllocEntry.reprReturn ∧
      ∃ t, Ready img b t r a word (slots b) ∧ Prepared img b t z r a word := by
  have rest : b.limit.toNat % 2^30 ≠ 0 := by
    have := medium more
    omega
  obtain ⟨_,_,out⟩ := h.trace
  rw [ite_eq_right rest] at out
  rw [endPC,ite_eq_right rest]
  exact out.mixed more

theorem Final.account (h : Final img b s z r a x word) :
    endAt b + residue b = b.limit.toNat := by
  rw [endAt,through]
  split
  · rename_i zero
    simp [residue,zero]
  rw [← posNat (Nat.le_refl _),← (endFacts h.bounds).1]
  exact (range h.bounds (Nat.le_refl _)).account

theorem Final.mapped (h : Final img b s z r a x word) (small : Cursor.wide b.limit = false)
    {pa : PAddr} (covered : pa.toNat < endAt b) :
    if pa.toNat < count b * 2^30 then Resolves (finalTable b r a word) b r a word pa
    else TailResolvesAt b r a word pa (slots b) := by
  obtain ⟨_,first,_⟩ := h.trace
  exact first.mappedThrough small (Nat.sub_le _ 1) covered

theorem Final.missing (h : Final img b s z r a x word) (small : Cursor.wide b.limit = false)
    {pa : PAddr} (lo : endAt b ≤ pa.toNat) (hi : pa.toNat < 2^39) :
    MissingAt b r a word pa (slots b) := by
  obtain ⟨_,first,_⟩ := h.trace
  exact first.missingThrough small lo hi

end M0.Runtime.Kspace.Table.Boot.Linear.Fill
