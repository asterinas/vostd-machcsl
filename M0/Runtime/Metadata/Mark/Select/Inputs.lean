import M0.Runtime.Metadata.Mark.Select.Spec
import M0.Runtime.Metadata.Mark.Clip
import M0.Memory.FrameMeta.Extrema.Table

/-! The minimum/maximum pass used a pointer to the tag. The reverse
walk uses a pointer to the start of the next record. Reuse the same
alignment, translation and array ownership lemmas for all three reads. -/
namespace M0.Runtime.Metadata.Mark.Select
open MachCSL M0.Early M0.Regions.Normalize Allocation Borrow

set_option maxHeartbeats 1400000
set_option maxRecDepth 32768

theorem step (j : Nat) : cursor (j+1) = cursor j + 24 := by
  simp only [cursor,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
  rfl

theorem back (j : Nat) : cursor (j+1) + (-24) = cursor j := by
  rw [step,BitVec.add_assoc,← BitVec.sub_eq_add_neg,BitVec.sub_self,BitVec.add_zero]

theorem before (j : Nat) : cursor (j+1) + (-16) = cursor j + 8 := by
  rw [step,BitVec.add_assoc]
  rfl

theorem last (j : Nat) : cursor (j+1) + (-8) = cursor j + 16 := by
  rw [step,BitVec.add_assoc]
  rfl

theorem record {m : Memory} {x : Region} {j : Nat}
    (bound : j < capacity) (e : Report.Entry m j x) : Record m j x := by
  have row := FrameMeta.Extrema.ofEntry bound e
  have eq : FrameMeta.Extrema.cursor j = cursor j + 16 := by
    change KA.earlyInfo + 0x48 + FrameMeta.Extrema.offset j = KA.earlyInfo + 0x38 + FrameMeta.Extrema.offset j + 16
    rw [BitVec.add_assoc (KA.earlyInfo + 0x38),BitVec.add_comm (FrameMeta.Extrema.offset j),← BitVec.add_assoc]
    rfl
  rw [eq] at row
  obtain ⟨t,a,l⟩ := row
  rw [BitVec.add_sub_cancel] at a
  rw [BitVec.sub_eq_add_neg,BitVec.add_assoc] at l
  exact ⟨⟨a.legal,a.value⟩,⟨l.legal,l.value⟩,⟨t.legal,t.value⟩⟩

variable {b : BootConfig} {s : State} {first : Bool}

theorem ready (p : Plan b) (table : Table (layoutFor b).regions s.mem)
    (pub : Track.Published (Track.region b) s.mem) (jump : Jump s.mem)
    (j : Fin (layoutFor b).regions.length)
    (regs : Registers s.regs (j.val+1)) (info : s.regs.get 9 = point)
    (mode : s.regs.get 10 = flag first)
    (tag : first → (layoutFor b).regions[j].tag = 8) :
    Ready j (Track.region b).start (layoutFor b).regions[j] first s := by
  have mem := List.getElem_mem (l := (layoutFor b).regions) j.isLt
  refine ⟨regs,fun h => ⟨tag h,usableActive p mem (tag h)⟩,mode,info,?_,?_,jump,tags mem⟩
  · exact record (Nat.lt_of_lt_of_le j.isLt table.fits) (table.entries.2 j)
  exact ⟨by decide +kernel,pub.beginAt⟩

end M0.Runtime.Metadata.Mark.Select
