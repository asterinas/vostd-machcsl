import M0.Runtime.Kspace.Table.Cursor.Dfs.Descend.Upper

/-! The callback writes only the child lock word. The child level
precedes that word, and the recursive pointer spill is on the stack. -/
namespace M0.Runtime.Kspace.Table.Cursor.Dfs.Descend
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Iris
open Start (Depth Slice)

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

variable {b : BootConfig} {s t u v : State} {a z : PAddr}
    {d i : Nat} {x : BitVec 32} {r : Slice} {l : Depth}

theorem keep (out : Acquired b s t a x) (k : BitVec 5)
    (other : k ∉ [1,5,10,11,12,13,14,15,16,17]) :
    (result t a d r i l).regs.get k = s.regs.get k := by
  have old : t.regs.get k = (called s).regs.get k := by
    apply out.keeps
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at other ⊢
    grind
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at other
  obtain ⟨ra,_,a0,a1,a2,a3,a4,a5,_,_⟩ := other
  have before : (called s).regs.get k = s.regs.get k := by
    simp only [called,State.set,RegMap.get,RegMap.set,ite_eq_right ra]
  refine Eq.trans ?_ (old.trans before)
  simp only [result,send,upper,lower,State.set,RegMap.get,RegMap.set,ite_eq_right ra,
    ite_eq_right a0,ite_eq_right a1,ite_eq_right a2,ite_eq_right a3,ite_eq_right a4,
    ite_eq_right a5]

theorem resultMem : (result t a d r i l).mem =
    put (physical (Start.sp d + 16)) 8 (Slot.va a 0) t.mem := by
  simp only [result,send,upper,lower,State.set]

theorem edits :
    Writes t.mem (result t a d r i l).mem (physical (Start.sp d + 16)) 8 := by
  rw [resultMem]
  exact Writes.store t.mem (physical (Start.sp d + 16)) 8 (Slot.va a 0)

theorem post (p : Plan b) (h : Ready b s a d r i l x) (out : Acquired b s t a x) :
    Post b s (result t a d r i l) a d r i l x := by
  have stamp : Writes s.mem t.mem (Slot.pa b a 0 + 4) 4 := out.writes
  have save := edits (t := t) (a := a) (d := d) (r := r) (i := i) (l := l)
  have slot := (h.room.slot 16).1
  have off : (physical (Start.sp d + 16)).toNat =
      initStackPA.toNat + (d-128+16) := (h.room.slot 16).2
  have depth := h.room.upper
  have bottom := h.room.lower
  have above := h.frame.afterDataAt p 0 (by decide)
  have sep : initStackPA.toNat + initStackSize ≤ Input.Tail.apPA.toNat := by decide +kernel
  have lev : (Slot.pa b a 0 + 3).toNat = (Slot.pa b a 0).toNat + 3 :=
    Slot.fieldNat (i := 3) (h.frame.paAligned p 0 (by decide)) (by decide)
  have field : (Slot.pa b a 0 + 4).toNat = (Slot.pa b a 0).toNat + 4 :=
    Slot.fieldNat (i := 4) (h.frame.paAligned p 0 (by decide)) (by decide)
  have ptr : PadIntegral.Read imageBank (result t a d r i l).mem (Start.sp d + 16) 8
      (Slot.va a 0) := by
    rw [resultMem]
    exact ⟨slot.1,same (stamp.has (h.space slot.2)) (Slot.va a 0)⟩
  have stack : t.regs.get 2 = Start.sp d := (out.keeps 2 (by decide)).trans h.stack
  exact ⟨stack,fun ok => save.has (stamp.has (h.space ok)),rfl,ptr,
    save.keep (stamp.keep h.level (.inr (by rw [lev,field]))) (.inl (by omega)),
    save.keep out.word (.inl (by omega)),rfl,rfl,rfl,out.keeps 19 (by decide),
    out.keeps 18 (by decide),rfl,keep out,_,stamp,save⟩

end M0.Runtime.Kspace.Table.Cursor.Dfs.Descend
