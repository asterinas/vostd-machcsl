import M0.Certificates.Family.Queries.SkipEnter.Call
import M0.Certificates.Family.Queries.SkipReturn.Memory

/-! The new frame lies below the shared stream. Build the caller's
save-slot invariant directly from the actual stores. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipEnter
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (Source Word BytesAt Writable addr add4 cancel4 storeStep)

set_option maxHeartbeats 4400000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s : Model} {r : Regs} {cs : Cells} {sp cur p n : PAddr} {caller : Value} {j len : Nat}

open SkipReturn (Slot Saved)

structure Position (cs : Cells) (cur : PAddr) (j len : Nat) : Prop where
  ptr : Slot cs (cur+0) (.ptr (addr j))
  left : Slot cs (cur+8) (.lit (addr len))

/-- Offsets increase across the five eight-byte slots. -/
structure Order (sp : PAddr) : Prop where
  a : offset (sp+40)+8 ≤ offset (sp+48)
  b : offset (sp+48)+8 ≤ offset (sp+56)
  c : offset (sp+56)+8 ≤ offset (sp+64)
  d : offset (sp+64)+8 ≤ offset (sp+72)

private theorem stays {a : PAddr} {v : Value} (slot : Slot cs a v)
    (ok : ∀ k ∈ [40,48,56,64,72], Cell.disjoint ⟨offset (sp+k),8,.lit 0⟩ ⟨offset a,8,v⟩ = true) :
    Slot (saved cs sp r) a v := by
  let push := fun (k : PAddr) (i : BitVec 5) => Cell.mk (offset (sp+k)) 8 (r.get i)
  have a := slot.put (push 72 1) (ok 72 (by simp))
  have b := a.put (push 64 8) (ok 64 (by simp))
  have c := b.put (push 56 9) (ok 56 (by simp))
  have e := c.put (push 48 18) (ok 48 (by simp))
  exact e.put (push 40 19) (ok 40 (by simp))

theorem stream (pos : Position cs cur j len) (ok : SkipReturn.Layout sp cur) :
    Stream d (saved cs sp r) cur j len := by
  have all (k : PAddr) (mem : k ∈ [40,48,56,64,72]) : SkipReturn.Clear sp cur (sp+k) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact ok.s3
    · exact ok.s2
    · exact ok.s1
    · exact ok.s0
    · exact ok.ra
  constructor
  · apply Slot.load
    apply stays pos.ptr
    intro k mem
    have sep := (all k mem).2.1
    simpa only [Cell.disjoint,Bool.or_comm] using sep
  · apply Slot.load
    apply stays pos.left
    intro k mem
    have sep := (all k mem).2.2
    simpa only [Cell.disjoint,Bool.or_comm] using sep

open private M0.Runtime.Reloc.Family.Queries.SkipReturn.putSelf from M0.Certificates.Family.Queries.SkipReturn.Memory

theorem savedAt {t : Model} {c : SkipReturn.Caller} (regs : SkipReturn.Restored t sp c)
    (frm : Frame d sp) (ord : Order sp) (ok : SkipReturn.Layout sp cur) :
    Saved (tagged (saved t.cells sp t.regs) sp) sp c := by
  dsimp only [tagged,saved]
  rw [regs.ra,regs.s0,regs.s1,regs.s2,regs.s3]
  obtain ⟨a,b,c,e⟩ := ord
  refine ⟨Slot.put ?_ _ ok.ra.1,Slot.put ?_ _ ok.s0.1,Slot.put ?_ _ ok.s1.1,
    Slot.put ?_ _ ok.s2.1,Slot.put ?_ _ ok.s3.1⟩
  · refine Slot.put (Slot.put (Slot.put (Slot.put
      (M0.Runtime.Reloc.Family.Queries.SkipReturn.putSelf frm.ra) _ ?_) _ ?_) _ ?_) _ ?_
    all_goals simp only [Cell.disjoint,Bool.or_eq_true,decide_eq_true_eq]; omega
  · refine Slot.put (Slot.put (Slot.put (M0.Runtime.Reloc.Family.Queries.SkipReturn.putSelf frm.s0) _ ?_) _ ?_) _ ?_
    all_goals simp only [Cell.disjoint,Bool.or_eq_true,decide_eq_true_eq]; omega
  · refine Slot.put (Slot.put (M0.Runtime.Reloc.Family.Queries.SkipReturn.putSelf frm.s1) _ ?_) _ ?_
    all_goals simp only [Cell.disjoint,Bool.or_eq_true,decide_eq_true_eq]; omega
  · refine Slot.put (M0.Runtime.Reloc.Family.Queries.SkipReturn.putSelf frm.s2) _ ?_
    all_goals simp only [Cell.disjoint,Bool.or_eq_true,decide_eq_true_eq]; omega
  exact M0.Runtime.Reloc.Family.Queries.SkipReturn.putSelf frm.s3

omit [Stack.Window] in
theorem Call.restored {t : Model} (call : Call s t (sp+80) cur caller) :
    SkipReturn.Restored t sp (SkipReturn.parent cur caller) :=
  ⟨call.ret,call.stack,call.saved.cursor,call.saved.arg,call.saved.child,call.saved.bound⟩

theorem savedParent {t : Model} (call : Call s t (sp+80) cur caller)
    (frm : Frame d sp) (ord : Order sp) (ok : SkipReturn.Layout sp cur) :
    Saved (tagged (saved t.cells sp t.regs) sp) sp (SkipReturn.parent cur caller) :=
  savedAt call.restored frm ord ok

end M0.Runtime.Reloc.Family.Queries.SkipEnter
