import M0.Runtime.Kspace.Table.Boot.Linear.Fill.Result

/-! The first map and the destructor see the same descriptor interval.
The partial-GiB path restores s1 and s2 after entering the smaller map.
The two nested loops preserve them through the final selector test. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open DirectMap

set_option maxRecDepth 65536

variable {b : BootConfig} {s t u z : State} {a word : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32}

theorem savedLength (h : savedBounds t = savedBounds s) :
    DirectMap.Next.length t.regs = DirectMap.Next.length s.regs :=
  congrArg (fun pair => pair.2 - pair.1) h

theorem Reached.length (h : Reached img b s t r a x word) (zero : b.limit.toNat % 2^30 = 0) :
    ∃ m, FirstMapping img b s m r a x word ∧
      DirectMap.Next.length t.regs = DirectMap.Next.length m.regs := by
  obtain ⟨_,⟨⟨m,first,saved⟩,_⟩,exit⟩ := h.trace
  rw [ite_eq_left zero] at exit
  exact ⟨m,first,exit ▸ savedLength saved⟩

theorem Continued.saved (h : Continued img b s u t r a x word) :
    ∃ m, FirstMapping img b s m r a x word ∧ savedBounds t = savedBounds m := by
  obtain ⟨_,move,post⟩ := h.trace
  obtain ⟨_,_,_,back,moved⟩ := move.trace
  obtain ⟨src,⟨⟨m,first,saved⟩,_⟩,_,_,tail,_⟩ := back.trace
  have kept := (insideFields (src := src) tail moved back.space).1
  exact ⟨m,first,(Loop.post_saved post).trans ((boundsRestored kept).trans saved)⟩

theorem Fill.Final.length (h : Fill.Final img b s t r a x word)
    (rest : b.limit.toNat % 2^30 ≠ 0) :
    ∃ m, FirstMapping img b s m r a x word ∧
      DirectMap.Next.length t.regs = DirectMap.Next.length m.regs := by
  obtain ⟨_,adv,exit⟩ := h.trace
  rw [ite_eq_right rest] at exit
  obtain ⟨_,_,_,continued⟩ := adv.partialPage rest
  obtain ⟨m,first,saved⟩ := continued.saved
  exact ⟨m,first,savedLength (exit.2.trans saved)⟩

end M0.Runtime.Kspace.Table.Boot.Linear
