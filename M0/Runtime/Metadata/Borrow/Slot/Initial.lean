import M0.Runtime.Metadata.Borrow.Slot.Proof

/-! Recover the contents of any initialized descriptor. The vtable
slot still contains the input bytes of the allocated span, even if
the initialization loop has only reached a prefix. -/
namespace M0.Runtime.Metadata.Borrow.Slot
open MachCSL M0.Early FrameMeta Allocation
open Report (Word)

variable {b : BootConfig} {a : PAddr} {xs : Bytes} {origin s : State} {n : Nat}

theorem Frame.initial (h : Frame b a) (p : Plan b)
    (done : Descriptor.Through b origin xs s n) (prior : index b a < n)
    (j : Nat) (hj : j < 8) :
    Word s.mem (pa b a j) 8
      (if j = 6 then (Descriptor.spanFor b xs).read (pa b a j) 8 else Descriptor.value j) := by
  obtain ⟨t,entry,init⟩ := done.execution
  split
  · next eq =>
      subst j
      apply init.untouched _ (h.position p).2
      obtain ⟨rest,mem⟩ := entry.span p
      rw [mem]
      have covers : (Descriptor.spanFor b xs).covers (pa b a 6) 8 = true := by
        simp only [Span.covers,Descriptor.spanFor,Bool.and_eq_true,decide_eq_true_eq,h.pa_eq p 6 hj]
        have size := Descriptor.used b
        have bound := (h.position p).2
        omega
      exact (head_word covers).mpr rfl
  next ne => exact init.written _ prior j hj ne

theorem Fresh.initial (p : Plan b) (done : Descriptor.Done b origin xs s) : Fresh b s.mem := by
  intro a h
  have word := h.initial p done (h.position p).2
  refine ⟨word 5 (by decide),⟨_,word 6 (by decide)⟩,?_⟩
  intro j hj count table
  simpa only [ite_eq_right table,Descriptor.value,ite_eq_right count] using word j hj

end M0.Runtime.Metadata.Borrow.Slot
