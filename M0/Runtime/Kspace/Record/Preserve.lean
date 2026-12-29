import M0.Runtime.Kspace.Record.Spec
import M0.Runtime.FrameAllocator.Release.Preserve
import M0.Runtime.FrameAllocator.Stack

/-! From the static log call through the verified formatter return.
The logger may write below the page-table frame and to the serial lock.
Neither write range can overlap the caller's thirteen saved words. -/
namespace M0.Runtime.Kspace.Record
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)

set_option maxRecDepth 32768
set_option maxHeartbeats 1000000

variable {img : Image} {s t v : State}

theorem Post.ro (h : Post s t) (old : ReadOnly img s.mem) : ReadOnly img t.mem := by
  intro a k hit
  have inside : initRoPA.toNat ≤ a.toNat ∧ a.toNat+k ≤ initRoPA.toNat + initRoSize :=
    View.inside_iff.mpr hit
  exact h.keep (old hit) (.inl (Nat.le_trans (by decide +kernel) inside.1))
    (.inl (Nat.le_trans (by decide +kernel) inside.1))

theorem Entered.ro (h : Entered s t) (old : ReadOnly img s.mem) : ReadOnly img t.mem := by
  obtain ⟨_,record,log⟩ := h
  exact log.ro (record.ro old)

theorem Entered.framed (h : Entered s t) (old : Framed s.mem) : Framed t.mem := by
  obtain ⟨_,record,log⟩ := h
  exact old.keep (record.shape.trans log.footprint.toShape)

structure Done (s v : State) : Prop where
  trace : ∃ r, Post s r ∧ Release.Done r v fmt len .kspace

namespace Done

variable (h : Done s v)
include h

theorem shape : Shape s.mem v.mem := by
  obtain ⟨_,record,log⟩ := h.trace
  exact record.shape.trans log.footprint.toShape

theorem keep {a k x} (old : Word s.mem a k x)
    (stack : apart initStackPA (Release.depthAt .kspace) a k := by decide +kernel)
    (save : apart Caller.first 104 a k := by decide +kernel)
    (rest : apart (physical ptr) 69 a k := by decide +kernel)
    (port : apart Rust.serialPA 4 a k := by decide +kernel) : Word v.mem a k x := by
  obtain ⟨_,record,log⟩ := h.trace
  exact log.keep (record.keep old save rest) stack port

theorem ro (old : ReadOnly img s.mem) : ReadOnly img v.mem := by
  obtain ⟨_,record,log⟩ := h.trace
  exact log.footprint.ro (record.ro old)

theorem framed (old : Framed s.mem) : Framed v.mem := old.keep h.shape

theorem space : Walk.StackSpace v.mem := by
  obtain ⟨_,_,log⟩ := h.trace
  exact log.space

theorem serial : Word v.mem Rust.serialPA 4 2 := by
  obtain ⟨_,_,⟨_,_,_,_,out⟩⟩ := h.trace
  exact out.serial

theorem saved : Take.Saved (s.regs.set 1 returnPC) v.mem := by
  obtain ⟨_,record,log⟩ := h.trace
  intro x hit
  obtain ⟨lo,hi⟩ := Caller.savedRange hit
  exact log.keep (record.saved _ hit) (.inl (Nat.le_trans (by decide +kernel) lo))
    (.inr (Nat.le_trans hi (by decide +kernel)))

theorem sp : v.regs.get 2 = stack := by
  obtain ⟨_,_,log⟩ := h.trace
  exact log.stack

theorem ra : v.regs.get 1 = exitPC := by
  obtain ⟨_,_,⟨_,_,_,_,out⟩⟩ := h.trace
  exact out.ra

theorem gp : v.regs.get 3 = s.regs.get 3 := by
  obtain ⟨_,record,log⟩ := h.trace
  exact log.gp.trans (record.keeps _ (by decide))

theorem lo : v.regs.get 9 = s.regs.get 8 := by
  obtain ⟨_,record,log⟩ := h.trace
  exact (log.savedRegs record.ra _ (by decide)).trans record.lo

theorem hi : v.regs.get 18 = s.regs.get 9 := by
  obtain ⟨_,record,log⟩ := h.trace
  exact (log.savedRegs record.ra _ (by decide)).trans record.hi

end Done

def resumeContract [Board] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] (cpu : CPU) (s u : State) : Binary.Contract GF :=
  Segment.contract cpu Format.Console.Unlock.entry exitPC Format.Console.Unlock.sites u (Done s)

end M0.Runtime.Kspace.Record
