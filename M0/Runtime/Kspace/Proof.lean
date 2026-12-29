import M0.Runtime.Kspace.Spec
import M0.Runtime.FrameAllocator.Lists.Transport

/-! The logging and dispatch instructions write only their own frames,
the serial lock and the cache borrow flag. The concrete lists, descriptors
and counters are intact at the pool entry. -/
namespace M0.Runtime.Kspace.Post
open MachCSL M0.Early M0.Mapped FrameAllocator Allocation Metadata Metadata.Borrow
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

variable {s t : State} {img : Image} {b : BootConfig} {model : Lists.Model}
    (h : Post img s t)
include h

theorem keep {a k x} (old : Word s.mem a k x)
    (stack : apart initStackPA (Release.depthAt .kspace) a k := by decide +kernel)
    (save : apart Caller.first 104 a k := by decide +kernel)
    (rest : apart (physical Record.ptr) 69 a k := by decide +kernel)
    (port : apart Rust.serialPA 4 a k := by decide +kernel)
    (cache : apart Cache.Enter.borrowPA 8 a k := by decide +kernel) : Word t.mem a k x := by
  obtain ⟨u,v,done,step,_,refill⟩ := h.trace
  refine refill.writes.keep ?_ cache
  apply step.writes.keep (done.keep old stack save rest port)
  unfold apart at stack ⊢
  have lo : initStackPA.toNat ≤ (physical Next.allocSP).toNat := by decide +kernel
  have hi : (physical Next.allocSP).toNat + 160 ≤ initStackPA.toNat + Release.depthAt .kspace :=
    by decide +kernel
  omega

theorem serial : Word t.mem Rust.serialPA 4 2 := by
  obtain ⟨_,_,done,step,_,refill⟩ := h.trace
  exact refill.writes.keep (step.writes.keep done.serial (by decide +kernel)) (by decide +kernel)

theorem ready : t.regs.get 2 = Next.allocSP ∧ t.regs.get 3 = KA.cpuLocal ∧
    t.regs.get 8 = 4096 ∧ t.regs.get 9 = 0 ∧ t.regs.get 18 = Next.cacheSlot := by
  obtain ⟨_,_,done,step,_,refill⟩ := h.trace
  have gp := done.gp.trans h.initial.gp
  exact ⟨refill.sp.trans step.sp,refill.gp.trans ((step.keeps 3 (by decide)).trans gp),refill.size,
    (refill.keeps 9 (by decide)).trans step.sie,refill.cache⟩

theorem service : Drain.Service img t.mem := by
  obtain ⟨_,_,done,step,_,refill⟩ := h.trace
  have live := h.initial.live
  obtain ⟨n,old⟩ := live.count
  have ro : ReadOnly img t.mem := by
    intro a k hit
    have lo : initRoPA.toNat ≤ a.toNat ∧ a.toNat + k ≤ initRoPA.toNat + initRoSize :=
      View.inside_iff.mpr hit
    exact refill.writes.keep (step.ro (done.ro live.ro) hit) (.inr (Nat.le_trans lo.2 (by decide +kernel)))
  exact ⟨(step.framed (done.framed live.stack)).keep refill.writes.toShape,ro,
    h.keep live.level,h.keep live.custom,h.keep live.current,h.serial,n,h.keep old⟩

theorem descriptor (p : Plan b) {a} (f : Slot.Frame b a) : Lists.Copy b s.mem t.mem a := by
  intro j x old small
  have lo := f.afterDataAt p j small
  refine h.keep old ?_ ?_ ?_ ?_ ?_ <;> exact .inl (Nat.le_trans (by decide +kernel) lo)

theorem stored (p : Plan b) (lists : Lists.Stored b s.mem model) : Lists.Stored b t.mem model := by
  refine lists.transport (h.keep lists.source) (h.keep lists.amount) ?_ (fun f => h.descriptor p f)
  intro k cap off x old ok
  have lo := (Lists.fieldBounds cap ok).1
  refine h.keep old ?_ ?_ ?_ ?_ ?_ <;> exact .inl (Nat.le_trans (by decide +kernel) lo)

end M0.Runtime.Kspace.Post
