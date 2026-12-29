import M0.Runtime.Kspace.Spec
import M0.Runtime.FrameAllocator.Lists.Transport

/-! The local search and its return write only stack frames and a second
borrow flag. The global lists, descriptors and counters remain intact. -/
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
    (cache : apart Cache.Enter.borrowPA 8 a k := by decide +kernel)
    (localPool : apart Pool.borrowPA 8 a k := by decide +kernel) : Word t.mem a k x := by
  obtain ⟨_,_,_,done,step,_,refill,pool⟩ := h.trace
  have sub {addr : PAddr} {n} (ok : initStackPA.toNat ≤ addr.toNat ∧
      addr.toNat + n ≤ initStackPA.toNat + Release.depthAt .kspace) : apart addr n a k := by
    unfold apart at stack ⊢
    omega
  exact pool.keep (refill.writes.keep (step.writes.keep (done.keep old stack save rest port)
    (sub (by decide +kernel))) cache) (sub (by decide +kernel)) localPool

theorem serial : Word t.mem Rust.serialPA 4 2 := by
  obtain ⟨_,_,_,done,step,_,refill,pool⟩ := h.trace
  exact pool.keep (refill.writes.keep (step.writes.keep done.serial (by decide +kernel))
    (by decide +kernel)) (by decide +kernel) (by decide +kernel)

theorem ready : t.regs.get 2 = Pool.stack ∧ t.regs.get 3 = KA.cpuLocal ∧
    t.regs.get 8 = 32768 ∧ t.regs.get 9 = 3 ∧ t.regs.get 10 = 0 ∧
    Word t.mem Cache.Enter.borrowPA 8 (-1) ∧ Word t.mem Cache.Enter.countPA 8 0 ∧
    Word t.mem Pool.borrowPA 8 (-1) := by
  obtain ⟨_,_,_,_,_,_,refill,pool⟩ := h.trace
  exact ⟨pool.sp,pool.gp,pool.bytes,pool.order,pool.miss,
    pool.keep refill.held (by decide +kernel) (by decide +kernel),
    pool.keep refill.empty (by decide +kernel) (by decide +kernel),pool.held⟩

theorem service : Drain.Service img t.mem := by
  obtain ⟨_,_,_,done,step,_,refill,pool⟩ := h.trace
  have live := h.initial.live
  obtain ⟨n,old⟩ := live.count
  have ro : ReadOnly img t.mem := by
    intro a k hit
    have lo : initRoPA.toNat ≤ a.toNat ∧ a.toNat + k ≤ initRoPA.toNat + initRoSize :=
      View.inside_iff.mpr hit
    exact pool.keep (refill.writes.keep (step.ro (done.ro live.ro) hit)
      (.inr (Nat.le_trans lo.2 (by decide +kernel))))
      (.inl (Nat.le_trans (by decide +kernel) lo.1)) (.inr (Nat.le_trans lo.2 (by decide +kernel)))
  exact ⟨(step.framed (done.framed live.stack)).keep (refill.writes.toShape.trans pool.shape),ro,
    h.keep live.level,h.keep live.custom,h.keep live.current,h.serial,n,h.keep old⟩

theorem descriptor (p : Plan b) {a} (f : Slot.Frame b a) : Lists.Copy b s.mem t.mem a := by
  intro j x old small
  have lo := f.afterDataAt p j small
  refine h.keep old ?_ ?_ ?_ ?_ ?_ ?_ <;> exact .inl (Nat.le_trans (by decide +kernel) lo)

theorem stored (p : Plan b) (lists : Lists.Stored b s.mem model) : Lists.Stored b t.mem model := by
  refine lists.transport (h.keep lists.source) (h.keep lists.amount) ?_ (fun f => h.descriptor p f)
  intro k cap off x old ok
  have lo := (Lists.fieldBounds cap ok).1
  refine h.keep old ?_ ?_ ?_ ?_ ?_ ?_ <;> exact .inl (Nat.le_trans (by decide +kernel) lo)

end M0.Runtime.Kspace.Post
