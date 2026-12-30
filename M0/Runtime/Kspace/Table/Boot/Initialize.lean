import M0.Runtime.Kspace.Table.Lock.Field
import M0.Runtime.Kspace.Table.Boot.Client
import M0.Runtime.Kspace.Table.Clear.Link
import M0.Runtime.Kspace.Table.Guard.Link
import M0.Runtime.Kspace.Table.Lock.Link
import M0.Runtime.Kspace.Table.Enter.Link

/-! The lock is embedded in a four-byte field with two bytes of
padding. The constructor initializes only the low half. Ownership
allows us to compare the two reads without assuming the padding is zero. -/
namespace M0.Runtime.Kspace.Table.Boot
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {img : Image} {b : BootConfig} {s t u v w : State} {r : FreeRAM} {tree : Tree.Model}
    {a sp : PAddr} {x : BitVec 32}
open Iris.BI Iris.ProofMode

theorem arguments (h : Client b s a sp x) (out : Claim.Post b s t a (sp+8)) :
    Clear.Args t a sp := by
  refine ⟨(out.regs 2 (by decide)).trans h.stack,out.result.1,?_⟩
  have slot : Slot.va a 0 = Unused.cursor a := BitVec.add_zero _
  rw [slot, show sp + 16 = sp + 8 + 8 by rw [BitVec.add_assoc]; rfl]
  exact out.result.2

theorem retained (p : Plan b) (h : Client b s a sp x) (out : Claim.Post b s t a (sp+8)) :
    t.regs.get 3 = KA.cpuLocal ∧ Word t.mem preemptPA 4 x ∧ Walk.StackSpace t.mem := by
  obtain ⟨_,writes,stores⟩ := out.writes
  refine ⟨(out.regs 3 (by decide)).trans h.gp,
    stores.keep (writes.keep h.counter (.inr ?_)) h.distinct,fun hit =>
      stores.has (writes.has (h.space hit))⟩
  exact Nat.le_trans (by decide +kernel) (h.ready.frame.afterDataAt p 0 (by decide))

theorem unlocked [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (h : Client b s a sp x) (out : Claim.Post b s t a (sp+8)) :
    owns (GF := GF) t.mem ⊢
      ⌜∃ y : BitVec 32, Word t.mem (Claim.flag b a) 4 y ∧ y &&& 255 = 0⌝ := by
  have narrow := out.published.flags
  rw [Claim.last,Claim.metadata,h.metadata] at narrow
  exact Lock.unlocked narrow out.published.lock

end M0.Runtime.Kspace.Table.Boot
