import M0.Runtime.Metadata.Callee.Restore
import M0.Runtime.FrameAllocator.Split.Proof

/-! The slot stores preserve the saved registers, the unspecified
stack contents outside the two slots, the allocator and rodata. -/
namespace M0.Runtime.FrameAllocator.Split
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 1500000

variable {img : Image} {s t u : State} {lo bytes : PAddr}

theorem ready (add : Add.Post s t lo bytes) (range : Buddy.Range lo bytes)
    (ok : Buddy.ImageOK img) (ro : ReadOnly img t.mem) : Ready t lo bytes :=
  ⟨range,add.spAt,add.gp,add.size,add.base,add.arg,add.disabled,add.space,ok.multiplier.word ro⟩

theorem Post.ro (h : Post s t lo bytes) (old : ReadOnly img s.mem) : ReadOnly img t.mem := by
  intro a k hit
  have span : initRoPA.toNat ≤ a.toNat ∧ a.toNat+k ≤ initRoPA.toNat + initRoSize :=
    View.inside_iff.mpr hit
  exact h.writes.keep (old hit) (.inl (Nat.le_trans (by decide +kernel) span.1))

theorem Post.pool (h : Post s t lo bytes) (old : Buddy.Clear s.mem) : Buddy.Clear t.mem := by
  apply Buddy.Clear.move old
  intro a k here prev
  exact h.writes.keep prev (.inl (Nat.le_trans (by decide +kernel) here.2.1))

theorem Post.saved (h : Post t u lo bytes) (add : Add.Post s t lo bytes) :
    Callee.Saved Add.sp s.regs u.mem := by
  exact add.saved.keep h.writes

theorem valid [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (h : Ready s lo bytes) :
    (contract cpu s lo bytes).Valid phys K cpu cfg :=
  Segment.valid cpu hc bank access ⟨_,run h,postOf h⟩

end M0.Runtime.FrameAllocator.Split
