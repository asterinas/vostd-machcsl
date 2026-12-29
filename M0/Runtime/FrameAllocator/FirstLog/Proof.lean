import M0.Runtime.FrameAllocator.FirstLog.Spec

namespace M0.Runtime.FrameAllocator.FirstLog
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow Pools Iris Iris.BI Iris.ProofMode

set_option maxHeartbeats 1800000
set_option maxRecDepth 65536

variable {b : BootConfig} {c : Cursors} {img : Image} {s t q u : State}

theorem ready (h : Context img s.mem) (iter : Submit.Post b c img s q)
    (record : Feed.Log.Post q u b.base KA.linked.physBase)
    (enter : WriteLog.Post u t b.base KA.linked.physBase) : Post b c img s t :=
  ⟨⟨q,u,iter,record,enter⟩,
    h.stack.keep ((iter.edit.toShape.trans record.shape).trans enter.footprint.toShape),
    enter.ro (iter.globals.log record).ro⟩

theorem Post.keep (h : Post b c img s t) {a k v} (old : Report.Word s.mem a k v)
    (stack : apart initStackPA initStackSize a k := by decide +kernel)
    (serial : apart Rust.serialPA 4 a k := by decide +kernel) : Report.Word t.mem a k v := by
  obtain ⟨_,_,iter,record,log⟩ := h.trace
  have part {p : PAddr} {len : Nat}
      (inside : initStackPA.toNat ≤ p.toNat ∧ p.toNat + len ≤ initStackPA.toNat + initStackSize := by decide +kernel) :
      apart p len a k := by unfold apart at *; omega
  exact log.footprint.keep (record.keep (iter.edit.framed old part part) part part part part) part serial

theorem Post.classified (h : Post b c img s t) (p : Plan b) (frames : Mark.Classified b c s.mem) :
    Mark.Classified b c t.mem := by
  obtain ⟨_,_,iter,record,log⟩ := h.trace
  have edit : Writes s.mem t.mem 0 Input.Tail.apPA.toNat := by
    refine ⟨(iter.edit.toShape.trans record.shape).trans log.footprint.toShape,?_⟩
    intro a k v old outside
    have zero : (0 : PAddr).toNat = 0 := rfl
    have s : initStackPA.toNat + initStackSize ≤ Input.Tail.apPA.toNat := by decide +kernel
    have l : Rust.serialPA.toNat + 4 ≤ Input.Tail.apPA.toNat := by decide +kernel
    refine h.keep old ?_ ?_ <;> unfold apart at * <;> omega
  exact frames.keep p edit (by decide +kernel)

end M0.Runtime.FrameAllocator.FirstLog
