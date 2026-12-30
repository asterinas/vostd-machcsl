import M0.Code.Project
import M0.Runtime.Kspace.Pool.Release.Spec
import M0.Runtime.Metadata.Borrow.Segment.Release

/-! The guard is still active. The SB release uses the address in the
guard and the branch bypasses CSR restoration. The state records both
the snapshot store and the full word observed by a later AMO. -/
namespace M0.Runtime.Kspace.Pool.Release
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata.Borrow
open PadIntegral (load literal branch)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

private def stored (m : Memory) (base total : PAddr) := put (physical base) 8 total m
private def result (m : Memory) (base total : PAddr) := put (lockPA base) 1 0 (stored m base total)
private def regs (r : RegMap) (base total : PAddr) :=
  let q := (r.set 10 0).set 11 2
  ((q.set 11 (base+8)).set 12 total).set 10 0

variable {s t : State} {base total : PAddr}

private theorem publishRun (h : Ready s base total) :
    Early.run entry s (test ++ publish) imageBank =
      some (releasePC,⟨regs s.regs base total,stored s.mem base total⟩) := by
  apply Instruction.link (ops := (rv_ops% test) ++ (rv_ops% publish)) (by kernel_rfl)
  simp only [List.cons_append,List.nil_append]
  erw [load (op := .lbu) (x := 0) h.tag,literal 2,
    branch (dest := publishPC) true (by decide +kernel) (by rfl) (by kernel_rfl),
    Segment.deref h.guard,load (op := .ld) (x := total) h.count,PadIntegral.core 10 0,
    Segment.store (op := .sd) h.layout.size h.size total (by
      change s.regs.get 22 + 0#64 = base
      rw [BitVec.add_zero,h.global])]
  rfl

private theorem releaseRun (h : Ready s base total) (full : Whole (lockPA base) 4 s.mem) :
    Early.run releasePC ⟨regs s.regs base total,stored s.mem base total⟩ (unlock ++ check)
      imageBank = some (exitPC,⟨regs s.regs base total,result s.mem base total⟩) ∧
    Word (result s.mem base total) (lockPA base) 4 0 := by
  obtain ⟨byte,done⟩ := Allocation.release (full.put (physical base) 8 total)
    (other h.locked h.layout.sizeLock total)
  refine ⟨?_,done⟩
  apply Instruction.link (ops := Segment.releaseOps releasePC 11 0 ++ (rv_ops% check)) (by kernel_rfl)
  apply (Segment.unlockAt (r := regs s.regs base total) (va := base+8) (base := 11)
    (off := 0) releasePC h.layout.byte byte (BitVec.add_zero _) (rv_ops% check)).trans
  erw [branch (dest := exitPC) true (by decide +kernel) (by rfl) (by kernel_rfl)]
  rfl

theorem run (h : Ready s base total) (full : Whole (lockPA base) 4 s.mem) :
    ∃ t, Early.run entry s sites imageBank = some (exitPC,t) ∧ Post s t base total := by
  obtain ⟨released,zero⟩ := releaseRun h full
  have size := Writes.store s.mem (physical base) 8 total
  have clear := Writes.store (stored s.mem base total) (lockPA base) 1 0
  have apartSize : apart (lockPA base) 1 (physical base) 8 := by
    have sep := h.layout.sizeLock
    unfold apart at sep ⊢
    omega
  refine ⟨_,run_chain (publishRun h) released,?_,clear.keep (same h.size total) apartSize,
    zero,clear.keep (size.keep h.count.2 h.layout.sizeCount) h.layout.lockCount,_,size,clear⟩
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  simp only [regs,RegMap.get,RegMap.set,ite_eq_right hk.1,ite_eq_right hk.2.1,ite_eq_right hk.2.2]

theorem Post.keep {a n v} (h : Post s t base total) (word : Word s.mem a n v)
    (size : apart (physical base) 8 a n := by decide +kernel)
    (lock : apart (lockPA base) 1 a n := by decide +kernel) : Word t.mem a n v := by
  obtain ⟨_,published,unlocked⟩ := h.writes
  exact unlocked.keep (published.keep word size) lock

end M0.Runtime.Kspace.Pool.Release
