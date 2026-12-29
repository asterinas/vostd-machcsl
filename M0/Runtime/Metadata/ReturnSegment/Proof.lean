import M0.Runtime.Metadata.ReturnSegment.Stores
import M0.Runtime.Metadata.Callee.Restore

/-! Both constructor exits use the same stack frame and return slot.
Restore the caller's registers using exactly the list saved by the
constructor's prologue. -/
namespace M0.Runtime.Metadata.ReturnSegment
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Borrow
open FrameMeta (metaSP)
open Scan (Interval)


set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

def restoreOps (k : SegmentKind) := Callee.restoreOps (popPCAt k)

theorem restoreDecoded (k : SegmentKind) : (popAt k).map Site.instruction = restoreOps k := by
  cases k <;> kernel_rfl

abbrev restored := Callee.restored

variable {k : SegmentKind} {dest ra : PAddr} {r q : RegMap} {onePage : Bool} {s : State} {x : Interval}

theorem popRun (h : ReadyAt k dest ra onePage r s x) (stored : Stored dest s.mem x) (sp : q.get 2 = Unused.sp) :
    Early.run (popPCAt k) ⟨q,memory dest s.mem x⟩ (popAt k) imageBank =
      some (ra,⟨restored r q,memory dest s.mem x⟩) := by
  have sep : Unused.callee.all (fun c => decide (apart (physical dest) 24
      (physical (Unused.sp + c.2.signExtend 64)) 8)) = true := by
    rcases h.dest with rfl | rfl <;> decide +kernel
  exact Callee.restore (restoreDecoded k) (Callee.Saved.keep (sp := Unused.sp) h.saved stored.writes sep) sp
    (by rw [h.ptr]; decide +kernel) (by rw [h.ret]; exact h.even)

private theorem sharedRun (h : ReadyAt k dest ra onePage r s x) (sp : q.get 2 = Unused.sp)
    (result : q.get 10 = dest) (lo : q.get 19 = x.lo) (hi : q.get 6 = x.hi)
    (gp : q.get 3 = s.regs.get 3) :
    ∃ t, Early.run (storesPCAt k) ⟨q,s.mem⟩ (sharedAt k) imageBank = some (ra,t) ∧
      PostAt dest r s t x := by
  obtain ⟨saved,fields⟩ := storeRun k h.dest h.space result lo hi
  refine ⟨_,Early.run_chain saved (popRun h fields sp),h.dest,?_,gp,fields.ok,fields.lo,fields.hi,
    fields.writes,fun slot => fields.writes.has (h.space slot)⟩
  exact Callee.restored_regs _ _

theorem runAt (h : ReadyAt k dest ra onePage r s x) :
    ∃ t, Early.run (entryAt k onePage) s (sitesAt k onePage) imageBank = some (ra,t) ∧
      PostAt dest r s t x := by
  cases onePage with
  | false => exact sharedRun h h.sp h.result h.lo h.hi rfl
  | true =>
    have copy : Early.run (movePCAt k) s (moveAt k) imageBank = some (storesPCAt k,⟨s.regs.set 6 x.hi,s.mem⟩) := by
      have decoded : (moveAt k).map Site.instruction =
          [⟨movePCAt k,storesPCAt k,.core (.simple (.add 6 0 12))⟩] := by cases k <;> kernel_rfl
      apply Instruction.link decoded
      erw [PadIntegral.move x.hi (by exact h.hi)]
      rfl
    obtain ⟨t,steps,done⟩ := sharedRun (q := s.regs.set 6 x.hi) h h.sp h.result h.lo rfl rfl
    exact ⟨t,Early.run_chain copy steps,done⟩

theorem run (h : Ready onePage r s x) :
    ∃ t, Early.run (entry onePage) s (sites onePage) imageBank = some (Scan.returnPC,t) ∧
      Post r s t x :=
  runAt h

end M0.Runtime.Metadata.ReturnSegment
