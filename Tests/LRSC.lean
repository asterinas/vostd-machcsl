import MachCSL.Reference
import MachCSL.LRSC

namespace Tests.LRSC
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
open MachCSL MachCSL.ArchSem LeanRV64D LeanRV64D.Functions

private abbrev a : CPU := ⟨0, by decide⟩
private abbrev b : CPU := ⟨1, by decide⟩
private abbrev p : PAddr := 0x80000100#64
private abbrev lr : AK := .AK_Read (.Read_RISCV_reserved, .LoadReserved (false, false, .Data))
private abbrev sc : AK := .AK_Write (.Write_RISCV_conditional, .StoreConditional (false, false, .Data))

private theorem ram : ramBytes p 8 := by
  have h : ∀ j : Fin 8, inRam (p + BitVec.ofNat 64 j.val) 1 := by decide +kernel
  exact fun j hj => h ⟨j, hj⟩

/-- Two harts reserve the same bytes. The first SC succeeds, the second
fails without writing, and the winner cannot use the same reservation twice. -/
theorem competing_harts (σ : MState) (free : ∀ c, σ.resv c = none)
    (old : σ.mem.topBytes p 8 42#64) :
    let s := σ.afterExcl a p 8 42#64 false true
    let t := s.afterExcl b p 8 42#64 false true
    let u := (t.store a p 8 42#64 true).clearLR a
    evStep a (.memRead (request lr p 8)) σ (.ok (42#64, 0)) s ∧
    evStep b (.memRead (request lr p 8)) s (.ok (42#64, 0)) t ∧
    t.lr a = some p ∧ t.lr b = some p ∧ ¬ anyReserve t.resv p 8 ∧
    evStep a (.memWrite (request sc p 8) 42#64 0) t (.ok ()) u ∧
    evStep b (.memWrite (request sc p 8) 43#64 0) u (.error ()) (u.clearLR b) ∧
    evStep a (.memWrite (request sc p 8) 43#64 0) u (.error ()) (u.clearLR a) := by
  intro s t u
  have hs (c) : s.resv c = none := by simp [s, updCpu, exclSnapshot, free]
  have ht (c) : t.resv c = none := by simp [t, updCpu, exclSnapshot, hs]
  have hu (c) : u.resv c = none := by simp [u, updCpu, ht]
  refine ⟨⟨rfl, .inr (.inr (.inr ⟨ram, rfl, ?_, 42#64, old, rfl, rfl⟩))⟩,
          ⟨rfl, .inr (.inr (.inr ⟨ram, rfl, ?_, 42#64, old, rfl, rfl⟩))⟩,
          rfl, rfl, ?_, ?_, ?_, ?_⟩
  · simp [othersReserve, free]
  · simp [othersReserve, hs]
  · simp [anyReserve, ht]
  · exact (evStep_sc_iff (kind := sc) rfl rfl).mpr
      (scStep_ok_iff.mpr ⟨ram, by simp [othersReserve, ht], rfl, rfl⟩)
  · exact (evStep_sc_iff (kind := sc) rfl rfl).mpr
      (scStep_error_iff.mpr ⟨ram, by simp [othersReserve, hu], rfl, rfl⟩)
  · exact (evStep_sc_iff (kind := sc) rfl rfl).mpr
      (scStep_error_iff.mpr ⟨ram, by simp [othersReserve, hu], rfl, rfl⟩)

/-- Neither a missing LR nor an LR in the adjacent granule can authorize
a write. Even the mismatched SC consumes its reservation. -/
theorem rejected_sc (σ : MState) (free : ∀ c, σ.resv c = none) (empty : σ.lr a = none) :
    let t := σ.afterExcl a (p+8) 8 0#64 false true
    evStep a (.memWrite (request sc p 8) 9#64 0) σ (.error ()) (σ.clearLR a) ∧
    evStep a (.memWrite (request sc p 8) 9#64 0) t (.error ()) (t.clearLR a) ∧
    (t.clearLR a).lr a = none ∧ (t.clearLR a).mem = σ.mem := by
  intro t
  have ht (c) : t.resv c = none := by simp [t, updCpu, exclSnapshot, free]
  refine ⟨(evStep_sc_iff (kind := sc) rfl rfl).mpr (scStep_error_iff.mpr
           ⟨ram, by simp [othersReserve, free], ?_, rfl⟩),
          (evStep_sc_iff (kind := sc) rfl rfl).mpr (scStep_error_iff.mpr
           ⟨ram, by simp [othersReserve, ht], rfl, rfl⟩), rfl, rfl⟩
  rw [empty]
  rfl

/-- Cross-boundary DMA, a same-granule word, PTE publication and a disjoint
write. A replacement LR makes the old address fail even with no interference. -/
theorem reservation_granule (σ : MState) :
    let s := σ.afterExcl a (p+4) 4 0#32 false true
    let t := s.afterExcl a (p+8) 8 0#64 false true
    lrMatches (s.lr a) p 4 = true ∧ lrMatches (s.lr a) p 8 = true ∧
    lrMatches (s.lr a) (p+4) 8 = false ∧
    (s.store a p 4 0#32 false).lr a = some p ∧
    (s.store b p 4 0#32 false).lr a = none ∧
    (s.storeDma (p-1) 2 0#16).lr a = none ∧
    (s.publishPte b p 8 0#64).lr a = none ∧
    (s.store b (p+8) 8 0#64 false).lr a = some p ∧
    (s.storeDma (p-8) 8 0#64).lr a = some p ∧
    lrMatches (t.lr a) p 8 = false ∧
    evStep a (.regRead .reservation_valid (some ())) s true s ∧
    evStep a (.regRead .reservation_valid (some ())) (s.store b p 8 0#64 false)
      false (s.store b p 8 0#64 false) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- An AMO snapshot still blocks a competing writer. Its read does not
replace the outstanding LR. Only the AMO write releases the snapshot. -/
theorem amo_snapshot (σ : MState) :
    let s := σ.afterExcl a (p+8) 8 1#64 false true
    let t := s.afterExcl a p 8 42#64 true false
    t.lr a = some (p+8) ∧ othersReserve t.resv b p 8 ∧
    (t.store a p 8 0#64 true).resv a = none ∧ (t.store a p 8 0#64 true).lr a = some (p+8) := by
  intro s t
  refine ⟨rfl, ⟨a, by decide, _, rfl, ?_⟩, rfl, rfl⟩
  refine ⟨0, by decide, ?_⟩
  rw [snapOf_get? p 8 42#64 (by decide) 0 (by decide)]
  rfl

/-- The generated waiting step samples the live bit. With no interrupts,
only a WRS wait can wake on reservation loss. -/
private def wakes (wr : WaitReason) (valid : Bool) : Option Bool :=
  match run_hart_waiting 0 wr default false with
  | .impure (.inl (.ok (.regRead .reservation_valid (some ())))) k =>
    match bootRun (k valid) ((bootLand a).set .mie 0#64) with
    | some (.Step_Execute (.Retire_Success (), _), _) => some true
    | some (.Step_Waiting _, _) => some false
    | _ => none
  | _ => none

theorem wait_for_reservation :
    wakes .WAIT_WRS_NTO true = some false ∧ wakes .WAIT_WRS_NTO false = some true ∧
    wakes .WAIT_WRS_STO true = some false ∧ wakes .WAIT_WRS_STO false = some true ∧
    wakes .WAIT_WFI true = some false ∧ wakes .WAIT_WFI false = some false := by
  decide +kernel

/-- Execute the generated instructions and require exactly one physical LR
or SC event at p. Supply the memory reply and inspect the retired rd. -/
private def runAtomic : Nat → SailM ExecutionResult → RegFile → Option Bool → Bool → Option (BitVec 64)
  | 0, _, _, _, _ => none
  | n+1, m, f, reply, seen =>
    match m with
    | .pure (.Retire_Success ()) => if seen then some (f .x3) else none
    | .impure (.inl (.ok (.regRead r none))) k => runAtomic n (k (f r)) f reply seen
    | .impure (.inl (.ok (.regWrite r none v))) k => runAtomic n (k ()) (f.set r v) reply seen
    | .impure (.inl (.ok (.memWriteAnnounce _))) k => runAtomic n (k ()) f reply seen
    | .impure (.inl (.ok (.memRead q))) k =>
      if !seen && reply.isNone && akLR q.accessKind && q.address == p && q.size == 8 then
        runAtomic n (k (.ok (BitVec.ofNat _ 42, 0))) f reply true
      else none
    | .impure (.inl (.ok (.memWrite q _ _))) k =>
      if !seen && reply.isSome && akSC q.accessKind && q.address == p && q.size == 8 then
        runAtomic n (k (if reply == some true then .ok () else .error ())) f reply true
      else none
    | .impure (.inl (.ok (.printMessage _))) k => runAtomic n (k ()) f reply seen
    | _ => none

private def regs := ((bootLand a).set .x1 p).set .x3 9#64

theorem lr_result :
    runAtomic 256 (execute_LOADRES false false (.Regidx 1#5) 8 (.Regidx 3#5)) regs none false =
      some 42#64 := by decide +kernel

private def trySC (ok : Bool) :=
  runAtomic 256 (execute_STORECON false false (.Regidx 2#5) (.Regidx 1#5) 8 (.Regidx 3#5))
    regs (some ok) false

theorem sc_results : trySC true = some 0#64 ∧ trySC false = some 1#64 := by decide +kernel

#print axioms MachCSL.scStep_excludes_peer
#print axioms MachCSL.scStep_consumes
#print axioms MachCSL.scStep_no_second_success
#print axioms competing_harts
#print axioms sc_results

end Tests.LRSC
