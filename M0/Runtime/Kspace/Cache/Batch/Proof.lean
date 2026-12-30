import M0.Runtime.Kspace.Cache.Batch.Slots
import M0.Runtime.Kspace.Cache.Batch.Write
import M0.Runtime.Kspace.Cache.Borrow

/-! The ANDI consumes the low bit of the returned tag. On the
zero branch execution reaches the epilogue directly. Otherwise
the accounting path still has the physical address in a1. -/
namespace M0.Runtime.Kspace.Cache.Batch
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Report (Word)
open PadIntegral (Read core load branch)

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

variable {s : State} {base a : PAddr} {hit : Bool}

private def dropRegs (r : RegMap) := ((r.set 12 (-1)).set 12 0).set 12 1

private theorem testRun (h : Ready s base a hit) :
    Early.run entry s test imageBank = some ((if hit then fillPC else missPC),s) := by
  have step (r : RegMap) (m : Memory) :
      let p := r.set 10 (if hit then 1 else 0)
      Early.run entry ⟨p,m⟩ test imageBank = some ((if hit then fillPC else missPC),⟨p,m⟩) := by
    intro p
    apply Instruction.link (ops := rv_ops% test) (by kernel_rfl)
    cases hit <;> dsimp only [p] <;> first
      | (erw [core 10 0,branch (dest := missPC) true (by decide +kernel) (by kernel_rfl) (by kernel_rfl)]
         simp only [RegMap.set_set_same]
         rfl)
      | (erw [core 10 1,branch (dest := missPC) false (by decide +kernel) (by kernel_rfl) (by kernel_rfl)]
         simp only [RegMap.set_set_same]
         rfl)
  have done := step s.regs s.mem
  rw [set_known _ _ _ h.tag] at done
  exact done

private theorem successRun (h : Ready s base a true) :
    Early.run hitPC ⟨filled s.regs a,install s.mem (cells base a)⟩ success imageBank =
      some (chargePC,⟨dropRegs ((filled s.regs a).set 10 1),memory s base a true⟩) := by
  have old : Read imageBank (install s.mem (cells base a)) base 8 (-1) :=
    ⟨h.layout.borrow,h.borrowAfter⟩
  have reg : (filled s.regs a).get 18 = base := (filled_keep _ _ 18 (by decide)).trans h.ptr
  rw [memory,released,ite_eq_left (rfl : true = true),install_append]
  exact Cache.Borrow.release reg old

private theorem failureRun (h : Ready s base a false) :
    Early.run missPC s failure imageBank = some (checkPC,⟨dropRegs s.regs,memory s base a false⟩) := by
  have old : Read imageBank s.mem base 8 (-1) := ⟨h.layout.borrow,h.borrow⟩
  have step :
      let r := s.regs.set 10 0
      Early.run missPC ⟨r,s.mem⟩ failure imageBank =
        some (checkPC,⟨dropRegs r,memory s base a false⟩) := by
    intro r
    apply Instruction.link (ops := rv_ops% failure) (by kernel_rfl)
    erw [load (op := .ld) old (by change s.regs.get 18 + 0#64 = base; rw [BitVec.add_zero,h.ptr]),
      core 12 0,Segment.store (op := .sd) old.1 ⟨_,old.2⟩ 0 (by
        change s.regs.get 18 + 0#64 = base; rw [BitVec.add_zero,h.ptr]),core 12 1]
    rfl
  rw [set_known _ _ _ (show s.regs.get 10 = 0 from h.tag)] at step
  exact step

theorem run (h : Ready s base a hit) :
    ∃ t, Route sites entry s (exitPC hit) t ∧ Post s t base a hit := by
  have start := Route.exactRun (testRun h)
  cases hit with
  | true =>
    have path := start.append (Route.exactRun (run_chain (fillRun h h.stores) (successRun h)))
    refine ⟨_,path.left failure,rfl,h.payload,?_,h.all (base,0) (by simp [released]),
      h.all (count base,7) (by simp [released,cells]),fun _ => h.pages,h.writes,by simp⟩
    intro k hk
    have hk' := hk
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk'
    exact Eq.trans (b := (filled s.regs a).get k) (by
      simp only [dropRegs,RegMap.get,RegMap.set,ite_eq_right hk'.1,ite_eq_right hk'.2.1])
      (filled_keep _ _ _ hk)
  | false =>
    have path := (start.left (write ++ success)).append (Route.exactRun (failureRun h))
    refine ⟨_,path,h.tag,h.payload,?_,same ⟨_,h.borrow⟩ 0,other h.empty h.layout.apartCount _,
      by simp,h.writes,fun _ => Writes.store ..⟩
    intro k hk
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
    simp only [dropRegs,RegMap.get,RegMap.set,ite_eq_right hk.2.1]

end M0.Runtime.Kspace.Cache.Batch
