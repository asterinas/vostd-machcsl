import M0.Runtime.Kspace.Table.AllocEntry.Return
import M0.Runtime.Kspace.Table.AllocEntry.Proof

/-! On the leaf level no PTE test is executed. At other levels a set
valid bit bypasses allocation even when the PTE has arbitrary payload.
Both paths leave the entry unchanged and return None. -/
namespace M0.Runtime.Kspace.Table.AllocEntry
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 1700000

variable {b : BootConfig} {s : State} {root value : PAddr} {idx d : Nat} {l : BitVec 8}

def skipTest (l : BitVec 8) := if l = 1 then check else check ++ present
def skipRows (l : BitVec 8) := prefixRows ++ code (skipTest l) ++ leaveRows

theorem skipRun (h : Ready b s root d idx value l) (stop : l = 1 ∨ value &&& 1 ≠ 0) :
    ∃ t, Early.run checkPC ((loaded s d root).set 21 (l.setWidth 64)) (skipTest l)
      imageBank = some (leavePC,t) ∧ Restorable s.regs t d ∧
      t.regs.get 9 = 0 ∧ t.mem = install s.mem (spills d s.regs) := by
  have test := checkRun (loaded s d root) l
  by_cases leaf : l = 1
  · rw [skipTest,ite_eq_left leaf]
    rw [decide_eq_true leaf] at test
    refine ⟨checked s d root l,test,⟨h.input.stack,rfl,h.room.saved h.space,?_⟩,rfl,rfl⟩
    intro k hk
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [skipTest,ite_eq_right leaf]
  rw [decide_eq_false leaf] at test
  have second := presentRun h.indirect
  rw [ite_eq_right (stop.resolve_left leaf)] at second
  refine ⟨_,run_chain test second,⟨h.input.stack,rfl,h.room.saved h.space,?_⟩,rfl,rfl⟩
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl <;> rfl

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)

include hc bank p cov ram

theorem skip (h : Ready b s root d idx value l) (stop : l = 1 ∨ value &&& 1 ≠ 0) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg entry (s.own cpu)
      (skipRows l) (jumpPc (s.regs.get 1)) (t.own cpu) ∧ Unchanged s t d := by
  obtain ⟨u,branch,can,zero,mem⟩ := skipRun h stop
  have head := prefixPath (rsw := rsw) cpu hc bank p cov ram h.indirect
  have test := Early.run_pathWith bank cpu cfg hc (Tree.access cpu hc b rsw) _ _ _ _ _ branch
  have pop := Early.run_pathWith bank cpu cfg hc (Tree.access cpu hc b rsw) _ _ _ _ _ (leaveRun can)
  refine ⟨_,(head.append test).append pop,zero,restored can,?_⟩
  change Writes s.mem u.mem (spill d) 72
  rw [mem]
  exact h.room.writes s

end M0.Runtime.Kspace.Table.AllocEntry
