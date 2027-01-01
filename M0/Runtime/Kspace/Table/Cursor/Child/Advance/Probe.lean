import M0.Runtime.Kspace.Table.Cursor.Child.Advance.Read

/-! Re-enter Cursor::new with a guard. The requested order or a
crossing of 2 MiB slots finishes the walk. On a single empty slot the
same guard is used to allocate the final table. -/
namespace M0.Runtime.Kspace.Table.Cursor.Child.Advance
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Iris Iris.BI Iris.ProofMode

set_option maxHeartbeats 2700000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u v w y z c : State} {a child word old limit source lo hi : PAddr}
    {d i : Nat} {l : BitVec 8} {rank : PAddr}

variable {order : PAddr}

def stopping (s : State) (rank lo hi : PAddr) (test : Bool) :=
  let t := s.set 11 rank
  ((if test then indexed t lo hi else t).set 10 1).set 10 0

theorem stopped (s : State) (rank lo hi : PAddr) (test : Bool) :
    Checked s (stopping s rank lo hi test) lo false := by
  refine ⟨?_,by cases test <;> rfl,by simp⟩
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  obtain ⟨i,j,l,m,n,_,_⟩ := hk
  cases test <;> simp only [stopping,indexed,Bool.false_eq_true,ite_false,ite_true,
    State.set,RegMap.get,RegMap.set,ite_eq_right i,ite_eq_right j,ite_eq_right l,
    ite_eq_right m,ite_eq_right n]

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem stop (node : Lock.HeldAt b s.mem a l) (h : Check s a rank order lo hi)
    (test : Bool)
    (head : Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Find.entry
      (s.own cpu) (code Find.test ++ code compare) Find.rootPC
      ((if test then indexed (s.set 11 rank) lo hi else s.set 11 rank).own cpu)) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Find.entry
      (s.own cpu) checkRows Lock.savePC ((stopping s rank lo hi test).own cpu) := by
  let t := if test then indexed (s.set 11 rank) lo hi else s.set 11 rank
  have access := Tree.access cpu hc b rsw
  have tag : t.regs.get 10 = 1 := by cases test <;> exact h.tag
  have desc : (t.set 10 1).regs.get 22 = Slot.va a 0 := by cases test <;> exact h.descriptor
  have byte : Word (t.set 10 1).mem (Slot.pa b a 0 + 2) 1 0 := by cases test <;> exact node.alive
  have jump := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (heldRun tag)
  have load := AllocEntry.loadField (rsw := rsw) (s := t.set 10 1) 2 cpu hc p cov ram
    node.frame Lock.deletedPC Lock.deleted 22 10 desc byte
  have done := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (branchRun (t.set 10 1))
  exact Replay.Program.embedTransition ((head.append jump).append (load.append done))
    (fun _ hit => List.mem_append_left _ hit)

omit p cov in
theorem inspect (h : Check s a 2 1 lo hi)
    (eq : slotAt 21 lo = slotAt 21 (hi + (-1))) (mapped : Memset.Region b.ram a 4096) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Find.entry
      iprop(s.own cpu ∗ block a 4096 (fun _ => 0)) checkRows savePC
      iprop((again s a lo hi).own cpu ∗ block a 4096 (fun _ => 0)) := by
  have access := Tree.access cpu hc b rsw
  have first := testRun h
  rw [ite_eq_left (And.intro rfl rfl)] at first
  have second := compareRun (s := s.set 11 2) (lo := lo) (hi := hi) h.rankReg h.start h.last
  rw [ite_eq_left eq] at second
  let q := indexed (s.set 11 2) lo hi
  have locate := locateRun (s := q) (a := a) h.page h.base rfl (slotAtLt 21 lo)
  let z := atSlot q a (slotAt 21 lo)
  have head := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (Early.run_chain first second)
  have addr := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ locate
  have read := Enter.lendPath cpu hc access ram (absentRun (s := z) mapped (slotAtLt 21 lo) rfl h.rankReg)
  have last := Early.run_pathWith image cpu cfg hc access _ _ _ _ _
    (blankRun (s := absent z) h.tag rfl)
  rw [show code (Find.test ++ compare) = code Find.test ++ code compare by simp only [code,List.map_append]] at head
  apply Replay.Program.embedTransition ((head.frame _).append
    (((addr.frame _).append read).append (last.frame _)))
  intro row hit
  rcases List.mem_append.mp hit with hit|hit
  · apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_append_left
    exact hit
  exact List.mem_append_right _ hit

theorem probe (node : Lock.HeldAt b s.mem a l) (h : Check s a rank order lo hi)
    (mapped : Memset.Region b.ram a 4096) :
    ∃ z, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Find.entry
      iprop(s.own cpu ∗ block a 4096 (fun _ => 0)) checkRows (target (descend rank order lo hi))
      iprop(z.own cpu ∗ block a 4096 (fun _ => 0)) ∧
      Checked s z lo (descend rank order lo hi) := by
  have access := Tree.access cpu hc b rsw
  have first := testRun h
  by_cases cmp : rank = 2 ∧ order = 1
  · obtain ⟨rfl,rfl⟩ := cmp
    rw [ite_eq_left (And.intro rfl rfl)] at first
    by_cases eq : slotAt 21 lo = slotAt 21 (hi + (-1))
    · rw [show descend 2 1 lo hi = true from decide_eq_true ⟨rfl,rfl,eq⟩]
      exact ⟨_,inspect cpu hc image ram h eq mapped,againChecked s a lo hi⟩
    rw [show descend 2 1 lo hi = false from decide_eq_false (fun bad => eq bad.2.2)]
    have second := compareRun (s := s.set 11 2) (lo := lo) (hi := hi) h.rankReg h.start h.last
    rw [ite_eq_right eq] at second
    have head := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (Early.run_chain first second)
    rw [show code (Find.test ++ compare) = code Find.test ++ code compare by simp only [code,List.map_append]] at head
    have done := stop (rsw := rsw) cpu hc image p cov ram node h true head
    exact ⟨_,done.frame _,stopped s 2 lo hi true⟩
  rw [ite_eq_right cmp] at first
  rw [show descend rank order lo hi = false from decide_eq_false
    (fun bad => cmp ⟨bad.1,bad.2.1⟩)]
  have head := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ first
  have done := stop (rsw := rsw) cpu hc image p cov ram node h false
    (Replay.Program.embedTransition head fun _ hit => List.mem_append_left _ hit)
  exact ⟨_,done.frame _,stopped s rank lo hi false⟩

end M0.Runtime.Kspace.Table.Cursor.Child.Advance
