import M0.Runtime.Kspace.Table.DirectMap.Vacancy.Spec
import M0.Runtime.Kspace.Pool.Transfer.Caller.Large

/-! Borrow the page for one load. All three subsequent writes target
the caller's stack, even though the parent pointer refers into the cursor. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Vacancy
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow
open PadIntegral (branch core move)

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

variable {s : State} {a sp guard v : PAddr} {i : Nat} {bank : RamBank}

def slots (sp guard : PAddr) (i : Nat) (v : PAddr) : Stores :=
  [(sp,guard+8),(sp+8,v),(sp+16,Table.Enter.ord i)]

def savedEntry (s : State) (sp guard : PAddr) (i : Nat) (v : PAddr) : State :=
  let q := ((s.regs.set 12 v).set 13 (guard+8)).set 14 (v &&& 1)
  ⟨q,install s.mem (slots sp guard i v)⟩

def called (s : State) (sp guard : PAddr) (i : Nat) (v : PAddr) : State :=
  let t := savedEntry s sp guard i v
  let t := ((t.set 10 sp).set 11 (s.regs.get 18)).set 12 (s.regs.get 19)
  (t.set 1 (PcRel.upper callPC exitPC)).set 1 resumePC

theorem Ready.slots (h : Ready s a sp guard i) (v : PAddr) :
    CanStore s.mem (Vacancy.slots sp guard i v) := by
  intro x hx
  simp only [Vacancy.slots,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact ⟨h.layout.root.1,h.space h.layout.root.2⟩
  · exact ⟨h.layout.parent.1,h.space h.layout.parent.2⟩
  exact ⟨h.layout.pte.1,h.space h.layout.pte.2⟩

theorem fetchRun (h : Ready s a sp guard i) (region : Memset.Region bank a 4096) (f : Bytes) :
    Early.run entry (Memset.lend s a 4096 f) fetch bank =
      some (savePC,Memset.lend (s.set 12 (Table.Enter.selected f i)) a 4096 f) := by
  apply Instruction.link (ops := rv_ops% fetch) (by kernel_rfl)
  unfold Memset.lend
  erw [Segment.deref (Table.Enter.loaded region h.bound s.mem f) (by exact h.address)]
  rfl

theorem saveRun (h : Ready s a sp guard i) (v : PAddr) :
    Early.run savePC (s.set 12 v) save imageBank =
      some ((if v &&& 1 = 0 then vacantPC else occupiedPC),savedEntry s sp guard i v) := by
  have can := h.slots v
  unfold slots at can
  have cmp : bcond .BNE (v &&& 1) 0 = decide (v &&& 1 ≠ 0) := by
    apply Bool.eq_iff_iff.mpr
    rw [bcond,bne_iff_ne,decide_eq_true_eq]
  apply Instruction.link (ops := rv_ops% save) (by kernel_rfl)
  unfold State.set
  erw [Steps.addi (guard+8) (by exact congrArg (· + 8) h.handle),
    Pool.Transfer.Caller.andi (v &&& 1) (by rfl),
    Segment.save can (by change s.regs.get 2 + 0 = _; rw [h.stack]; exact BitVec.add_zero _),
    Segment.save can.tail (by exact congrArg (· + 8) h.stack),
    Segment.save can.tail.tail (by exact congrArg (· + 16) h.stack) (by exact h.index),
    branch (dest := occupiedPC) (decide (v &&& 1 ≠ 0)) (by decide +kernel) (by exact cmp)
      (by kernel_rfl)]
  simp only [decide_eq_true_eq,Ne,ite_not]
  rfl

theorem invokeRun (h : Ready s a sp guard i) (empty : v &&& 1 = 0) :
    Early.run savePC (s.set 12 v) (save ++ invoke) imageBank =
      some (exitPC,called s sp guard i v) := by
  have savePath := saveRun h v
  rw [ite_eq_left empty] at savePath
  apply run_chain savePath
  apply Instruction.link (ops := rv_ops% invoke) (by kernel_rfl)
  erw [move sp (by exact h.stack),move (s.regs.get 18),move (s.regs.get 19),
    core 1 (PcRel.upper callPC exitPC)]
  kernel_rfl

theorem post (h : Ready s a sp guard i) (v : PAddr) :
    Post s (called s sp guard i v) sp guard i v := by
  have first := h.layout.first
  have second := h.layout.second
  have sep : ((slots sp guard i v).map Prod.fst).Pairwise disjoint := by
    simp only [slots,List.map_cons,List.map_nil,List.pairwise_cons,List.forall_mem_cons,
      Borrow.disjoint,apart,first,second]
    simp
  have values := saved (h.slots v) sep
  refine ⟨h.stack,rfl,rfl,rfl,rfl,⟨h.layout.root.1,values (sp,guard+8) (by simp [slots])⟩,
    ⟨h.layout.parent.1,values (sp+8,v) (by simp [slots])⟩,
    ⟨h.layout.pte.1,values (sp+16,Table.Enter.ord i) (by simp [slots])⟩,
    ⟨installed _ (slots sp guard i v),?_⟩,?_⟩
  · intro q n x word apart'
    apply preserve (slots sp guard i v) word
    intro e he
    simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl <;> simp only [apart] at apart' ⊢ <;> omega
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  obtain ⟨a,b,c,d,e,f⟩ := hk
  simp only [called,savedEntry,State.set,RegMap.get,RegMap.set,ite_eq_right a,ite_eq_right b,
    ite_eq_right c,ite_eq_right d,ite_eq_right e,ite_eq_right f]

end M0.Runtime.Kspace.Table.DirectMap.Vacancy
