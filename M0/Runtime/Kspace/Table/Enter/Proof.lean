import M0.Runtime.Kspace.Table.Enter.Setup
import M0.Runtime.Kspace.Table.Enter.Lookup

/-! The entry constructor receives the parent handle, the exact loaded
PTE and its index. Only the three argument words change in the loop.
The root pointer and the rest of the stack remain available. -/
namespace M0.Runtime.Kspace.Table.Enter
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open PadIntegral (core move)

set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

variable {s : State} {a sp : PAddr} {i : Nat}

def slots (sp : PAddr) (i : Nat) (v : PAddr) : Stores :=
  [(sp+8,sp),(sp+16,v),(sp+24,ord i)]

def called (s : State) (a sp : PAddr) (i : Nat) (v : PAddr) : State :=
  let q := ((locate s a i).regs.set 10 v).set 10 (sp+8)
  let q := (q.set 11 (sp+39)).set 12 (s.regs.get 9)
  ⟨(q.set 1 (PcRel.upper callPC exitPC)).set 1 resumePC,install s.mem (slots sp i v)⟩

theorem Live.slots (h : Live s a sp i) (v : PAddr) : CanStore s.mem (slots sp i v) := by
  intro x hx
  simp only [Enter.slots,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact ⟨h.layout.parent.1,h.space h.layout.parent.2⟩
  · exact ⟨h.layout.pte.1,h.space h.layout.pte.2⟩
  exact ⟨h.layout.index.1,h.space h.layout.index.2⟩

theorem collectRun (h : Live s a sp i) (v : PAddr) :
    Early.run savePC ((locate s a i).set 10 v) collect imageBank =
      some (exitPC,called s a sp i v) := by
  have can := h.slots v
  unfold slots at can
  apply Instruction.link (ops := rv_ops% collect) (by kernel_rfl)
  unfold State.set
  erw [Segment.save can (by change s.regs.get 2 + 8 = _; rw [h.stack]) (by exact h.ptr),
    Segment.save can.tail (by change s.regs.get 2 + 16 = _; rw [h.stack]),
    Segment.save can.tail.tail (by change s.regs.get 2 + 24 = _; rw [h.stack]) (by exact h.counter),
    Steps.addi (sp+8) (by exact congrArg (· + 8) h.stack),
    Steps.addi (sp+39) (by exact congrArg (· + 39) h.stack),
    move (s.regs.get 9),core 1 (PcRel.upper callPC exitPC)]
  kernel_rfl

theorem collectWrites (h : Live s a sp i) (v : PAddr) :
    Writes s.mem (called s a sp i v).mem (physical (sp+8)) 24 := by
  have first := h.layout.first
  have second := h.layout.second
  have third := h.layout.third
  refine ⟨installed _ (slots sp i v),?_⟩
  intro q n x word sep
  apply preserve (slots sp i v) word
  intro e he
  simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl <;> simp only [apart] at sep ⊢ <;> omega

theorem collectPost (h : Live s a sp i) (hi : i < 512) (v : PAddr) :
    Post s (called s a sp i v) a sp i v := by
  have first := h.layout.first
  have second := h.layout.second
  have third := h.layout.third
  have sep : ((slots sp i v).map Prod.fst).Pairwise disjoint := by
    simp only [slots,List.map_cons,List.map_nil,List.pairwise_cons,List.forall_mem_cons,
      Borrow.disjoint,apart,first,second,third]
    simp
  have values := saved (h.slots v) sep
  have writes := collectWrites h v
  have same : PadIntegral.Read imageBank (called s a sp i v).mem sp 8 (Slot.va a 0) :=
    ⟨h.frame.1,writes.keep h.frame.2 (Or.inr (by omega))⟩
  refine ⟨⟨⟨h.stack,rfl,same,⟨h.layout.parent.1,values (sp+8,sp) (by simp [slots])⟩,
    ⟨h.layout.pte.1,values (sp+16,v) (by simp [slots])⟩,
    ⟨h.layout.index.1,values (sp+24,ord i) (by simp [slots])⟩,hi⟩,rfl,rfl,rfl⟩,
    ⟨h.stack,h.delta,h.one,h.counter,h.shift,h.ptr,h.limit,same,h.layout,
      fun ok => writes.has (h.space ok)⟩,writes.widen (by omega) (by omega),?_⟩
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  obtain ⟨p,q,r,u,_⟩ := hk
  simp only [called,locate,State.set,RegMap.get,RegMap.set,ite_eq_right p,ite_eq_right q,
    ite_eq_right r,ite_eq_right u]

theorem Post.first {t : State} {v : PAddr} (h : Post (started s a sp) t a sp 256 v) :
    Post s t a sp 256 v := by
  refine ⟨h.args,h.live,(setupWrites s a sp).trans h.writes,?_⟩
  intro k hk
  exact (h.keeps k hk).trans (setupKeeps _ _ _ _ (by
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk ⊢
    exact hk.2.2.2.2))

end M0.Runtime.Kspace.Table.Enter
